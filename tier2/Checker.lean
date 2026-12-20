/-
The law checker of tier 2, pasted after the imports of every generated file.

`#law "family" "name" : statement` elaborates `statement`, a proposition whose variables are named
holes (`comp (comp ?h ?g) ?f = comp ?h (comp ?g ?f)`): unification gives them their types, and every
unknown left (the variables, objects, the types they live in, instances) is closed over, so the law
is stated in the most general context the operations allow. Then it tries, in this order,
`exact?` (an existing lemma states it), `apply` of the lemmas named after `using`, `rfl`, `simp`,
`ext <;> simp` and `abel`, each under a heartbeat budget, and prints one line `LAW {json}` with the
outcome:

* `present`, with `via` the head constant of the proof `exact?` found, or the lemma named after
  `using` (those tier 0 found by name) that `apply` closes it with: such a lemma may state the law
  only up to unfolding, which `exact?` does not try (`rescale_rescale` has `fun b ↦ h b * f b` where
  the law has `h * f`);
* `rfl`, `simp`, `ext_simp`: missing as a lemma, and proved by that tactic;
* `simp_abel`: missing as a lemma, and proved by `simp` then `abel` (after `ext` when it applies), when
  the imports provide `abel`;
* `unfold_simp`, `unfold_exact` (with `via`), `unfold_ext_simp`: missing as a lemma, and proved by
  that tactic once some of the family's operations, listed in the command, are unfolded (one at a
  time, then all together; `unfolded` says which);
* `conditional`, with `via` and `hypotheses`: one of the lemmas named after `using` (those tier 0
  found by name) states it under hypotheses, which `apply` leaves as goals: the family's laws hold
  under conditions (a measurable, bounded form) that the template's law does not state, and no
  tactic proves it without them;
* `open`: none of them proves it (missing and harder, or false);
* `elab_error`: the statement does not elaborate (the law does not apply as written).
-/
open Lean Elab Meta Term Command

namespace StructureMining

/-- The first `n` characters of `s` (`String.take` returns a slice on recent Lean). -/
def clip (s : String) (n : Nat) : String := String.ofList (s.toList.take n)

/-- The lemma a proof applies, under the binders `intros` made and through `Eq.symm`. -/
def headConst? (e : Expr) : MetaM (Option Name) :=
  lambdaTelescope e fun _ b => do
    let mut b := b
    while b.isAppOf ``Eq.symm || b.isAppOf ``Iff.symm do
      b := b.appArg!
    pure b.getAppFn.constName?

/-- Runs `x` with a budget of `hb` heartbeats in the units of the option `maxHeartbeats`, and returns
`none` when it fails, timeouts included (runtime exceptions, which `try` does not catch). -/
def budgeted {α : Type} (hb : Nat) (x : TermElabM (Option α)) : TermElabM (Option α) :=
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := hb * 1000 }) <|
      withCurrHeartbeats x)
    (fun _ => pure none)

/-- Runs `tac` on a fresh goal `stmt` within `hb` heartbeats (in `maxHeartbeats` units), and returns
the proof when it closes the goal without `sorry`. Nothing it does is kept. -/
def tryTactics (stmt : Expr) (tacs : Array (TSyntax `tactic)) (hb : Nat) : TermElabM (Option Expr) := do
  let s ← saveState
  let r ← try
      budgeted hb <|
        withoutErrToSorry do
          let g ← mkFreshExprMVar stmt
          let rest ← Tactic.run g.mvarId! (tacs.forM Tactic.evalTactic)
          if !rest.isEmpty then return none
          let p ← instantiateMVars g
          if p.hasSorry || p.hasExprMVar then return none
          return some p
    catch _ => pure none
  s.restore (restoreInfo := true)
  return r

/-- `tryTactics` with a tactic parsed at run time, `false` when the imports do not provide its
syntax (`abel` is Mathlib's). -/
def tryParsed (stmt : Expr) (tac : String) (hb : Nat) : TermElabM Bool := do
  match Parser.runParserCategory (← getEnv) `tactic tac with
  | .ok stx => return (← tryTactics stmt #[⟨stx⟩] hb).isSome
  | .error _ => return false

/-- `tryTactics` with one tactic. -/
def tryTactic (stmt : Expr) (tac : TSyntax `tactic) (hb : Nat) : TermElabM (Option Expr) :=
  tryTactics stmt #[tac] hb

/-- The first unfolding among `variants` (lists of definitions) after which `tac` proves `stmt`. -/
def tryUnfolded (stmt : Expr) (variants : Array (Array Ident)) (tac : TSyntax `tactic) (hb : Nat) :
    TermElabM (Option (Array Ident × Expr)) := do
  for vs in variants do
    let us ← vs.mapM fun i => `(tactic| try unfold $i:ident)
    if let some p ← tryTactics stmt (#[← `(tactic| intros)] ++ us ++ #[tac]) hb then
      return some (vs, p)
  return none

/-- `apply` of the lemma `c` to `stmt`, as stated or (`symm`) the other way round: the hypotheses
left as goals (none when it closes it), when every goal left is a proposition or data that only
those determine (the bound `C` of `‖A θ‖ ≤ C`), at most four. -/
def applyOriented (stmt : Expr) (c : Ident) (symm : Bool) (hb : Nat) : TermElabM (Option (Array String)) := do
  let s ← saveState
  let r ← try
      budgeted hb <| withoutErrToSorry do
        let g ← mkFreshExprMVar stmt
        let (_, g') ← g.mvarId!.intros
        let e ← mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverload c)
        let target ← if symm then
            match ← g'.applyConst ``Eq.symm with
            | [g''] => pure g''
            | _ => throwError "not an equation"
          else pure g'
        let goals ← target.apply e
        if goals.length > 4 then return none
        g'.withContext do
          let typed ← goals.mapM fun m => do return (m, ← instantiateMVars (← m.getType))
          let props ← typed.filterM fun (_, t) => isProp t
          let inProps ← props.foldlM (fun acc (_, t) => do return acc ++ (← getMVars t)) #[]
          if ← typed.anyM (fun (m, t) => do return !(← isProp t) && !inProps.contains m) then return none
          return some (← props.toArray.mapM fun (_, t) => do return clip (toString (← ppExpr t)) 200)
    catch _ => pure none
  s.restore (restoreInfo := true)
  return r

/-- `applyOriented` both ways, each with its own budget: a failed attempt the wrong way round can
spend all of it unfolding (`deterministic_comp_deterministic` states `F g ⊙ F f = F (g ⊚ f)`). -/
def applyLeaving (stmt : Expr) (c : Ident) (hb : Nat) : TermElabM (Option (Array String)) := do
  if let some r ← applyOriented stmt c false hb then return some r
  applyOriented stmt c true hb

/-- `e` with each binder whose type is a class replaced by the instance synthesized from the binders
before it, where there is one: an instance postponed while the types were unknown (`•` on
`Lp U 2 P` before `U` is bound) was closed over as an arbitrary one, and the law must be about the
family's. -/
partial def resynthesize (e : Expr) : MetaM Expr := do
  match e with
  | .forallE n ty body bi =>
    if (← isClass? ty).isSome then
      if let some inst ← (try some <$> synthInstance ty catch _ => pure none) then
        return ← resynthesize (body.instantiate1 inst)
    withLocalDecl n bi ty fun x => do mkForallFVars #[x] (← resynthesize (body.instantiate1 x))
  | _ => pure e

/-- The statement, closed over what elaboration left unknown. An error elaboration logs instead of
throwing (a numeral whose `OfNat` instance fails) fails it too: closing over the failed instance
would state another law. -/
def elabStatement (t : Term) : TermElabM Expr := do
  let saved ← Core.getMessageLog
  Core.resetMessageLog
  let e ← try
      withoutErrToSorry do
        let e ← elabTerm t (some (mkSort Level.zero))
        synthesizeSyntheticMVars (postpone := .yes) (ignoreStuckTC := true)
        if let some m := (← Core.getMessageLog).toList.find? (·.severity == .error) then
          throwError m.data
        -- the notations of a family are functions: reduce their applications
        Core.betaReduce (← instantiateMVars e)
    finally
      Core.setMessageLog saved
  let r ← abstractMVars e
  let closed ← lambdaBoundedTelescope r.expr r.numMVars fun xs b => mkForallFVars xs b
  resynthesize closed

/-- `#law "family" "name" [op, …] : statement`; the operations are the family's own, unfolded when
nothing proves the law as stated (a lemma may exist only for what an operation is defined as). -/
syntax (name := law) "#law " str str "[" ident,* "]" (" using " "[" ident,* "]")? " : " term : command

@[command_elab law] def elabLaw : CommandElab
  | `(#law $fam:str $n:str [$ops,*] $[using [$cands,*]]? : $t:term) => liftTermElabM do
    let out (fields : List (String × Json)) : TermElabM Unit :=
      IO.println ("LAW " ++ (Json.mkObj
        ([("family", Json.str fam.getString), ("law", Json.str n.getString)] ++ fields)).compress)
    let stmt? ← tryCatchRuntimeEx
      (withTheReader Core.Context (fun c => { c with maxHeartbeats := 200000 * 1000 }) <|
        withCurrHeartbeats do pure (Except.ok (← elabStatement t)))
      (fun e => do pure (Except.error (← e.toMessageData.toString)))
    match stmt? with
    | .error msg => out [("status", "elab_error"), ("error", Json.str (clip msg 400))]
    | .ok stmt =>
      let pp := Json.str (clip (toString (← ppExpr stmt)) 600)
      if let some p ← tryTactic stmt (← `(tactic| (intros; exact?))) 400000 then
        let via := (← headConst? p).map toString |>.getD ""
        return ← out [("status", "present"), ("via", Json.str via), ("stmt", pp)]
      -- the lemmas tier 0 found by name, applied: one that leaves no goal states the law; one that
      -- leaves hypotheses as goals is kept for the end, in case a tactic proves the law without them
      let mut leaving : Option (Ident × Array String) := none
      for c in (cands.map (·.getElems)).getD #[] do
        if let some hyps ← applyLeaving stmt c 100000 then
          if hyps.isEmpty then
            return ← out [("status", "present"), ("via", Json.str c.getId.toString), ("stmt", pp)]
          if leaving.isNone then leaving := some (c, hyps)
      if (← tryTactic stmt (← `(tactic| (intros; rfl))) 50000).isSome then
        out [("status", "rfl"), ("stmt", pp)]
      else if (← tryTactic stmt (← `(tactic| (intros; simp))) 200000).isSome then
        out [("status", "simp"), ("stmt", pp)]
      else if (← tryTactic stmt (← `(tactic| (intros; ext <;> simp))) 200000).isSome then
        out [("status", "ext_simp"), ("stmt", pp)]
      else if ← tryParsed stmt "(intros; (try ext) <;> (try simp) <;> abel)" 200000 then
        out [("status", "simp_abel"), ("stmt", pp)]
      else
        -- the family's operations unfolded, one at a time then all together, and the tactics again
        let one := ops.getElems.map fun i => #[i]
        let variants := if one.size > 1 then one.push ops.getElems else one
        let names (vs : Array Ident) := Json.arr (vs.map fun i => Json.str i.getId.toString)
        if let some (vs, _) ← tryUnfolded stmt variants (← `(tactic| simp)) 200000 then
          out [("status", "unfold_simp"), ("unfolded", names vs), ("stmt", pp)]
        else if let some (vs, p) ← tryUnfolded stmt variants (← `(tactic| exact?)) 400000 then
          let via := (← headConst? p).map toString |>.getD ""
          out [("status", "unfold_exact"), ("unfolded", names vs), ("via", Json.str via), ("stmt", pp)]
        else if let some (vs, _) ← tryUnfolded stmt variants (← `(tactic| (ext <;> simp))) 200000 then
          out [("status", "unfold_ext_simp"), ("unfolded", names vs), ("stmt", pp)]
        else if let some (c, hyps) := leaving then
          out [("status", "conditional"), ("via", Json.str c.getId.toString),
            ("hypotheses", Json.arr (hyps.map Json.str)), ("stmt", pp)]
        else
          out [("status", "open"), ("stmt", pp)]
  | _ => throwUnsupportedSyntax

end StructureMining
