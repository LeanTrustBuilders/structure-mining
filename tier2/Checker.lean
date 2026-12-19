/-
The law checker of tier 2, pasted after the imports of every generated file.

`#law "family" "name" : statement` elaborates `statement`, a proposition whose variables are named
holes (`comp (comp ?h ?g) ?f = comp ?h (comp ?g ?f)`): unification gives them their types, and every
unknown left (the variables, objects, the types they live in, instances) is closed over, so the law
is stated in the most general context the operations allow. Then it tries, in this order,
`exact?` (an existing lemma states it), `rfl`, `simp`, `ext <;> simp` and `abel`, each under a heartbeat
budget, and prints one line `LAW {json}` with the outcome:

* `present`, with `via` the head constant of the proof `exact?` found;
* `rfl`, `simp`, `ext_simp`: missing as a lemma, and proved by that tactic;
* `simp_abel`: missing as a lemma, and proved by `simp` then `abel` (after `ext` when it applies), when
  the imports provide `abel`;
* `unfold_simp`, `unfold_exact` (with `via`), `unfold_ext_simp`: missing as a lemma, and proved by
  that tactic once some of the family's operations, listed in the command, are unfolded (one at a
  time, then all together; `unfolded` says which);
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

/-- The statement, closed over what elaboration left unknown. -/
def elabStatement (t : Term) : TermElabM Expr := do
  let e ← withoutErrToSorry do
    let e ← elabTerm t (some (mkSort Level.zero))
    synthesizeSyntheticMVars (postpone := .yes) (ignoreStuckTC := true)
    -- the notations of a family are functions: reduce their applications
    Core.betaReduce (← instantiateMVars e)
  let r ← abstractMVars e
  lambdaBoundedTelescope r.expr r.numMVars fun xs b => mkForallFVars xs b

/-- `#law "family" "name" [op, …] : statement`; the operations are the family's own, unfolded when
nothing proves the law as stated (a lemma may exist only for what an operation is defined as). -/
syntax (name := law) "#law " str str "[" ident,* "]" " : " term : command

@[command_elab law] def elabLaw : CommandElab
  | `(#law $fam:str $n:str [$ops,*] : $t:term) => liftTermElabM do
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
        out [("status", "present"), ("via", Json.str via), ("stmt", pp)]
      else if (← tryTactic stmt (← `(tactic| (intros; rfl))) 50000).isSome then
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
        else
          out [("status", "open"), ("stmt", pp)]
  | _ => throwUnsupportedSyntax

end StructureMining
