module

public import DualCurveSecurity.Broken.Replay

/-! After selection, a caller can observe both outputs and both focused answers. The
dependent occurrence evidence stays inside the cursor. -/

@[expose] public section
namespace DualCurveSecurity.Broken
open OracleSpec OracleComp PFunctor.FreeM PFunctor.FreeM.Cursor
open scoped PFunctor

variable {ι κ α β : Type} {base : OracleSpec ι} {service : OracleSpec κ}
variable [DecidableEq ι] (i : ι) (slots : Nat)
variable (select : α → Option (Fin (slots + 1)))
variable (observe : Fin (slots+1) → base.Range i → α → base.Range i → α → Option β)

/-- Fork at the selected ordinal and return the caller's observation. -/
def observedFork (t : OracleComp base α) : OracleComp base (Option β) :=
  ofFreeM (filterMapLocateAndForkBy (P := base.toPFunctor) i t select Fin.val
    fun s v => observe s v.firstAnswer (output t v.firstPath) v.secondAnswer (output t v.secondPath))

/-- One second completion, using the first answer and the selected residual. -/
def replayFrame (x : α) (s : Fin (slots+1))
    (frame : Option (base.Range i × (base.Range i → OracleComp base α))) : OracleComp base (Option β) :=
  match frame with
  | none => pure none
  | some (a, k) => OracleComp.queryBind i (fun b => observe s a x b <$> k b)

theorem observedFork_eq (t : OracleComp base α) :
    observedFork i slots select observe t =
      (do
        let p ← ofFreeM (withPath (toFreeM t))
        let x := output t p
        match select x with
        | none => pure none
        | some s => replayFrame i slots observe x s (frameAt i t p s.val)) := by
  unfold observedFork
  rw [filterMapLocateAndForkBy_eq_bind_complete, ofFreeM_bind]
  congr 1
  funext p
  dsimp only
  cases hs : select (output t p) with
  | none => rfl
  | some s =>
    dsimp only
    unfold frameAt
    cases hl : locateAt? (P := base.toPFunctor) i t p s.val with
    | none => rfl
    | some loc =>
      have hpath := loc.path_eq
      change OracleComp.queryBind i _ = OracleComp.queryBind i _
      congr 1
      funext b
      change ofFreeM (PFunctor.FreeM.map _ (PFunctor.FreeM.map _ (withPath (loc.occurrence.resume b)))) = _
      rw [← PFunctor.FreeM.comp_map]
      change ofFreeM (PFunctor.FreeM.map (fun path =>
        observe s loc.completion.answer (output t loc.completion.path) b
          (output t (loc.occurrence.plug b path))) (withPath (loc.occurrence.resume b))) = _
      simp only [hpath, Occurrence.output_plug]
      exact congrArg ofFreeM ((PFunctor.FreeM.comp_map _ _ _).trans
        (congrArg (PFunctor.FreeM.map _) (map_output_withPath (loc.occurrence.resume b))))

/-- The same replay with a deterministic service discharged. Only the ordinary
focus is counted, and the two continuations use the same service function. -/
theorem resolve_observedFork [DecidableEq κ] (answer : (q : κ) → service.Range q)
    (t : OracleComp (base + service) α) :
    resolve answer (observedFork (base := base + service) (.inl i) slots select observe t) =
      observedFork i slots select observe (resolve answer t) := by
  rw [observedFork_eq, observedFork_eq]
  rw [resolve_bind, resolve_withPath, bind_map_left]
  congr 1
  funext p
  dsimp only [Function.comp_apply]
  rw [output_expandPath]
  cases hs : select (output (toFreeM (resolve answer t)) p) with
  | none => rfl
  | some s =>
    dsimp only
    rw [← frameAt_resolve answer i t p s.val]
    cases hf : frameAt (.inl i) t (expandPath answer t p) s.val with
    | none => rfl
    | some pair =>
      obtain ⟨a,k⟩ := pair
      change queryBind i (fun b => resolve answer (observe _ a _ b <$> k b)) = queryBind i _
      congr 1
      funext b
      exact simulateQ_map _ _ _

end DualCurveSecurity.Broken
