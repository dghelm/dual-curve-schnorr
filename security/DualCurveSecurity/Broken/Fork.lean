module

public import DualCurveSecurity.Broken.ObservedFork
public import DualCurveSecurity.ResidueFork

@[expose] public section
namespace DualCurveSecurity.Broken
open OracleSpec OracleComp PFunctor.FreeM PFunctor.FreeM.Cursor DCS
attribute [local implicit_reducible] PFunctor.Idx
set_option backward.isDefEq.respectTransparency false

variable {ι κ α : Type} {base : OracleSpec ι} {service : OracleSpec κ}
variable [DecidableEq ι] [∀ q, DecidableEq (base.Range q)]
variable (i : ι) (slots : Nat) (select : α → Option (Fin (slots+1)))
variable (keep : base.Range i → base.Range i → Bool)

/-- Project both outputs only after retaining the requested relation between the actual
focused answers. For C₂ raw inequality suffices; C₁ checks the scalar residues. -/
def forkOutputs (t : OracleComp base α) : OracleComp base (Option (α × α)) :=
  (fun r => (r.filter fun w => keep w.view.firstAnswer w.view.secondAnswer).map
    SelectedForkView.outputs) <$> contextForkWitness t (fun _ => slots) i select

def acceptPair (s : Fin (slots+1)) (a : base.Range i) (x : α)
    (b : base.Range i) (y : α) : Option (α × α) :=
  if a = b then none
  else if select x = some s ∧ select y = some s then
    if keep a b then some (x,y) else none
  else none

theorem forkOutputs_eq_observed (t : OracleComp base α) :
    forkOutputs i slots select keep t =
      observedFork i slots select (acceptPair i slots select keep) t := by
  unfold forkOutputs contextForkWitness observedFork
  rw [filterMapLocateAndForkSelected_eq_filterMapLocateAndForkBy,
    filterMapLocateAndForkBy_eq_bind_complete, filterMapLocateAndForkBy_eq_bind_complete,
    ofFreeM_bind]
  change (fun r => _) <$> ((_ : OracleComp base _) >>= _) = _
  rw [_root_.map_bind]
  congr 1
  funext path
  cases hs : select (output t path) with
  | none => rfl
  | some s =>
    dsimp only
    cases hl : locateAt? (P := base.toPFunctor) i t path s.val with
    | none => rfl
    | some loc =>
      change (fun r => _) <$> ((_ : _ → _) <$> ofFreeM loc.occurrence.complete) =
        (_ <$> ofFreeM loc.occurrence.complete)
      rw [Functor.map_map]
      congr 1
      funext c
      simp only [acceptContextForkWitness, classifyForkView, acceptPair]
      split <;> split <;> simp_all [Option.filter]

theorem resolve_forkOutputs [DecidableEq κ] [∀ q, DecidableEq (service.Range q)]
    (answer : (q : κ) → service.Range q) (t : OracleComp (base + service) α) :
    resolve answer (forkOutputs (base := base + service) (.inl i) slots select keep t) =
      forkOutputs i slots select keep (resolve answer t) := by
  rw [forkOutputs_eq_observed, forkOutputs_eq_observed]
  exact resolve_observedFork i slots select (acceptPair i slots select keep) answer t

theorem forkOutputs_raw (t : OracleComp base α) :
    forkOutputs i slots select (fun _ _ => true) t = contextFork t (fun _ => slots) i select := by
  change (_ <$> contextForkWitness t (fun _ => slots) i select) =
    (Option.map SelectedForkView.outputs <$> contextForkWitness t (fun _ => slots) i select)
  congr 1
  funext r
  cases r <;> rfl

theorem forkOutputs_residue {F : Type} [DecidableEq F] (φ : base.Range i → F)
    (t : OracleComp base α) :
    forkOutputs i slots select (fun a b => decide (φ a ≠ φ b)) t =
      Option.map SelectedForkView.outputs <$> ResidueFork.residueFork t (fun _ => slots) i select φ := by
  rw [ResidueFork.residueFork, Functor.map_map]
  rfl

/-- Projecting and filtering introduce no oracle calls on any path. -/
theorem forkOutputs_budget (t : OracleComp base α) (p : ι → Prop) [DecidablePred p]
    (N : Nat) (h : IsQueryBoundP t p N) :
    IsQueryBoundP (forkOutputs i slots select keep t) p (N+N) := by
  have hfork := isQueryBoundP_contextFork p t (fun _ => slots) i select N h
  change IsQueryBoundP (Option.map SelectedForkView.outputs <$>
    contextForkWitness t (fun _ => slots) i select) p (N+N) at hfork
  simpa only [forkOutputs, isQueryBoundP_map_iff] using hfork

end DualCurveSecurity.Broken
