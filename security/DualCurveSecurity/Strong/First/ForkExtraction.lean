module

public import DualCurveSecurity.Companion.First.Certified

public import DualCurveSecurity.First.Corollaries
public import DualCurveSecurity.Strong.First.SelectedWitness
public import DualCurveSecurity.Strong.First.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.First
open DCS OracleComp OracleSpec FirstManaged ENNReal MeasureTheory
open DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]
attribute [local implicit_reducible] PFunctor.Idx

theorem main_path_supported (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁)
    (path : PFunctor.FreeM.Path (main P adv y)) :
    PFunctor.FreeM.output (main P adv y) path ∈ support (main P adv y) := by
  have h : PFunctor.FreeM.output (main P adv y) path ∈
      support (PFunctor.FreeM.output (main P adv y) <$> replayFirstPath (main P adv y)) := by
    rw [support_map]
    exact ⟨path, mem_support_replayFirstPath _ _, rfl⟩
  simpa only [map_output_replayFirstPath] using h

/-- The concrete fork's successful outputs extract the surviving secret.
Both excluded bad events are proved absent from each selected branch, and
the same typed occurrence supplies the shared prefix. -/

theorem fork_extract_secret (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (qb : Nat) (x : Nonzero F₁) (left right : Output A₁)
    (hs : some (left, right) ∈ support (fork P adv qb (x.val • P.first.generator))) :
    extract (some (left, right)) = x.val := by
  let y := x.val • P.first.generator
  obtain ⟨n, occ, a, b, hleft, hright, hc₁, hc₂, hne, hprefix⟩ :=
    fork_common_prefix P adv qb y left right hs
  have hl : left ∈ support (main P adv y) := hleft ▸ main_path_supported P adv y a.path
  have hr : right ∈ support (main P adv y) := hright ▸ main_path_supported P adv y b.path
  obtain ⟨ca, hca, hn₂⟩ := selector_some qb left n hc₁
  obtain ⟨cb, hcb, hn₁⟩ := selector_some qb right n hc₂
  obtain ⟨wa⟩ := main_selected_transcript P adv y left hl ca hca
  obtain ⟨wb⟩ := main_selected_transcript P adv y right hr cb hcb
  have hlog₁ : (left, (PFunctor.FreeM.Path.trace (main P adv y) a.path).toList) ∈
      support (main P adv y).withQueryLog := by
    rw [hleft]
    exact replayPathResult_mem_support_replayFirstRun _ _ (mem_support_replayFirstPath _ _)
  have hlog₂ : (right, (PFunctor.FreeM.Path.trace (main P adv y) b.path).toList) ∈
      support (main P adv y).withQueryLog := by
    rw [hright]
    exact replayPathResult_mem_support_replayFirstRun _ _ (mem_support_replayFirstPath _ _)
  have hloc₁ := (main_focus_good P adv y left _ hlog₁).2.2 _ _ _ _ wa.origin
  have hloc₂ := (main_focus_good P adv y right _ hlog₂).2.2 _ _ _ _ wb.origin
  rw [hn₂] at hloc₁
  rw [hn₁] at hloc₂
  have hm₁ := located_prefix occ a wa.input ca.signature.challenge ca.position hloc₁
  have hm₂ := located_prefix occ b wb.input cb.signature.challenge cb.position hloc₂
  have hp : ca.position = cb.position := by omega
  have hlimit₁ : ca.position < (projectLog occ.before.toList).length := by
    rw [hm₁.1]
    exact Nat.lt_succ_self _
  have hlimit₂ : cb.position < (projectLog occ.before.toList).length := by
    rw [hm₂.1]
    exact Nat.lt_succ_self _
  have htrace₁ := (congrArg (fun o : Output A₁ => o.state.trace) hleft).trans (main_path_trace P adv y a.path)
  have htrace₂ := (congrArg (fun o : Output A₁ => o.state.trace) hright).trans (main_path_trace P adv y b.path)
  have he₁ : left.state.trace[ca.position]? = some (.combine wa.digest.bytes) := by
    rw [htrace₁, project_completion_trace occ a, List.getElem?_append_left hlimit₁]
    simpa only [wa.survivingField] using hm₁.2.1
  have he₂ : right.state.trace[ca.position]? = some (.combine wb.digest.bytes) := by
    rw [hp, htrace₂, project_completion_trace occ b, List.getElem?_append_left hlimit₂]
    simpa only [wb.survivingField] using hm₂.2.1
  have hd : wa.digest.bytes = wb.digest.bytes :=
    Fixing.Event.combine.inj (Option.some.inj
      (he₁.symm.trans ((hprefix ca.position hlimit₁).trans he₂)))
  obtain ⟨ia, hia⟩ := wa.innerEvent
  obtain ⟨ib, hib⟩ := wb.innerEvent
  rw [← hd] at hib he₂
  have hsafe₁ := main_selected_safe P adv y left hl ca hca
  have hsafe₂ := main_selected_safe P adv y right hr cb hcb
  have hinput := Fixing.shared_prefix_fixes_commitment id left.state.trace right.state.trace
    ca.position ia ib _ _ wa.digest.bytes he₁ he₂ hia hib hsafe₁.1 hsafe₂.1
    hsafe₁.2.1 hsafe₂.2.1 hsafe₁.2.2 hsafe₂.2.2
    (fun k hk => hprefix k (lt_trans hk hlimit₁))
  have haNonzero : ca.commitment ≠ 0 := by rw [wa.commitment]; exact wa.valid.2.2.2.1
  have hbNonzero : cb.commitment ≠ 0 := by rw [wb.commitment]; exact wb.valid.2.2.2.1
  have hcommit : ca.commitment = cb.commitment :=
    (Encoding.innerInput_injective P.encoding₁ _ y _ y wa.message wb.message
      haNonzero wa.valid.1 hbNonzero wb.valid.1 wa.valid.2.2.1 wb.valid.2.2.1 hinput).1
  have hres : RealEnvelope.reduce₁ ca.signature.challenge ≠ RealEnvelope.reduce₁ cb.signature.challenge := by
    rw [← hm₁.2.2, ← hm₂.2.2]
    exact hne
  have hrecon : (P.reconstructed (y, 0) ca.signature).1 = (P.reconstructed (y, 0) cb.signature).1 := by
    exact wa.commitment.symm.trans (hcommit.trans wb.commitment)
  have hex := P.extractFirst_secret x.val 0 ca.signature cb.signature hrecon hres
  simpa only [extract, hca, hcb] using hex


end DualCurveSecurity.Strong.First
