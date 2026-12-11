module

public import DualCurveSecurity.Flat.Reduction.First.ForkTrace

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.First
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]
attribute [local implicit_reducible] PFunctor.Idx

theorem main_path_supported (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁)
    (path : PFunctor.FreeM.Path (main P adv y)) :
    PFunctor.FreeM.output (main P adv y) path ∈ support (main P adv y) := by
  have h : PFunctor.FreeM.output (main P adv y) path ∈
      support (PFunctor.FreeM.output (main P adv y) <$> replayFirstPath (main P adv y)) := by
    rw [support_map]
    exact ⟨path, mem_support_replayFirstPath _ _, rfl⟩
  simpa only [map_output_replayFirstPath] using h

/-- The FULL flat address in the common occurrence prefix fixes the
surviving commitment directly. No fixing, collision or late premise is used. -/
theorem fork_extract_secret (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (qb : Nat) (x : Nonzero F₁) (left right : Output A₁)
    (hs : some (left,right) ∈ support (fork P adv qb (x.val • P.first.generator))) :
    extractFirst (some (left,right)) = x.val := by
  let y := x.val • P.first.generator
  obtain ⟨n,occ,a,b,hleft,hright,hc₁,hc₂,hne⟩ := fork_common_occurrence P adv qb y left right hs
  have hl : left ∈ support (main P adv y) := hleft ▸ main_path_supported P adv y a.path
  have hr : right ∈ support (main P adv y) := hright ▸ main_path_supported P adv y b.path
  obtain ⟨ca,hca,hn₁⟩ := selector_some qb left n hc₁
  obtain ⟨cb,hcb,hn₂⟩ := selector_some qb right n hc₂
  obtain ⟨wa⟩ := main_selected_transcript P adv y left hl ca hca
  obtain ⟨wb⟩ := main_selected_transcript P adv y right hr cb hcb
  have hlog₁ : (left,(PFunctor.FreeM.Path.trace (main P adv y) a.path).toList) ∈
      support (main P adv y).withQueryLog := by
    rw [hleft]
    exact replayPathResult_mem_support_replayFirstRun _ _ (mem_support_replayFirstPath _ _)
  have hlog₂ : (right,(PFunctor.FreeM.Path.trace (main P adv y) b.path).toList) ∈
      support (main P adv y).withQueryLog := by
    rw [hright]
    exact replayPathResult_mem_support_replayFirstRun _ _ (mem_support_replayFirstPath _ _)
  have hloc₁ := (main_focus_good P adv y left _ hlog₁).2.2 _ _ _ _ wa.origin
  have hloc₂ := (main_focus_good P adv y right _ hlog₂).2.2 _ _ _ _ wb.origin
  rw [hn₁] at hloc₁
  rw [hn₂] at hloc₂
  have hm₁ := located_marker occ a wa.input ca.signature.challenge ca.position hloc₁
  have hm₂ := located_marker occ b wb.input cb.signature.challenge cb.position hloc₂
  have hmarker := Option.some.inj (hm₁.1.symm.trans hm₂.1)
  have hidx := congrArg (fun z : Entry => z.1) hmarker
  have hinputs : wa.input = wb.input := by
    injection hidx with hspy
    injection hspy with hcombine
    injection hcombine
  have hflat := wa.input_eq.symm.trans (hinputs.trans wb.input_eq)
  have hparsed := Flat.flatInput_injective P wa.valid.2.2.2 wb.valid.2.2.2
    ⟨wa.valid.1,wa.valid.2.1⟩ ⟨wb.valid.1,wb.valid.2.1⟩ wa.valid.2.2.1 wb.valid.2.2.1 hflat
  have hcommit : ca.commitment = cb.commitment :=
    wa.commitment.trans ((congrArg Prod.fst hparsed.1).trans wb.commitment.symm)
  have hres : RealEnvelope.reduce₁ ca.signature.challenge ≠ RealEnvelope.reduce₁ cb.signature.challenge := by
    rw [← hm₁.2,← hm₂.2]
    exact hne
  have hrecon : (P.reconstructed (y,0) ca.signature).1 = (P.reconstructed (y,0) cb.signature).1 :=
    wa.commitment.symm.trans (hcommit.trans wb.commitment)
  have hex := P.extractFirst_secret x.val 0 ca.signature cb.signature hrecon hres
  simpa only [extractFirst,hca,hcb] using hex

end DualCurveSecurity.Flat.Reduction.First
