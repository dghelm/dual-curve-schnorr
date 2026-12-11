module

public import DualCurveSecurity.Fixing

@[expose] public section
namespace DualCurveSecurity.Fixing
variable {Input Digest : Type}

theorem no_late_append_inner (t : Trace Input Digest) (x : Input) (h : Digest)
    (ht : ¬ LateFirstPreimage t)
    (hbefore : (∃ g, Event.inner x g ∈ t) ∨ ∀ c : Nat, t[c]? ≠ some (Event.combine h)) :
    ¬ LateFirstPreimage (t ++ [.inner x h]) := by
  rintro ⟨c, a, y, g, hc, ha, hca, hfirst⟩
  by_cases hal : a < t.length
  · have hcl : c < t.length := by omega
    rw [List.getElem?_append_left hal] at ha
    rw [List.getElem?_append_left hcl] at hc
    apply ht
    refine ⟨c, a, y, g, hc, ha, hca, ?_⟩
    intro b hb f he
    exact hfirst b hb f ((List.getElem?_append_left (by omega)).trans he)
  · have hab : a < t.length + 1 := by
      simpa only [List.length_append, List.length_singleton] using (List.getElem?_eq_some_iff.mp ha).1
    have hae : a = t.length := by omega
    subst a
    have hcl : c < t.length := hca
    rw [List.getElem?_append_left hcl] at hc
    have hy : x = y ∧ h = g := by
      simpa only [List.getElem?_append_right (Nat.le_refl t.length), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq, Event.inner.injEq] using ha
    obtain ⟨rfl, rfl⟩ := hy
    rcases hbefore with ⟨f, hf⟩ | hnone
    · obtain ⟨b, hb⟩ := List.mem_iff_get.mp hf
      have he : t[b.val]? = some (.inner x f) :=
        List.getElem?_eq_some_iff.mpr ⟨b.isLt, hb⟩
      exact hfirst b.val b.isLt f ((List.getElem?_append_left b.isLt).trans he)
    · exact hnone c hc

theorem no_late_append_combine (t : Trace Input Digest) (h : Digest)
    (ht : ¬ LateFirstPreimage t) : ¬ LateFirstPreimage (t ++ [.combine h]) := by
  rintro ⟨c, a, x, g, hc, ha, hca, hfirst⟩
  have hal : a < t.length := by
    have hab : a < t.length + 1 := by
      simpa only [List.length_append, List.length_singleton] using (List.getElem?_eq_some_iff.mp ha).1
    by_contra hn
    have hae : a = t.length := by omega
    subst a
    simp only [List.getElem?_append_right (Nat.le_refl t.length), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at ha
    cases ha
  have hcl : c < t.length := by omega
  rw [List.getElem?_append_left hal] at ha
  rw [List.getElem?_append_left hcl] at hc
  apply ht
  refine ⟨c, a, x, g, hc, ha, hca, ?_⟩
  intro b hb f he
  exact hfirst b hb f ((List.getElem?_append_left (by omega)).trans he)

end DualCurveSecurity.Fixing
