module

public import DualCurveSecurity.Strong.Tables
public import DualCurveSecurity.Companion.First.SigningKeys

@[expose] public section
namespace DualCurveSecurity.Strong.First
open DCS OracleComp OracleSpec FirstManaged

/-- Joint cache persistence and the actual reply's membership, for the
unmonitored companion oracle. -/
theorem first_cache_result (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerFirst b).run s)) :
    CacheExtends s z.2 ∧ z.2.first.lookup b = some z.1 := by
  cases hc : s.first.lookup b with
  | some h =>
    rw [answerFirst_hit s b h hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨⟨Extends.refl _, Extends.refl _, Extends.refl _⟩, hc⟩
  | none =>
    have he : (answerFirst b).run s = (do
        let h ← (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)
        (fun _ => (h, recordFirst s b h true)) <$> spyQuery (.inner b h)) := by
      simp [answerFirst, StateT.run_bind, hc, privateSample, observe, Functor.map_map]
    rw [he] at hz
    obtain ⟨h, _, hz⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨_, _, rfl⟩ := mem_support_map_peel _ _ hz
    exact ⟨⟨extends_insert _ _ _ hc, Extends.refl _, Extends.refl _⟩,
      DualCurveSecurity.Managed.Table.lookup_insert _ _ _⟩

theorem second_cache_result (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerSecond b).run s)) :
    CacheExtends s z.2 ∧ z.2.second.lookup b = some z.1 := by
  cases hc : s.second.lookup b with
  | some h =>
    have he : (answerSecond b).run s = pure (h, s) := by simp [answerSecond, StateT.run_bind, hc]
    rw [he, mem_support_pure_iff] at hz
    subst z
    exact ⟨CacheExtends.refl _, hc⟩
  | none =>
    have he : (answerSecond b).run s =
        (fun h => (h, { s with second := s.second.insert b h })) <$>
          (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge) := by
      simp [answerSecond, StateT.run_bind, hc, privateSample]
    rw [he, support_map] at hz
    obtain ⟨h, _, rfl⟩ := hz
    exact ⟨⟨Extends.refl _, extends_insert _ _ _ hc, Extends.refl _⟩,
      DualCurveSecurity.Managed.Table.lookup_insert _ _ _⟩

theorem combine_cache (a : Bool) (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerCombine a b).run s)) : CacheExtends s z.2 := by
  cases hc : s.combine.lookup b with
  | some entry =>
    rw [answerCombine_hit a s b entry.1 entry.2 hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨Extends.refl _, Extends.refl _, Extends.refl _⟩
  | none =>
    cases a <;> simp [answerCombine, StateT.run_bind, hc, observe, privateSample] at hz
    all_goals
      obtain ⟨_, _, h, _, rfl⟩ := hz
      exact ⟨Extends.refl _, Extends.refl _, extends_insert _ _ _ hc⟩

theorem base_cache (a : Bool) (q : Base.Domain) (s : State) (z : Base.Range q × State)
    (hz : z ∈ support ((baseImpl a q).run s)) : CacheExtends s z.2 := by
  rcases q with n | (b | (b | b))
  · exact StateT.preservesInv_monadLift _ (fun t => CacheExtends s t)
      s (CacheExtends.refl s) z hz
  · exact (first_cache_result b s z hz).1
  · exact (second_cache_result b s z hz).1
  · exact combine_cache a b s z hz

/-- Ambient queries do not manufacture a signing-origin cell. -/
theorem base_signing_back (a : Bool) (q : Base.Domain) (s : State) (z : Base.Range q × State)
    (hz : z ∈ support ((baseImpl a q).run s)) (input : Bytes) (e : Challenge)
    (he : z.2.combine.lookup input = some (e, .signing)) :
    s.combine.lookup input = some (e, .signing) := by
  let allowed := fun input => ∃ e, s.combine.lookup input = some (e, .signing)
  have hi : Companion.SigningKeys allowed s := fun _ e hc => ⟨e, hc⟩
  have hf := Companion.First.base_signingKeys allowed a q s hi z hz
  obtain ⟨old, hold⟩ := hf input e he
  have hh := (base_cache a q s z hz).combine input (old, .signing) hold
  have hh' : old = e := congrArg Prod.fst (Option.some.inj (hh.symm.trans he))
  rw [hh'] at hold
  exact hold

end DualCurveSecurity.Strong.First
