module

public import DualCurveSecurity.Strong.Recorded
public import DualCurveSecurity.Strong.First.CacheFlow

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.First
open DCS OracleComp OracleSpec FirstManaged
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

theorem base_returnedGood (P : Suite A₁ A₂) (pk : A₁ × A₂) (a : Bool) (q : Base.Domain)
    (s : State) (log : QueryLog SignSpec) (hs : ReturnedGood P pk s log)
    (z : Base.Range q × State) (hz : z ∈ support ((baseImpl a q).run s)) :
    ReturnedGood P pk z.2 log :=
  hs.frame (base_cache a q s z hz) (base_signing_back a q s z hz) (fun _ h => h)

/-- Programming records exactly the signature the caller will return if it
succeeds. Failed programming retains old witnesses and records a `none` reply. -/
theorem program_returnedGood (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message)
    (sig : Signature F₁ F₂) (h₁ h₂ : Challenge) (s : State) (log : QueryLog SignSpec)
    (hg : ReturnedGood P pk s log) (hv : P.earlyValid pk m sig)
    (hf : s.first.lookup (innerInput P.encoding₁ (P.reconstructed pk sig).1 pk.1 m) = some h₁)
    (ht : s.second.lookup (innerInput P.encoding₂ (P.reconstructed pk sig).2 pk.2 m) = some h₂)
    (z : Bool × State) (hz : z ∈ support ((program
      (combineInput P.encoding₁ P.encoding₂ pk.1 pk.2 h₁ h₂) sig.challenge m).run s)) :
    ReturnedGood P pk z.2
      (log ++ [⟨m, if z.1 then some (Suite.envelope sig) else none⟩]) := by
  let input := combineInput P.encoding₁ P.encoding₂ pk.1 pk.2 h₁ h₂
  change z ∈ support ((program input sig.challenge m).run s) at hz
  cases hc : s.combine.lookup input with
  | some entry =>
    simp [program, StateT.run_bind, hc] at hz
    subst z
    exact hg.frame ⟨Extends.refl _, Extends.refl _, Extends.refl _⟩
      (fun _ _ h => h) (fun _ h => List.mem_append_left _ h)
  | none =>
    have he : (program input sig.challenge m).run s = (fun _ => (true,
        { recordCombine s input with
          combine := s.combine.insert input (sig.challenge, .signing)
          programmed := (input, m) :: s.programmed
          signed := m :: s.signed })) <$> spyQuery (.combine input (some .signing)) := by
      simp [program, StateT.run_bind, hc, observe, Functor.map_map, recordCombine]
    rw [he, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    intro other e hlookup
    by_cases hi : other = input
    · subst other
      have hpair : (sig.challenge, DualCurveSecurity.Managed.Origin.signing) = (e, .signing) :=
        Option.some.inj ((DualCurveSecurity.Managed.Table.lookup_insert _ _ _).symm.trans hlookup)
      refine ⟨⟨m, sig, h₁, h₂, ?_, hv, congrArg Prod.fst hpair, rfl, hf, ht⟩⟩
      exact List.mem_append_right _ (by simp)
    · change (s.combine.insert input (sig.challenge, .signing)).lookup other = some (e, .signing) at hlookup
      rw [DualCurveSecurity.Managed.Table.lookup_insert_ne s.combine input other _ hi] at hlookup
      obtain ⟨w⟩ := hg other e hlookup
      exact ⟨w.weaken ⟨Extends.refl _, Extends.refl _, extends_insert _ _ _ hc⟩
        (fun _ h => List.mem_append_left _ h)⟩

end DualCurveSecurity.Strong.First
