module

public import DualCurveSecurity.First.Session

@[expose] public section
namespace DualCurveSecurity.FirstManaged
open DCS OracleComp OracleSpec

/-- Combiner definitions, including programming, counted separately from the
deduplicated target list used by the late-preimage event. -/
def KeyGrow {V : Type} (p : Run V) (n : Nat) : Prop :=
  ∀ s z, z ∈ support (p.run s) → s.combine.keys.length ≤ z.2.combine.keys.length ∧
    z.2.combine.keys.length ≤ s.combine.keys.length + n

theorem KeyGrow.pure {V : Type} (v : V) (n : Nat) : KeyGrow (pure v) n := by
  intro s z hz
  simp only [StateT.run_pure, mem_support_pure_iff] at hz
  subst z
  change s.combine.keys.length ≤ s.combine.keys.length ∧
    s.combine.keys.length ≤ s.combine.keys.length + n
  exact ⟨le_rfl, Nat.le_add_right _ _⟩

theorem KeyGrow.get : KeyGrow get 0 := by
  intro s z hz
  simp only [StateT.run_get, mem_support_pure_iff] at hz
  subst z
  exact ⟨le_rfl, le_rfl⟩

theorem KeyGrow.modify (f : State → State) (n : Nat)
    (hf : ∀ s, s.combine.keys.length ≤ (f s).combine.keys.length ∧
      (f s).combine.keys.length ≤ s.combine.keys.length + n) : KeyGrow (modify f) n := by
  intro s z hz
  simp only [StateT.run_modify, mem_support_pure_iff] at hz
  subst z
  exact hf s

theorem KeyGrow.lift {V : Type} (p : OracleComp FocusSpec V) : KeyGrow (liftM p) 0 := by
  intro s z hz
  have he : (liftM p : Run V).run s = (fun v => (v, s)) <$> p := by simp
  rw [he, support_map] at hz
  obtain ⟨_, _, rfl⟩ := hz
  exact ⟨le_rfl, le_rfl⟩

theorem KeyGrow.then {V W : Type} {p : Run V} {f : V → Run W} {n k : Nat}
    (hp : KeyGrow p n) (hn : n ≤ k) (hf : ∀ v, KeyGrow (f v) (k-n)) : KeyGrow (p >>= f) k := by
  intro s z hz
  rw [StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨v, hv, hz⟩ := hz
  have ha := hp s v hv
  have hb := hf v.1 v.2 z hz
  constructor <;> omega

theorem privateSample_keys {V : Type} (p : ProbComp V) : KeyGrow (privateSample p) 0 := KeyGrow.lift _

theorem second_keys (b : Bytes) : KeyGrow (answerSecond b) 0 := by
  unfold answerSecond
  apply KeyGrow.then KeyGrow.get (by omega)
  intro s
  split
  · exact KeyGrow.pure _ _
  · apply KeyGrow.then (privateSample_keys _) (by omega)
    intro h
    refine KeyGrow.then (n := 0) ?_ (by omega) (fun _ => KeyGrow.pure _ _)
    apply KeyGrow.modify
    intro t
    exact ⟨le_rfl, le_rfl⟩

theorem first_keys (b : Bytes) : KeyGrow (answerFirst b) 0 := by
  unfold answerFirst
  apply KeyGrow.then KeyGrow.get (by omega)
  intro s
  split
  · refine KeyGrow.then (n := 0) ?_ (by omega) ?_
    · apply KeyGrow.modify
      intro t
      exact ⟨le_rfl, le_rfl⟩
    · intro _
      exact KeyGrow.then (KeyGrow.lift _) (by omega) (fun _ => KeyGrow.pure _ _)
  · apply KeyGrow.then (privateSample_keys _) (by omega)
    intro h
    refine KeyGrow.then (n := 0) ?_ (by omega) ?_
    · apply KeyGrow.modify
      intro t
      exact ⟨le_rfl, le_rfl⟩
    · intro _
      exact KeyGrow.then (KeyGrow.lift _) (by omega) (fun _ => KeyGrow.pure _ _)

theorem combiner_keys (a : Bool) (b : Bytes) : KeyGrow (answerCombine a b) 1 := by
  intro s z hz
  cases hc : s.combine.lookup b with
  | some pair =>
    rw [answerCombine_hit a s b pair.1 pair.2 hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨le_rfl, Nat.le_add_right _ _⟩
  | none =>
    cases a <;> simp [answerCombine, StateT.run_bind, hc, observe, privateSample] at hz
    · obtain ⟨_, _, _, _, rfl⟩ := hz
      simp [recordCombine, DualCurveSecurity.Managed.Table.insert]
    · obtain ⟨_, _, _, _, rfl⟩ := hz
      simp [recordCombine, DualCurveSecurity.Managed.Table.insert]

theorem program_keys (b : Bytes) (h : Challenge) (m : Message) : KeyGrow (program b h m) 1 := by
  intro s z hz
  by_cases hc : (s.combine.lookup b).isSome
  · simp [program, StateT.run_bind, hc] at hz
    subst z
    exact ⟨le_rfl, Nat.le_add_right _ _⟩
  · simp [program, StateT.run_bind, hc, observe] at hz
    obtain ⟨_, _, rfl⟩ := hz
    simp [recordCombine, DualCurveSecurity.Managed.Table.insert]

end DualCurveSecurity.FirstManaged

namespace DualCurveSecurity.FirstReduction
open DCS OracleComp OracleSpec FirstManaged
set_option linter.concreteInstances false
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

omit [DecidableEq A₂] in
theorem sign_keys (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message) :
    KeyGrow (sign P x₂ y m) 1 := by
  unfold sign
  split
  · exact KeyGrow.pure _ _
  · apply KeyGrow.then (privateSample_keys _) (by omega)
    intro e
    apply KeyGrow.then (privateSample_keys _) (by omega)
    intro s₁
    dsimp only
    split
    · refine KeyGrow.then (n := 0) ?_ (by omega) (fun _ => KeyGrow.pure _ _)
      apply KeyGrow.modify
      intro t
      exact ⟨le_rfl, le_rfl⟩
    · apply KeyGrow.then (privateSample_keys _) (by omega)
      intro k₂
      apply KeyGrow.then KeyGrow.get (by omega)
      intro before
      apply KeyGrow.then (second_keys _) (by omega)
      intro h₂
      apply KeyGrow.then (first_keys _) (by omega)
      intro h₁
      split
      · refine KeyGrow.then (n := 0) ?_ (by omega) (fun _ => KeyGrow.pure _ _)
        apply KeyGrow.modify
        intro t
        exact ⟨le_rfl, le_rfl⟩
      · apply KeyGrow.then (program_keys _ _ _) (by omega)
        intro ok
        split <;> exact KeyGrow.pure _ _

omit [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)] in
theorem base_keys (a : Bool) (q : Base.Domain) :
    KeyGrow (baseImpl a q) (if baseCombine q then 1 else 0) := by
  rcases q with q | (b | (b | b))
  · exact KeyGrow.lift _
  · exact first_keys b
  · exact second_keys b
  · exact combiner_keys a b

omit [DecidableEq A₂] in
theorem handler_keys (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (q : SigningBase.Domain) :
    KeyGrow (handler P x₂ y q) (if combineCharged q then 1 else 0) := by
  rcases q with (q | (b | (b | b))) | m
  · exact KeyGrow.lift _
  · exact first_keys b
  · exact second_keys b
  · exact combiner_keys true b
  · exact sign_keys P x₂ y m

theorem verify_keys (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope) :
    KeyGrow (simulateQ (baseImpl false) (P.verify pk m bs)) 1 := by
  cases bs with
  | none => simp only [Suite.verify, simulateQ_pure]; exact KeyGrow.pure _ _
  | some bytes =>
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | error err => simp only [Suite.verify, hd, simulateQ_pure]; exact KeyGrow.pure _ _
    | ok sig =>
      by_cases hv : P.earlyValid pk m sig
      · simp only [Suite.verify, hd, ite_eq_left hv, Suite.oracleTranscript,
          simulateQ_bind, simulateQ_pure, simulate_querySecond,
          simulate_queryFirst, simulate_queryCombine, bind_assoc]
        apply KeyGrow.then (first_keys _) (by omega)
        intro h₂
        apply KeyGrow.then (second_keys _) (by omega)
        intro h₁
        exact KeyGrow.then (combiner_keys false _) (by omega) (fun _ => KeyGrow.pure _ _)
      · simp only [Suite.verify, hd, ite_eq_right hv, simulateQ_pure]
        exact KeyGrow.pure _ _

omit [DecidableEq A₂] in
theorem source_combine_keys (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (oa : OracleComp SigningBase (Message × Envelope)) (q : Nat)
    (hq : IsQueryBoundP oa combineCharged q) (s : State) (z : (Message × Envelope) × State)
    (hz : z ∈ support ((simulateQ (handler P x₂ y) oa).run s)) :
    z.2.combine.keys.length ≤ s.combine.keys.length + q := by
  apply hq.cost_le_of_mem_support_run_simulateQ (fun t : State => t.combine.keys.length)
    (fun t ht st w hw => ?_) (fun t ht st w hw => ?_) s z hz
  · simpa [ht] using (handler_keys P x₂ y t st w hw).2
  · simpa [ht] using (handler_keys P x₂ y t st w hw).2

/-- Full combiner-key count, rather than the deduplicated digest-field count.
The prefix form above is used at adaptive signing calls. -/
theorem main_combine_keys (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (qaC qs : Nat)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs)
    (out : Output A₁) (hout : out ∈ support (main P adv y)) :
    out.state.combine.keys.length ≤ qaC + qs + 1 := by
  rw [main] at hout
  obtain ⟨x₂, _, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨r, hr, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨last, hv, hout⟩ := mem_support_bind_peel _ _ hout
  rw [mem_support_pure_iff] at hout
  subst out
  change last.2.combine.keys.length ≤ qaC + qs + 1
  have hc := source_combine_keys P x₂ y _ _ ((haC _ _).or (hs _ _)) {} r hr
  have hg := verify_keys P _ r.1.1 r.1.2 r.2 last hv
  change r.2.combine.keys.length ≤ 0 + (qaC + qs) at hc
  have := hg.2
  omega

end DualCurveSecurity.FirstReduction
