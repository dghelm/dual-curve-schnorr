module

public import DualCurveSecurity.Source.Reduction.Recorded
public import VCVio.OracleComp.QueryTracking.QueryBound.Counter

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

def Grow (rank : State → Nat) {V : Type} (p : Run V) (n : Nat) : Prop :=
  ∀ s z, z ∈ support (p.run s) → rank z.2 ≤ rank s + n

theorem Grow.pure (rank : State → Nat) {V : Type} (v : V) (n : Nat) : Grow rank (pure v) n := by
  intro s z hz
  rw [StateT.run_pure, mem_support_pure_iff] at hz
  subst z
  exact Nat.le_add_right _ _

theorem Grow.get (rank : State → Nat) : Grow rank get 0 := by
  intro s z hz
  rw [StateT.run_get, mem_support_pure_iff] at hz
  subst z
  exact Nat.le_refl _

theorem Grow.bind {rank : State → Nat} {V W : Type} {p : Run V} {f : V → Run W} {a b n : Nat}
    (hp : Grow rank p a) (hf : ∀ v, Grow rank (f v) b) (hn : a + b ≤ n) : Grow rank (p >>= f) n := by
  intro s z hz
  rw [StateT.run_bind] at hz
  obtain ⟨v, hv, hz⟩ := mem_support_bind_peel _ _ hz
  have h₁ := hp s v hv
  have h₂ := hf v.1 v.2 z hz
  omega

theorem Grow.mono {rank : State → Nat} {V : Type} {p : Run V} {a b : Nat}
    (hp : Grow rank p a) (hab : a ≤ b) : Grow rank p b := by
  intro s z hz
  have h := hp s z hz
  omega

theorem Grow.then {rank : State → Nat} {V W : Type} {p : Run V} {f : V → Run W} {a n : Nat}
    (hp : Grow rank p a) (hn : a ≤ n) (hf : ∀ v, Grow rank (f v) (n-a)) : Grow rank (p >>= f) n :=
  hp.bind hf (by omega)

theorem Grow.lift (rank : State → Nat) {V : Type} (p : OracleComp FocusSpec V) : Grow rank (liftM p) 0 := by
  intro s z hz
  have he : (liftM p : Run V).run s = (fun v => (v, s)) <$> p := by simp
  rw [he, support_map] at hz
  obtain ⟨v, _, rfl⟩ := hz
  exact Nat.le_refl _

abbrev definitions (s : State) : Nat := s.cache.keys.length

theorem hash_grow (side : Survivor) (adv : Bool) (b : Bytes) : Grow definitions (answerHash side adv b) 1 := by
  intro s z hz
  cases answerHash_step side adv b s z hz <;>
    simp [definitions, recordInner, recordCombine, fresh64, Managed.Table.insert]

theorem returnReply_grow (m : Message) (bs : Envelope) : Grow definitions (returnReply m bs) 0 := by
  intro s z hz
  rw [returnReply_run, mem_support_pure_iff] at hz
  subst z
  exact Nat.le_refl _

theorem fail_grow (m : Message) : Grow definitions (fail m) 0 := by
  intro s z hz
  rw [fail_run, mem_support_pure_iff] at hz
  subst z
  exact Nat.le_refl _

theorem program_grow (side : Survivor) (w : StoredReply) : Grow definitions (program side w) 1 := by
  intro s z hz
  cases hc : s.cache.lookup w.input with
  | some cell =>
    rw [program_hit side s w (by simp [hc]), fail_run, mem_support_pure_iff] at hz
    subst z
    exact Nat.le_add_right _ _
  | none =>
    rw [program_miss side s w hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact Nat.le_refl _

/-- A pathwise weighted budget: one definition per adversary hash query and
three per signing request. Both syntactic budgets are retained exactly. -/
theorem cost_le_two_budgets (rank : State → Nat) {ι V : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec Run) (p q : spec.Domain → Prop) [DecidablePred p] [DecidablePred q]
    (hstep : ∀ a s z, z ∈ support ((impl a).run s) →
      rank z.2 ≤ rank s + (if p a then 1 else 0) + 3 * (if q a then 1 else 0))
    (oa : OracleComp spec V) (na nb : Nat) (ha : IsQueryBoundP oa p na) (hb : IsQueryBoundP oa q nb)
    (s : State) (z : V × State) (hz : z ∈ support ((simulateQ impl oa).run s)) :
    rank z.2 ≤ rank s + na + 3 * nb := by
  induction oa using OracleComp.inductionOn generalizing na nb s z with
  | pure v =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    change rank s ≤ rank s + na + 3 * nb
    omega
  | query_bind a next ih =>
    rw [isQueryBoundP_query_bind_iff] at ha hb
    rw [simulateQ_query_bind, StateT.run_bind] at hz
    obtain ⟨u, hu, hz⟩ := mem_support_bind_peel _ _ hz
    have hn := ih u.1 _ _ (ha.2 u.1) (hb.2 u.1) u.2 z hz
    have hs := hstep a s u hu
    by_cases hp : p a <;> by_cases hq : q a <;> simp_all only [↓reduceIte, not_true_eq_false,
      not_false_eq_true, false_or, true_or] <;> omega

/-- Cache-definition specialization of the generic weighted resource bound. -/
theorem definitions_le_two_budgets {ι V : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec Run) (p q : spec.Domain → Prop) [DecidablePred p] [DecidablePred q]
    (hstep : ∀ a s z, z ∈ support ((impl a).run s) →
      definitions z.2 ≤ definitions s + (if p a then 1 else 0) + 3 * (if q a then 1 else 0))
    (oa : OracleComp spec V) (na nb : Nat) (ha : IsQueryBoundP oa p na) (hb : IsQueryBoundP oa q nb)
    (s : State) (z : V × State) (hz : z ∈ support ((simulateQ impl oa).run s)) :
    definitions z.2 ≤ definitions s + na + 3 * nb :=
  cost_le_two_budgets definitions impl p q hstep oa na nb ha hb s z hz

end DualCurveSecurity.Source.Reduction
