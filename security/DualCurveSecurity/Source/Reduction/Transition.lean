module

public import DualCurveSecurity.Source.Reduction.Equations

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

/-- Four deterministic post-state shapes for a shared-cache query. Fresh
answers remain unrestricted here; their probabilities are handled separately. -/
inductive HashStep (side : Survivor) (adv : Bool) (b : Bytes) (s : State) : Challenge × State → Prop
  | innerHit (e : Challenge) (o : Origin) (hb : b.length ≠ 64) (hc : s.cache.lookup b = some (e, o)) :
      HashStep side adv b s (e, recordInner s b e false)
  | innerMiss (e : Challenge) (hb : b.length ≠ 64) (hc : s.cache.lookup b = none) :
      HashStep side adv b s (e, recordInner s b e true)
  | combineHit (e : Challenge) (o : Origin) (hb : b.length = 64) (hc : s.cache.lookup b = some (e, o)) :
      HashStep side adv b s (e, recordCombine side s b)
  | combineMiss (e : Challenge) (hb : b.length = 64) (hc : s.cache.lookup b = none) :
      HashStep side adv b s (e, fresh64 side adv s b e)

theorem answerHash_step (side : Survivor) (adv : Bool) (b : Bytes) (s : State)
    (z : Challenge × State) (hz : z ∈ support ((answerHash side adv b).run s)) : HashStep side adv b s z := by
  by_cases hb : b.length = 64
  · cases hc : s.cache.lookup b with
    | some cell =>
      rw [answerHash_64_hit side adv b s cell.1 cell.2 hb hc, support_map] at hz
      obtain ⟨_, _, rfl⟩ := hz
      exact HashStep.combineHit _ _ hb hc
    | none =>
      rw [answerHash_64_miss side adv b s hb hc] at hz
      obtain ⟨_, _, hz⟩ := mem_support_bind_peel _ _ hz
      cases adv <;>
        (obtain ⟨e, _, hz⟩ := mem_support_bind_peel _ _ hz
         rw [mem_support_pure_iff] at hz
         subst z
         exact HashStep.combineMiss e hb hc)
  · cases hc : s.cache.lookup b with
    | some cell =>
      rw [answerHash_inner_hit side adv b s cell.1 cell.2 hb hc, support_map] at hz
      obtain ⟨_, _, rfl⟩ := hz
      exact HashStep.innerHit _ _ hb hc
    | none =>
      rw [answerHash_inner_miss side adv b s hb hc] at hz
      obtain ⟨e, _, hz⟩ := mem_support_bind_peel _ _ hz
      obtain ⟨_, _, rfl⟩ := mem_support_map_peel _ _ hz
      exact HashStep.innerMiss e hb hc

abbrev CacheExtends (s t : State) := DualCurveSecurity.Strong.Extends s.cache t.cache

theorem HashStep.extends {side adv b s z} (h : HashStep side adv b s z) : CacheExtends s z.2 := by
  cases h with
  | innerHit => exact DualCurveSecurity.Strong.Extends.refl _
  | combineHit => exact DualCurveSecurity.Strong.Extends.refl _
  | innerMiss e hb hc => exact DualCurveSecurity.Strong.extends_insert _ _ _ hc
  | combineMiss e hb hc => exact DualCurveSecurity.Strong.extends_insert _ _ _ hc

theorem HashStep.other {side adv b s z} (h : HashStep side adv b s z) (x : Bytes) (hx : x ≠ b) :
    z.2.cache.lookup x = s.cache.lookup x := by
  cases h with
  | innerHit => rfl
  | combineHit => rfl
  | innerMiss e hb hc => exact Managed.Table.lookup_insert_ne _ _ _ _ hx
  | combineMiss e hb hc => exact Managed.Table.lookup_insert_ne _ _ _ _ hx

theorem HashStep.replyLog {side adv b s z} (h : HashStep side adv b s z) : z.2.replyLog = s.replyLog := by
  cases h <;> rfl

theorem HashStep.programmed {side adv b s z} (h : HashStep side adv b s z) : z.2.programmed = s.programmed := by
  cases h <;> rfl

theorem HashStep.lookup {side adv b s z} (h : HashStep side adv b s z) : z.2.lookup b = some z.1 := by
  cases h <;> simp [State.lookup, recordInner, recordCombine, fresh64, *]

theorem HashStep.signing_back {side adv b s z} (h : HashStep side adv b s z)
    (x : Bytes) (e : Challenge) (hx : z.2.cache.lookup x = some (e, .signing)) :
    s.cache.lookup x = some (e, .signing) := by
  by_cases he : x = b
  · subst x
    cases h with
    | innerHit => exact hx
    | combineHit => exact hx
    | innerMiss => simp [recordInner, Managed.Table.lookup_insert] at hx
    | combineMiss => cases adv <;> simp [fresh64, Managed.Table.lookup_insert] at hx
  · rw [h.other x he] at hx
    exact hx

end DualCurveSecurity.Source.Reduction
