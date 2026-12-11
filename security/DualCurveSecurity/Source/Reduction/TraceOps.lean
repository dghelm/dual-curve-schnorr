module

public import DualCurveSecurity.Source.Reduction.TraceBridge

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

theorem returnReply_traced (side : Survivor) (m : Message) (bs : Envelope) :
    Traced side (returnReply m bs) := by
  unfold returnReply
  apply Traced.bind
  · exact Traced.modify _ (fun _ => rfl)
  · intro _
    exact Traced.pure bs

theorem fail_traced (side : Survivor) (m : Message) : Traced side (fail m) := by
  unfold fail
  apply Traced.bind
  · exact Traced.modify _ (fun _ => rfl)
  · intro _
    exact returnReply_traced side m none

theorem answerHash_traced (side : Survivor) (adv : Bool) (b : Bytes) :
    Traced side (answerHash side adv b) := by
  unfold answerHash
  apply Traced.get.bind
  intro s
  split
  · cases hc : s.cache.lookup b with
    | some entry => exact modify_observe_return_traced _ _ (fun _ => rfl) entry.1
    | none =>
      cases adv with
      | true =>
        dsimp only
        rw [← bind_assoc]
        apply (modify_observe_traced _ _ (fun _ => rfl)).bind
        intro _
        apply (query_traced (.inr (.inr ())) (fun _ => rfl)).bind
        intro h
        apply Traced.bind
        · exact Traced.modify _ (fun _ => rfl)
        · intro _
          exact Traced.pure h
      | false =>
        dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← bind_assoc]
        apply (modify_observe_traced _ _ (fun _ => rfl)).bind
        intro _
        apply (privateSample_traced _).bind
        intro h
        apply Traced.bind
        · exact Traced.modify _ (fun _ => rfl)
        · intro _
          exact Traced.pure h
  · cases hc : s.cache.lookup b with
    | some entry => exact modify_observe_return_traced _ _ (fun _ => rfl) entry.1
    | none =>
      apply (privateSample_traced _).bind
      intro h
      exact modify_observe_return_traced _ _ (fun _ => rfl) h

theorem program_traced (side : Survivor) (w : StoredReply) : Traced side (program side w) := by
  unfold program
  apply Traced.get.bind
  intro s
  split
  · exact fail_traced side w.message
  · exact modify_observe_return_traced _ _ (fun _ => rfl) w.envelope

theorem base_traced (side : Survivor) (adv : Bool) (q : Source.Base.Domain) :
    Traced side (baseImpl side adv q) := by
  rcases q with n | b
  · exact query_traced (.inl n) (fun _ => rfl)
  · exact answerHash_traced side adv b

end DualCurveSecurity.Source.Reduction
