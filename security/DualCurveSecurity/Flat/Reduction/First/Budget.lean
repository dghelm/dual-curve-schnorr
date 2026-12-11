module

public import DualCurveSecurity.Flat.Reduction.RunBudget
public import DualCurveSecurity.Flat.Reduction.First.Focus

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.First
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem signTail_budget (P : Parameters A₁ A₂) (x : Nonzero F₂) (y : A₁)
    (m : Message) (e : Challenge) (r : A₁) (response : F₁) :
    RunBudget (signTail P x y m e r response) 2 := by
  unfold signTail
  apply _root_.DualCurveSecurity.Source.Reduction.RunBudget.then (nonzero_budget _ _) (by omega)
  intro k
  exact program_budget _ _ _ _

omit [DecidableEq A₂] in
theorem sign_budget (P : Parameters A₁ A₂) (x : Nonzero F₂) (y : A₁) (m : Message) :
    RunBudget (sign P x y m) 4 := by
  unfold sign
  split
  · exact (returnReply_budget m none).mono (by omega)
  · split
    · exact (fail_budget m).mono (by omega)
    · apply _root_.DualCurveSecurity.Source.Reduction.RunBudget.then challenge_budget (by omega)
      intro e
      apply _root_.DualCurveSecurity.Source.Reduction.RunBudget.then field₁_budget (by omega)
      intro response
      dsimp only
      split
      · exact (fail_budget m).mono (by omega)
      · exact signTail_budget P x y m e _ response

omit [DecidableEq A₂] in
theorem handler_budget (P : Parameters A₁ A₂) (x : Nonzero F₂) (y : A₁)
    (q : Flat.SigningBase.Domain) : RunBudget (handler P x y q) 4 := by
  rcases q with q | m
  · exact (base_budget true q).mono (by omega)
  · exact sign_budget P x y m

theorem verify_budget (P : Parameters A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope) :
    RunBudget (simulateQ (baseImpl false) (Flat.verify P pk m bs)) 2 := by
  cases bs with
  | none => simp only [Flat.verify, simulateQ_pure]; exact _root_.DualCurveSecurity.Source.Reduction.RunBudget.pure _ _
  | some bytes =>
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | error err => simp only [Flat.verify, hd, simulateQ_pure]; exact _root_.DualCurveSecurity.Source.Reduction.RunBudget.pure _ _
    | ok sig =>
      by_cases hv : Flat.earlyValid P pk m sig
      · have he : simulateQ (baseImpl false) (Flat.verify P pk m (some bytes)) = (do
            let e ← answerHash false (Flat.flatInput P (P.reconstructed pk sig).1
              (P.reconstructed pk sig).2 pk.1 pk.2 m)
            pure (decide (e = sig.challenge))) := by
          simp [Flat.verify,hd,hv,Flat.oracleTranscript,Flat.queryHash,HasQuery.query,baseImpl]
          rfl
        rw [he]
        exact _root_.DualCurveSecurity.Source.Reduction.RunBudget.then (hash_budget _ _) (by omega) (fun _ => _root_.DualCurveSecurity.Source.Reduction.RunBudget.pure _ _)
      · simp only [Flat.verify, hd, ite_eq_right hv, simulateQ_pure]; exact _root_.DualCurveSecurity.Source.Reduction.RunBudget.pure _ _

/-- Counts all source primitive requests, including deterministic spy requests.
Each request interprets to at most one primitive integer draw. -/
theorem main_budget (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁) (N : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    IsQueryBoundP (main P adv y) (fun _ => True) (4*N+3) := by
  rw [main_eq_run, isQueryBoundP_map_iff]
  have h : RunBudget (mainRun P adv y) (4*N+3) := by
    unfold mainRun
    apply _root_.DualCurveSecurity.Source.Reduction.RunBudget.then (nonzero_budget _ _) (by omega)
    intro x
    have ha : RunBudget (simulateQ (handler P x y) (adv.main (y, x.val • P.second.generator) x.val)) (4*N) := by
      intro s
      simpa only [Nat.mul_comm] using IsQueryBoundP.simulateQ_run_of_step_le
        (hN _ _) (fun q _ t => handler_budget P x y q t)
        (fun _ h => False.elim (h trivial)) s
    apply _root_.DualCurveSecurity.Source.Reduction.RunBudget.then ha (by omega)
    rintro ⟨other, m, bs⟩
    apply _root_.DualCurveSecurity.Source.Reduction.RunBudget.then (verify_budget P _ m bs) (by omega)
    intro v
    exact _root_.DualCurveSecurity.Source.Reduction.RunBudget.then _root_.DualCurveSecurity.Source.Reduction.RunBudget.get (by omega) (fun _ => _root_.DualCurveSecurity.Source.Reduction.RunBudget.pure _ _)
  exact h {}

theorem fork_query_bound (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qb : Nat) (y : A₁)
    (charged : FocusSpec.Domain → Prop) [DecidablePred charged] (N : Nat)
    (hN : IsQueryBoundP (main P adv y) charged N) :
    IsQueryBoundP (fork P adv qb y) charged (N+N) := by
  have h := isQueryBoundP_contextFork charged (main P adv y) (fun _ => qb)
    (.inr (.inr ())) (selector qb) N hN
  change IsQueryBoundP (Option.map PFunctor.FreeM.Cursor.SelectedForkView.outputs <$>
    contextForkWitness (main P adv y) (fun _ => qb) (.inr (.inr ())) (selector qb)) charged (N+N) at h
  rw [isQueryBoundP_map_iff] at h
  simpa only [fork, richFork, ResidueFork.residueFork, isQueryBoundP_map_iff] using h

/-- Worst-case replay count includes aborted and unsuccessful branches. This
is a count of primitive draws; it is not a machine-checked running-time bound. -/
theorem solver_budget (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁) (qb N : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    IsQueryBoundP (solver P adv qb y) (fun _ => True) (2*(4*N+3)) := by
  rw [solver, isQueryBoundP_map_iff]
  have h : IsQueryBoundP (fork P adv qb y) (fun _ => True) (2*(4*N+3)) := by
    simpa only [two_mul] using fork_query_bound P adv qb y (fun _ => True) (4*N+3) (main_budget P adv y N hN)
  exact h.simulateQ_of_step (fun q _ => primitive_budget q) (fun _ h => (h trivial).elim)

end DualCurveSecurity.Flat.Reduction.First
