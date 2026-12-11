module

public import DualCurveSecurity.Broken.Session
public import DualCurveSecurity.Broken.Fork

/-! A single simulator run brackets the adversary between ordinary setup and final
verification. Only the adversary can issue a companion-DL query. -/

@[expose] public section
namespace DualCurveSecurity.Broken
open OracleSpec OracleComp

variable {ι κ τ α σ key out : Type} {base : OracleSpec ι} {service : OracleSpec κ}
    {src : OracleSpec τ}
variable (setup : OracleComp base key) (handler : key → QueryImpl src (StateT σ (OracleComp base)))
    (adv : key → OracleComp (src + service) α) (initial : σ)
    (finish : key → α → σ → OracleComp base out)

def source : OracleComp (base + service) out := do
  let key ← embed setup
  let (a,s) ← (simulateQ (forwardHandler (handler key)) (adv key)).run initial
  embed (finish key a s)

theorem resolve_source (answer : (q : κ) → service.Range q) :
    resolve answer (source setup handler adv initial finish) = (do
      let key ← setup
      let (a,s) ← (simulateQ (handler key) (resolve answer (adv key))).run initial
      finish key a s) := by
  unfold source
  rw [resolve_bind, resolve_embed]
  congr 1
  funext key
  rw [resolve_bind, resolve_session]
  congr 1
  funext z
  exact resolve_embed _ _

theorem source_service_budget (qO : Nat) (h : ∀ k, IsQueryBoundP (adv k) serviceQuery qO) :
    IsQueryBoundP (source setup handler adv initial finish) serviceQuery qO := by
  unfold source
  simpa only [Nat.zero_add] using isQueryBoundP_bind (embed_service_free setup) fun k _ => by
    simpa only [Nat.add_zero] using isQueryBoundP_bind
      (session_service_budget (handler k) (h k) initial) fun z _ => embed_service_free (finish k z.1 z.2)

theorem source_draw_budget (N : Nat)
    (h : ∀ k, IsQueryBoundP (adv k) (fun _ => True) N)
    (hsetup : IsQueryBoundP setup (fun _ => True) 1)
    (hstep : ∀ k q st, IsQueryBoundP ((handler k q).run st) (fun _ => True) 7)
    (hend : ∀ k a st, IsQueryBoundP (finish k a st) (fun _ => True) 5) :
    IsQueryBoundP (source setup handler adv initial finish) (ordinary fun _ => True) (7*N+6) := by
  unfold source
  have hfirst := embed_budget (service := service) setup (ordinary fun _ => True) hsetup
  have hrest (k : key) : IsQueryBoundP
      ((simulateQ (forwardHandler (handler k)) (adv k)).run initial) (ordinary fun _ => True) (N*7) := by
    apply (h k).simulateQ_run_of_step_le
    · rintro (q|q) _ st
      · exact embed_budget _ _ (hstep k q st)
      · change IsQueryBoundP ((fun a => (a,st)) <$>
          (liftM ((base + service).query (.inr q)) : OracleComp (base + service) _)) _ 7
        simp
    · exact fun _ hn => (hn trivial).elim
  have hsize : 7*N+6 = 1+(N*7+5) := by omega
  rw [hsize]
  apply isQueryBoundP_bind hfirst
  intro k _
  apply isQueryBoundP_bind (hrest k)
  intro z _
  exact embed_budget _ _ (hend k z.1 z.2)

end DualCurveSecurity.Broken
