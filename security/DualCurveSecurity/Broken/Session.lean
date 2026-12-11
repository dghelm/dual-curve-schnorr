module

public import DualCurveSecurity.Broken.Forwarding

/-! Lift the existing managed signing handler while leaving the companion service visible.
An auxiliary query returns to the adversary with exactly the preceding managed state. -/

@[expose] public section
namespace DualCurveSecurity.Broken
open OracleSpec OracleComp

variable {ι κ τ α σ : Type} {base : OracleSpec ι} {service : OracleSpec κ}
    {src : OracleSpec τ}

def embed (program : OracleComp base α) : OracleComp (base + service) α :=
  simulateQ (fun q => liftM ((base + service).query (.inl q))) program

theorem resolve_embed (answer : (q : κ) → service.Range q) (t : OracleComp base α) :
    resolve answer (embed (service := service) t) = t := by
  induction t using OracleComp.inductionOn with
  | pure => rfl
  | query_bind q k ih =>
    change queryBind q (fun u => resolve answer (embed (k u))) = queryBind q k
    congr 1
    funext u
    exact ih u

def forwardHandler (handler : QueryImpl src (StateT σ (OracleComp base))) :
    QueryImpl (src + service) (StateT σ (OracleComp (base + service))) :=
  QueryImpl.add (m := StateT σ (OracleComp (base + service)))
    (fun q s => embed ((handler q).run s))
    (fun q s => (fun a => (a, s)) <$>
      (liftM ((base + service).query (.inr q)) : OracleComp (base + service) _))

theorem resolve_session (answer : (q : κ) → service.Range q)
    (handler : QueryImpl src (StateT σ (OracleComp base)))
    (program : OracleComp (src + service) α) (s : σ) :
    resolve answer ((simulateQ (forwardHandler handler) program).run s) =
      (simulateQ handler (resolve answer program)).run s := by
  induction program using OracleComp.inductionOn generalizing s with
  | pure => rfl
  | query_bind q k ih =>
    cases q with
    | inl q =>
      change resolve answer (embed ((handler q).run s) >>= fun (a,t) =>
        (simulateQ (forwardHandler handler) (k a)).run t) =
        ((handler q).run s >>= fun (a,t) => (simulateQ handler (resolve answer (k a))).run t)
      rw [resolve_bind, resolve_embed]
      congr 1
      funext z
      exact ih z.1 z.2
    | inr q => exact ih (answer q) s

/-- Separate predicates for ordinary primitive draws and companion queries. -/
def serviceQuery : ι ⊕ κ → Prop := Sum.elim (fun _ => False) (fun _ => True)

instance : DecidablePred (serviceQuery (ι := ι) (κ := κ))
  | .inl _ => isFalse id
  | .inr _ => isTrue trivial

theorem embed_budget (t : OracleComp base α) {N : Nat}
    (p : ι ⊕ κ → Prop) [DecidablePred p]
    (h : IsQueryBoundP t (fun q => p (.inl q)) N) :
    IsQueryBoundP (embed (service := service) t) p N := by
  refine h.simulateQ_of_step (fun q _ => ?_) (fun q hq => ?_)
  · exact (isQueryBoundP_query_iff p (.inl q) 1).2 (fun _ => Nat.zero_lt_succ 0)
  · exact (isQueryBoundP_query_iff p (.inl q) 0).2 (fun hp => (hq hp).elim)

theorem embed_service_free (t : OracleComp base α) :
    IsQueryBoundP (embed (service := service) t) serviceQuery 0 := by
  apply embed_budget
  induction t using OracleComp.inductionOn with
  | pure => simp
  | query_bind q k ih =>
    exact (isQueryBoundP_query_bind_iff _ q k 0).2 ⟨Or.inl id, ih⟩

theorem session_service_budget (handler : QueryImpl src (StateT σ (OracleComp base)))
    {program : OracleComp (src + service) α} {N : Nat}
    (h : IsQueryBoundP program serviceQuery N) (s : σ) :
    IsQueryBoundP ((simulateQ (forwardHandler handler) program).run s) serviceQuery N := by
  apply h.simulateQ_run_of_step _ _ s
  · rintro (q|q) hq t
    · exact False.elim hq
    · change IsQueryBoundP ((fun a => (a,t)) <$> (liftM ((base + service).query (.inr q)) : OracleComp (base + service) _)) _ 1
      simp
  · rintro (q|q) hq t
    · exact embed_service_free _
    · exact False.elim (hq trivial)

/-- Interpret ordinary primitives, forwarding the service unchanged. -/
def forwardPrimitives (impl : QueryImpl base ProbComp) :
    QueryImpl (base + service) (OracleComp (unifSpec + service)) :=
  QueryImpl.add (m := OracleComp (unifSpec + service)) (fun q => embed (impl q))
    (fun q => liftM ((unifSpec + service).query (.inr q)))

theorem resolve_primitives (answer : (q : κ) → service.Range q) (impl : QueryImpl base ProbComp)
    (t : OracleComp (base + service) α) :
    resolve answer (simulateQ (forwardPrimitives impl) t) = simulateQ impl (resolve answer t) := by
  induction t using OracleComp.inductionOn with
  | pure => rfl
  | query_bind q k ih =>
    cases q with
    | inl q =>
      change resolve answer (embed (impl q) >>= fun u => simulateQ (forwardPrimitives impl) (k u)) =
        (impl q >>= fun u => simulateQ impl (resolve answer (k u)))
      rw [resolve_bind, resolve_embed]
      congr 1
      funext u
      exact ih u
    | inr q => exact ih (answer q)

theorem primitive_service_budget (impl : QueryImpl base ProbComp)
    {t : OracleComp (base + service) α} {n : Nat} (h : IsQueryBoundP t serviceQuery n) :
    IsQueryBoundP (simulateQ (forwardPrimitives impl) t) serviceQuery n := by
  apply h.simulateQ_of_step
  · rintro (q|q) hq
    · exact False.elim hq
    · exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.zero_lt_succ 0)
  · rintro (q|q) hq
    · exact embed_service_free _
    · exact False.elim (hq trivial)

theorem primitive_draw_budget (impl : QueryImpl base ProbComp)
    (hstep : ∀ q, IsQueryBoundP (impl q) (fun _ => True) 1)
    {t : OracleComp (base + service) α} {n : Nat} (h : IsQueryBoundP t (ordinary fun _ => True) n) :
    IsQueryBoundP (simulateQ (forwardPrimitives impl) t) (ordinary fun _ => True) n := by
  apply h.simulateQ_of_step
  · rintro (q|q) hq
    · exact embed_budget _ _ (hstep q)
    · exact False.elim hq
  · rintro (q|q) hq
    · exact False.elim (hq trivial)
    · exact (isQueryBoundP_query_iff _ _ 0).2 False.elim

end DualCurveSecurity.Broken
