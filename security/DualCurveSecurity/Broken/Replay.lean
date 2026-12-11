module

public import DualCurveSecurity.Broken.Forwarding
public import VCVio.CryptoFoundations.ReplayForkCost

/-! Deterministically answering auxiliary queries preserves the focused occurrence, its
first answer and its residual program. This compares the observable fork, whose two
trees have different path types before and after interpretation. -/

@[expose] public section
namespace DualCurveSecurity.Broken

open OracleSpec OracleComp PFunctor.FreeM
open scoped PFunctor

variable {ι κ α : Type} {base : OracleSpec ι} {service : OracleSpec κ}
variable (answer : (q : κ) → service.Range q)


/-- Reinsert the deterministic replies into a path of the interpreted program. -/
def expandPath : (t : PFunctor.FreeM (base + service).toPFunctor α) → Path (toFreeM (resolve answer t)) → Path t
  | .pure _, _ => ⟨⟩
  | .liftBind (.inl _) k, ⟨u, path⟩ => ⟨u, expandPath (k u) path⟩
  | .liftBind (.inr q) k, path => ⟨answer q, expandPath (k (answer q)) path⟩

theorem output_expandPath (t : PFunctor.FreeM (base + service).toPFunctor α)
    (p : Path (toFreeM (resolve answer t))) :
    output t (expandPath answer t p) = output (toFreeM (resolve answer t)) p := by
  induction t using PFunctor.FreeM.rec with
  | pure => rfl
  | liftBind q k ih =>
    cases q with
    | inl q => obtain ⟨u, p⟩ := p; exact ih u p
    | inr q => exact ih (answer q) p

/-- Resolving an entire path execution restores precisely the unique consistent service replies. -/
theorem resolve_withPath (t : PFunctor.FreeM (base + service).toPFunctor α) :
    resolve answer (ofFreeM (withPath t)) =
      (expandPath answer t) <$> ofFreeM (withPath (toFreeM (resolve answer t))) := by
  induction t using PFunctor.FreeM.rec with
  | pure => rfl
  | liftBind q k ih =>
    cases q with
    | inl q =>
      change OracleComp.queryBind q (fun u => resolve answer
        (ofFreeM (PFunctor.FreeM.map _ (withPath (k u))))) = OracleComp.queryBind q _
      congr 1
      funext u
      change resolve answer ((fun tail => (⟨u, tail⟩ : Path (liftBind (P := (base + service).toPFunctor) (.inl q) k))) <$>
        ofFreeM (withPath (k u))) = expandPath answer (liftBind (P := (base + service).toPFunctor) (.inl q) k) <$>
          ((fun tail => ⟨u, tail⟩) <$> ofFreeM (withPath (toFreeM (resolve answer (k u)))))
      rw [resolve_map, ih]
      simp only [Functor.map_map]
      exact (Functor.map_map (f := OracleComp base)
        (fun tail => (⟨u, tail⟩ : Path (toFreeM (resolve answer (liftBind (P := (base + service).toPFunctor) (.inl q) k)))))
        (expandPath answer (liftBind (P := (base + service).toPFunctor) (.inl q) k))
        (ofFreeM (withPath (toFreeM (resolve answer (k u)))))).symm
    | inr q =>
      change resolve answer ((fun tail => (⟨answer q, tail⟩ : Path (liftBind (P := (base + service).toPFunctor) (.inr q) k))) <$>
        ofFreeM (withPath (k (answer q)))) = _
      rw [resolve_map, ih]
      simp only [Functor.map_map]
      rfl

open PFunctor.FreeM.Cursor

/-- The first focused answer and continuation at an ordinal on a realized path. -/
def frameAt [DecidableEq ι] (i : ι) (t : PFunctor.FreeM base.toPFunctor α)
    (path : Path t) (n : Nat) : Option (base.Range i × (base.Range i → OracleComp base α)) :=
  (locateAt? (P := base.toPFunctor) i t path n).map fun loc =>
    (loc.completion.answer, loc.occurrence.resume)

private theorem frameAt_other [DecidableEq ι] (i q : ι) (h : q ≠ i)
    (k : base.Range q → PFunctor.FreeM base.toPFunctor α) (u : base.Range q) (p : Path (k u)) (n : Nat) :
    frameAt i (liftBind q k) ⟨u,p⟩ n = frameAt i (k u) p n := by
  unfold frameAt
  rw [locateAt?_liftBind_other (P := base.toPFunctor) h k u p n, Option.map_map]
  rfl

private theorem frameAt_zero [DecidableEq ι] (i : ι)
    (k : base.Range i → PFunctor.FreeM base.toPFunctor α) (u : base.Range i) (p : Path (k u)) :
    frameAt i (liftBind i k) ⟨u,p⟩ 0 = some (u,k) := by
  rw [frameAt, locateAt?_liftBind_same_zero]
  rfl

private theorem frameAt_succ [DecidableEq ι] (i : ι)
    (k : base.Range i → PFunctor.FreeM base.toPFunctor α) (u : base.Range i) (p : Path (k u)) (n : Nat) :
    frameAt i (liftBind i k) ⟨u,p⟩ (n+1) = frameAt i (k u) p n := by
  unfold frameAt
  rw [locateAt?_liftBind_same_succ (P := base.toPFunctor) i k u p n, Option.map_map]
  rfl

theorem frameAt_resolve [DecidableEq ι] [DecidableEq κ] (i : ι)
    (t : PFunctor.FreeM (base + service).toPFunctor α) (p : Path (toFreeM (resolve answer t))) (n : Nat) :
    (frameAt (Sum.inl i) t (expandPath answer t p) n).map
      (fun (a, k) => (a, fun b => resolve answer (k b))) =
        frameAt i (toFreeM (resolve answer t)) p n := by
  induction t using PFunctor.FreeM.rec generalizing n with
  | pure => rfl
  | liftBind q k ih =>
    cases q with
    | inr q =>
      change (frameAt (Sum.inl i) (liftBind (Sum.inr q) k) ⟨answer q, _⟩ n).map _ = _
      rw [frameAt_other _ _ Sum.inr_ne_inl]
      exact ih (answer q) p n
    | inl q =>
      obtain ⟨u,p⟩ := p
      change (frameAt (Sum.inl i) (liftBind (Sum.inl q) k) ⟨u, _⟩ n).map _ =
        frameAt i (liftBind q (fun v => toFreeM (resolve answer (k v)))) ⟨u,p⟩ n
      by_cases heq : q = i
      · subst q
        cases n with
        | zero =>
          rw [frameAt_zero (base := base + service) _ k u _,
            frameAt_zero (base := base) i (fun v => toFreeM (resolve answer (k v))) u p]
          rfl
        | succ n =>
          rw [frameAt_succ (base := base + service) _ k u _ n,
            frameAt_succ (base := base) i (fun v => toFreeM (resolve answer (k v))) u p n]
          exact ih u p n
      · rw [frameAt_other (base := base + service) _ _ (fun h => heq (Sum.inl.inj h)) k u _ n,
          frameAt_other (base := base) _ _ heq (fun v => toFreeM (resolve answer (k v))) u p n]
        exact ih u p n

end DualCurveSecurity.Broken
