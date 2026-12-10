module

public import Mathlib.Data.List.GetD
public import Mathlib.Tactic

@[expose] public section

/-! Stage 7.0 deterministic prototype, projected to one surviving inner oracle.
Every inner evaluation (including cache hits and final verification) is recorded.
`combine h` records the surviving digest field of a combiner query, before its answer.
No probability, sampling, serialization, or game correspondence is asserted here. -/
namespace DualCurveSecurity.Fixing

inductive Event (Input Digest : Type) where
  | inner (input : Input) (digest : Digest)
  | combine (digest : Digest)
  deriving DecidableEq

variable {Input Digest : Type}
abbrev Trace (Input Digest : Type) := List (Event Input Digest)

/-- Cached oracle answers agree on repeated inputs. Programming must preserve this. -/
def Consistent (t : Trace Input Digest) : Prop :=
  ∀ (a b : Nat) (x : Input) (h g : Digest),
    t[a]? = some (.inner x h) → t[b]? = some (.inner x g) → h = g

/-- Named bad event: different evaluated inner inputs receive the same digest. -/
def InnerCollision (t : Trace Input Digest) : Prop :=
  ∃ (a b : Nat) (x y : Input) (h : Digest),
    t[a]? = some (.inner x h) ∧ t[b]? = some (.inner y h) ∧ x ≠ y

/-- Named bad event: a first evaluation hits a digest used by an earlier combiner.
Repeating a previously evaluated input does not satisfy the first-evaluation clause. -/
def LateFirstPreimage (t : Trace Input Digest) : Prop :=
  ∃ (c a : Nat) (x : Input) (h : Digest),
    t[c]? = some (.combine h) ∧ t[a]? = some (.inner x h) ∧ c < a ∧
    ∀ (b : Nat), b < a → ∀ g, t[b]? ≠ some (.inner x g)

/-- Outside the late-first event, any evaluated preimage of the selected digest
already had that answer strictly before the combiner query. -/
theorem preimage_before (t : Trace Input Digest) (c a : Nat) (x : Input) (h : Digest)
    (hc : t[c]? = some (.combine h)) (ha : t[a]? = some (.inner x h))
    (hconsistent : Consistent t) (hlate : ¬ LateFirstPreimage t) :
    ∃ b : Nat, b < c ∧ t[b]? = some (.inner x h) := by
  classical
  have hex : ∃ b : Nat, ∃ g, t[b]? = some (.inner x g) := ⟨a, h, ha⟩
  let b := Nat.find hex
  obtain ⟨g, hbg⟩ := Nat.find_spec hex
  change t[b]? = some (.inner x g) at hbg
  have hgh : g = h := hconsistent b a x g h hbg ha
  subst g
  have hfirst : ∀ d : Nat, d < b → ∀ g, t[d]? ≠ some (.inner x g) := by
    intro d hd g hg
    exact Nat.find_min hex hd ⟨g, hg⟩
  have hne : b ≠ c := by
    intro heq
    have hh := hbg
    rw [heq, hc] at hh
    cases hh
  have hle : b ≤ c := by
    by_contra hn
    exact hlate ⟨c, b, x, h, hc, hbg, by omega, hfirst⟩
  exact ⟨b, by omega, hbg⟩

/-- A selected combiner digest has one uniquely determined evaluated inner input,
already in the prefix, outside the two named bad events. -/
theorem selected_query_fixes_input (t : Trace Input Digest) (c a : Nat)
    (x : Input) (h : Digest)
    (hc : t[c]? = some (.combine h)) (ha : t[a]? = some (.inner x h))
    (hconsistent : Consistent t) (hcollision : ¬ InnerCollision t)
    (hlate : ¬ LateFirstPreimage t) :
    (∃ b : Nat, b < c ∧ t[b]? = some (.inner x h)) ∧
      ∀ (d : Nat) (y : Input), t[d]? = some (.inner y h) → y = x := by
  refine ⟨preimage_before t c a x h hc ha hconsistent hlate, ?_⟩
  intro d y hy
  by_contra hne
  exact hcollision ⟨d, a, y, x, h, hy, ha, hne⟩

/-- The commitment agrees across two traces sharing the strict prefix before the
selected query. Each branch separately excludes late preimages and collisions;
inner answers after the fork may differ. `commit` projects the typed inner input. -/
theorem shared_prefix_fixes_commitment {Commitment : Type} (commit : Input → Commitment)
    (t u : Trace Input Digest) (c a b : Nat) (x y : Input) (h : Digest)
    (htc : t[c]? = some (.combine h)) (huc : u[c]? = some (.combine h))
    (hta : t[a]? = some (.inner x h)) (hub : u[b]? = some (.inner y h))
    (ht : Consistent t) (hu : Consistent u)
    (hnt : ¬ InnerCollision t) (hnu : ¬ InnerCollision u)
    (hlt : ¬ LateFirstPreimage t) (hlu : ¬ LateFirstPreimage u)
    (hprefix : ∀ k, k < c → t[k]? = u[k]?) :
    commit x = commit y := by
  obtain ⟨⟨k, hk, htk⟩, _⟩ := selected_query_fixes_input t c a x h htc hta ht hnt hlt
  have huk : u[k]? = some (.inner x h) := (hprefix k hk).symm.trans htk
  have hxy := (selected_query_fixes_input u c b y h huc hub hu hnu hlu).2 k x huk
  exact congrArg commit hxy

end DualCurveSecurity.Fixing
