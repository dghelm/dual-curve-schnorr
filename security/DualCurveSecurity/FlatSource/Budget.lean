module
public import DualCurveSecurity.FlatSource.SigningLog
@[expose] public section
namespace DualCurveSecurity.FlatSource
open DCS OracleSpec OracleComp

theorem translate_hash_bound {V : Type} (oa : OracleComp SigningBase V) (qa : Nat)
    (h : IsQueryBoundP oa hashQuery qa) :
    IsQueryBoundP (simulateQ translate oa) Flat.hashQuery qa := by
  apply h.simulateQ_of_step
  · rintro ((n | b) | m) hq
    · cases hq
    · simp [translate,HasQuery.query]
    · cases hq
  · rintro ((n | b) | m) hq
    · simp [translate,HasQuery.query]
    · exact (hq trivial).elim
    · by_cases hc : m.1 = [] <;> simp [translate,hc,HasQuery.query]

theorem translate_sign_bound {V : Type} (oa : OracleComp SigningBase V) (qs : Nat)
    (h : IsQueryBoundP oa signQuery qs) :
    IsQueryBoundP (simulateQ translate oa) Flat.signQuery qs := by
  apply h.simulateQ_of_step
  · rintro (q | m) hq
    · cases hq
    · by_cases hc : m.1 = [] <;> simp [translate,hc,HasQuery.query]
  · rintro ((n | b) | m) hq
    · simp [translate,HasQuery.query]
    · simp [translate,HasQuery.query]
    · exact (hq trivial).elim

end DualCurveSecurity.FlatSource
