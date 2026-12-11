module

public import DualCurveSecurity.Source.Reduction.FocusOps
public import DualCurveSecurity.Source.Reduction.Transition

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp
attribute [local implicit_reducible] PFunctor.Idx

theorem Passive.focus_eq {V : Type} {p : Run V} (hp : Passive p)
    (s : State) (z : V × State) (hz : z ∈ support (p.run s)) :
    z.2.focusCount = s.focusCount := by
  have he : Prod.fst <$> (p.run s).withQueryLog = p.run s :=
    loggingOracle.fst_map_run_simulateQ _
  rw [← he, support_map] at hz
  obtain ⟨w, hw, h⟩ := hz
  cases h
  exact (hp s w hw).1

theorem LocatedFocus.ordinal_lt {side : Survivor} {log : QueryLog FocusSpec} {input : Bytes}
    {answer : Challenge} {ordinal position : Nat} (h : LocatedFocus side log input answer ordinal position) :
    ordinal < countFocus log := by
  obtain ⟨before, after, rfl, hn, _⟩ := h
  have hc : countFocus [spyEntry (.combine input (some (.adversary ordinal position))),
      focusEntry answer] = 1 := by
    simp [countFocus, spyEntry, focusEntry, isFocus]
  rw [countFocus_append, countFocus_append, hc, hn]
  omega


theorem hash_focus_cost (side : Survivor) (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerHash side true b).run s)) : z.2.focusCount ≤ s.focusCount + 1 := by
  cases answerHash_step side true b s z hz <;> simp [recordInner, recordCombine, fresh64]

theorem base_verify_passive (side : Survivor) (q : Source.Base.Domain) : Passive (baseImpl side false q) := by
  rcases q with n | b
  · exact query_passive (.inl n) (by intro h; cases h)
  · exact answerHash_verify_passive side b

end DualCurveSecurity.Source.Reduction
