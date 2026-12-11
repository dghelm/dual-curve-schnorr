module

public import DualCurveSecurity.Source.Reduction.Freshness

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp ENNReal

/-- The surviving inner answer is sampled after its old-target check and the
companion evaluation. The two addresses differ within this signing call.
Neither new inner cell has length 64, so only the pre-call table can conflict
with the programmed combiner. The pre-drawn challenge may be arbitrary. -/
theorem pair_program_fault (side : Survivor) (a b : Bytes)
    (mk : Challenge → Challenge → StoredReply)
    (ha : a.length ≠ 64) (hb : b.length ≠ 64) (hne : b ≠ a)
    (hi : ∀ u v, (mk u v).input = combineBySide side u v)
    (s : State) (hs : s.badSim = false) (hc : s.cache.lookup b = none) :
    Pr{let z ← (do
      let z₁ ← simulateQ primitiveImpl ((answerHash side true a).run s)
      let z₂ ← simulateQ primitiveImpl ((answerHash side true b).run z₁.2)
      simulateQ primitiveImpl ((program side (mk z₁.1 z₂.1)).run z₂.2))}[z.2.badSim] ≤
        (s.cache.keys.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  apply prEvent_bind_le_of_forall_le_of_support
  intro z₁ hz₁
  have hstep := answerHash_step side true a s z₁ (support_simulateQ_subset primitiveImpl _ hz₁)
  have hfresh : z₁.2.cache.lookup b = none := (hstep.other b hne).trans hc
  rw [answerHash_inner_miss side true b z₁.2 hb hfresh]
  simp only [simulateQ_bind, simulateQ_map, primitive_sample, primitive_spy, map_pure,
    bind_assoc, pure_bind]
  have he : Pr{let z ← (do
        let h ← $ᵗ Challenge
        simulateQ primitiveImpl ((program side (mk z₁.1 h)).run (recordInner z₁.2 b h true)))}[z.2.badSim] =
      Pr{let h ← $ᵗ Challenge}[(s.cache.lookup (combineBySide side z₁.1 h)).isSome] := by
    have hp := prEvent_bind_congr_of_forall ($ᵗ Challenge)
      (fun h => simulateQ primitiveImpl ((program side (mk z₁.1 h)).run (recordInner z₁.2 b h true)))
      (fun h => pure h : Challenge → ProbComp Challenge)
      (fun _ z => z.2.badSim = true)
      (fun _ h => (s.cache.lookup (combineBySide side z₁.1 h)).isSome = true) (by
        intro h
        rw [program_badSim side (mk z₁.1 h) (recordInner z₁.2 b h true)
          (show (recordInner z₁.2 b h true).badSim = false from hstep.badSim.trans hs)]
        have hlen : (mk z₁.1 h).input.length = 64 := by rw [hi]; cases side <;> simp [combineBySide]
        rw [recordInner_lookup64 _ b h true hb _ hlen, hstep.lookup64 ha _ hlen, hi]
        by_cases hit : (s.cache.lookup (combineBySide side z₁.1 h)).isSome
        · simp [hit]
        · simp [hit])
    simpa only [prEvent_norm, pure_bind] using hp
  rw [he]
  cases side
  · exact old_combine_input .first z₁.1 s.cache
  · exact old_combine_input .second z₁.1 s.cache

end DualCurveSecurity.Source.Reduction
