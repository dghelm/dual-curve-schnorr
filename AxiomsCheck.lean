module

import DualCurveSchnorr
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Every declaration exported by this library's DCS namespace is checked, including
executable definitions and their transitive dependencies. Only Lean's standard
logical axioms are permitted. This command fails rather than merely printing. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if (`DCS).isPrefixOf name then
      let axioms ← Lean.collectAxioms name
      for ax in axioms do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Disallowed axiom {ax} in {name}"
      count := count + 1
  logInfo m!"Axiom whitelist passed for {count} DCS declarations."

#print axioms DCS.honest_correctness
#print axioms DCS.honest_byte_correctness
#print axioms DCS.signature_roundtrip
#print axioms DCS.accepted_encoding_canonical
#print axioms DCS.byte_algebraic_correspondence
#print axioms DCS.extract_response
#print axioms DCS.extract_secret
#print axioms DCS.fixed_hash_challenge_unique
#print axioms DCS.toy_extraction_witness
#print axioms DCS.real_challenge_residue_collision

#print axioms DCS.real_second_reduction_identity
#print axioms DCS.toy_prime_orders
