module

public import Model.Group
public import Model.Hash
public import Model.Signature
public import Scheme.Spec
public import Scheme.Codec
public import Scheme.Toy
public import Statements.Correctness
public import Statements.Codec
public import Statements.Extraction
public import Statements.Witnesses

@[expose] public section

/-!
# DualCurveSchnorr

Imports every library module. Experimental formalization of the shared-challenge
secp256k1/P-521 Schnorr construction from Delving Bitcoin #3493. Not a production
signature library; see README.md and SPEC.md.
-/
