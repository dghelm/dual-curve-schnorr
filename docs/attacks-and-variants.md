# Attacks and the source-faithful variant (Stage 7.6)

## 2. Frozen variants

The first six were frozen on 2026-12-10 and the last three on 2026-12-11, each before any experiment that uses it. Each variant differs from SPEC v0.1 in exactly the listed points. Everything else stays as in v0.1: groups, `ser_i` and key decoding, scalar widths and canonical ranges, the domain `𝒟`, signing, and Verify steps 1–6. A variant may add a `ChallengeInvalid` check after step 2. The executable definitions are in [`reference/variants.py`](../reference/variants.py).

| Id | Frozen | Changes from SPEC v0.1 |
|---|---|---|
| **V0** | 2026-12-10 | None |
| **VSRC** (source-derived) | 2026-12-10 | One untagged hash `h = SHA-256` for all three roles: `e_1 = h(ser_1 R_1 ‖ ser_1 P_1 ‖ m)`, `e_2 = h(ser_2 R_2 ‖ ser_2 P_2 ‖ m)`, `e = h(e_1 ‖ e_2)`. There is no tag, suite ID, context or length prefix, and no key in the combiner. `ctx` must be empty, otherwise `ContextUnsupported` |
| **VNOKEY** | 2026-12-10 | The combiner is `H_c(h_1 ‖ h_2)`, so the keys appear only in the inner hashes |
| **VRED** | 2026-12-10 | The transmitted challenge is `e := int(H_c(X)) mod n_1`, as 32 bytes, with `c_1 = c_2 = int(e)`: one common challenge domain `[0, n_1)`. Verify adds `ChallengeInvalid` if `int(e) ≥ n_1` |
| **VTRUNC(b)** | 2026-12-10 | The challenge is `c = ⌊int(H_c(X)) / 2^{256−b}⌋`, sent as a 32-byte integer, with `c_i = c mod n_i`. Verify adds `ChallengeInvalid` if `c ≥ 2^b` |
| **VZREJ** | 2026-12-10 | Sign refuses, and Verify returns `ChallengeInvalid`, when `c_1 = 0` or `c_2 = 0` |
| **VSHARED** | 2026-12-11 | SPEC v0.1's three hash inputs, byte for byte, but all three roles use one untagged `h = SHA-256`: `H_1 = H_2 = H_c = h` |
| **VNORANGE** | 2026-12-11 | Verify step 2 has no canonical range check. `s_i` is any integer of its fixed width, and reconstruction uses `s_i mod n_i` |
| **VRESCMP** | 2026-12-11 | Verify step 6 compares the residues `(c_1, c_2)` of the recomputed challenge with those of the transmitted `e`, instead of the bytes |
