"""Finite countermodels, not security tests for a real signature scheme.

Additive Z/101Z, generator 1, and four-bit challenges have no security.
All keys/nonces are fixed public fixtures. The binding predicate is already
universally forgeable: it only checks a message prefix. Wildcard acceptance
models a different corruption of the PQ verification relation.
"""

import hashlib
import unittest


ORDER = 101
DOMAIN = range(16)
PQ_PUBLIC = b"abstract-PQ-key"
SECRET = 37
PUBLIC = SECRET  # G = 1; never used as a secret by forge_fixed_signature.


def encode(*fields):
    """Unambiguous tuple encoding; fixtures only."""
    return b"".join(len(field).to_bytes(2, "big") + field for field in fields)


def transcript_digest(public, message, commitment):
    transcript = encode(
        b"PQ-study/toy101",
        b"fixed-context",
        public.to_bytes(2, "big"),
        PQ_PUBLIC,
        message,
        commitment.to_bytes(2, "big"),
    )
    return hashlib.sha256(b"transcript" + transcript).digest()[0] & 15


def challenge(signature):
    return hashlib.sha256(b"signature" + encode(signature)).digest()[0] & 15


def forward_forge(digest, salt=0):
    """No secret needed; cannot prescribe challenge(output)."""
    if digest not in DOMAIN or not 0 <= salt <= 255:
        raise ValueError("fixture outside finite domain")
    return bytes((digest, salt))


def binding_verify(digest, signature):
    return len(signature) == 2 and signature[0] == digest and digest in DOMAIN


def wildcard_verify(digest, signature):
    return digest in DOMAIN and signature == b"\x00\x00"


def recover(public, response, signature):
    return (response - challenge(signature) * public) % ORDER


def verify(public, message, hybrid_signature, pq_verify=binding_verify):
    response, signature = hybrid_signature
    if not 0 < public < ORDER or not 0 <= response < ORDER:
        return False
    commitment = recover(public, response, signature)
    if commitment == 0:
        return False
    digest = transcript_digest(public, message, commitment)
    return pq_verify(digest, signature)


def sign(secret, message, nonce, salt=0):
    """Honest B algebra with an explicitly insecure abstract PQ signer."""
    if not 0 < secret < ORDER or not 0 < nonce < ORDER:
        raise ValueError("invalid fixture scalar")
    digest = transcript_digest(secret, message, nonce)
    signature = forward_forge(digest, salt)
    return ((nonce + challenge(signature) * secret) % ORDER, signature)


def literal_hash(value):
    """One shared, untagged toy hash, following L's source syntax."""
    return hashlib.sha256(value).digest()[0] & 15


def literal_transcript(public, message, commitment):
    return encode(commitment.to_bytes(2, "big"), public.to_bytes(2, "big"), message)


def literal_sign(secret, message, nonce):
    # A mock universally forgeable direct-transcript PQ signer. Its signatures
    # would verify by checking the prefix and transcript; L never calls that.
    signature = b"mock-PQ-proof" + literal_transcript(secret, message, nonce)
    return (nonce + literal_hash(signature) * secret) % ORDER, signature


def literal_verify(public, message, hybrid_signature):
    response, signature = hybrid_signature
    commitment = (response - literal_hash(signature) * public) % ORDER
    return commitment != 0 and literal_hash(signature) == literal_hash(
        literal_transcript(public, message, commitment)
    )


def forge_fixed_signature(public, signature, response=9):
    """Uses public inputs only; no signing query or discrete-log operation."""
    if recover(public, response, signature) == 0:
        response = (response + 1) % ORDER
    return response, signature


class TestAbstractPQChallenge(unittest.TestCase):
    def test_honest_b_and_literal_mismatch(self):
        message = b"honest"
        hybrid = sign(SECRET, message, nonce=11, salt=2)
        self.assertEqual(hybrid, (78, b"\x01\x02"))
        self.assertTrue(verify(PUBLIC, message, hybrid))
        self.assertEqual(recover(PUBLIC, *hybrid), 11)
        literal = literal_sign(SECRET, message, nonce=11)
        self.assertNotEqual(
            literal_hash(literal[1]), literal_hash(literal_transcript(PUBLIC, message, 11))
        )
        self.assertFalse(literal_verify(PUBLIC, message, literal))

    def test_wildcard_forgery_and_binding_rejection(self):
        # Every scalar key is covered. Neither loop body knows or uses its log.
        for public in range(1, ORDER):
            hybrid = forge_fixed_signature(public, b"\x00\x00")
            self.assertTrue(verify(public, b"fresh", hybrid, wildcard_verify))
        hybrid = forge_fixed_signature(PUBLIC, b"\x00\x00")
        self.assertFalse(verify(PUBLIC, b"fresh", hybrid, binding_verify))

    def test_universal_forgery_does_not_preserve_challenge(self):
        response, chosen_challenge = 9, 7
        commitment = (response - chosen_challenge * PUBLIC) % ORDER
        self.assertNotEqual(commitment, 0)
        digest = transcript_digest(PUBLIC, b"fresh", commitment)
        signature = forward_forge(digest)
        self.assertTrue(binding_verify(digest, signature))
        self.assertNotEqual(challenge(signature), chosen_challenge)
        # This known fixture also rejects under the actual reconstructed R.
        self.assertFalse(verify(PUBLIC, b"fresh", (response, signature)))

    def test_targeted_hash_inversion_completes_forgery(self):
        response, chosen_challenge = 9, 7
        commitment = (response - chosen_challenge * PUBLIC) % ORDER
        digest = transcript_digest(PUBLIC, b"fresh", commitment)
        # Exhaustion is feasible only because this model has four-bit hashes.
        signatures = [forward_forge(digest, salt) for salt in range(256)]
        signature = next(s for s in signatures if challenge(s) == chosen_challenge)
        self.assertTrue(binding_verify(digest, signature))
        self.assertTrue(verify(PUBLIC, b"fresh", (response, signature)))
        self.assertEqual(recover(PUBLIC, response, signature), commitment)

    def test_exact_acceptance_sets(self):
        for digest in DOMAIN:
            signature = forward_forge(digest)
            self.assertEqual(
                {e for e in DOMAIN if binding_verify(e, signature)}, {digest}
            )
        self.assertEqual(
            {e for e in DOMAIN if wildcard_verify(e, b"\x00\x00")}, set(DOMAIN)
        )

    def test_changing_pq_signature_with_reused_ec_nonce_leaks_key(self):
        message, nonce = b"same message", 11
        first = sign(SECRET, message, nonce, salt=0)
        candidates = (sign(SECRET, message, nonce, salt) for salt in range(1, 256))
        second = next(c for c in candidates if challenge(c[1]) != challenge(first[1]))
        self.assertTrue(verify(PUBLIC, message, first))
        self.assertTrue(verify(PUBLIC, message, second))
        self.assertEqual(recover(PUBLIC, *first), recover(PUBLIC, *second))
        c1, c2 = challenge(first[1]), challenge(second[1])
        extracted = (first[0] - second[0]) * pow(c1 - c2, -1, ORDER) % ORDER
        self.assertEqual(extracted, SECRET)


if __name__ == "__main__":
    unittest.main()
