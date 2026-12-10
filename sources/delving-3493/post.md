(Disclaimer: This is not a proposal for a soft fork or anything like that, just an observation / optimization I thought was interesting)

In the last few days people have suggested using P-521 as a replacement for or in addition to secp256k1 for signatures in Bitcoin.  The goal is that if one curve is broken, as long as the other still works the hybridized signature is secure.  I don't think anyone's gotten to the bits & bytes specifics yet, but there are some obvious ways to do this, as well as some more fun ways.

The straightforward way to combine the signatures is just to concatenate them and verify them sequentially.  For Schnorr signatures using the same encoding as taproot, this would be 64B for the secp256k1 signature, and 132B for P-521, thus 186B total.

To write out how this would work:

## Concatenated
$$
P_2 = x_2G_2; R_2 = k_2G_2; P_5 = x_5G_5; R_5 = x_5G_5
\\
s_2 = k_2 + h(P_2, R_2, m)x_2
\\
s_5 = k_5 + h(P_5, R_5, m)x_5
$$

Here $G_2$ is the generator point of secp256k1, $G_5$ is the generator point of P-521, and all the other terms have subscripts 2 and 5 to distinguish which curve they belong to.  Concatenation is written as comma separated lists. 

The combined signature would be $(s_2, R_2, s_5, R_5)$, which can be verified the normal way in 2 separate parts, by reconstructing the signing equation and multiplying both sides by the different Gs:

$$
s_2G_2 \stackrel{?}{=} R_2 + h(P_2, R_2, m)P_2
\\
s_5G_5 \stackrel{?}{=} R_5 + h(P_5, R_5, m)P_5
$$

If we look at these 2 equations, they're mostly separate, with only $m$ shared between them since they're signing the same message.  $h()$ also looks the same, as we can use the same hash function.  I'm actually not sure if you need to use a 521-bit hash output for the P-521 side, but if you do, you can either truncate that for the secp256k1 side, or use the over-sized coefficient on the secp256k1 side at some loss of speed (since you're ~twice as many point additions)

## Send (s, e) instead of (s, R)

The $h(P_5, R_5, m)$ term is sometimes called $e$.  We can save some bytes on the P-521 side by sending $e$ instead of $R$ in the signature.  Verification changes a bit:

Knowing $(P, m)$ and receiving signature $(s, e)$, compute the potential R from e, then check if it fits into e properly.
$$
R_{maybe} =  sG - eP
\\
e\stackrel{?}{=} h(R_{maybe}, P, m)
$$

If it's safe for e to be 32 bytes instead of 66 bytes in the P-521 case, this would cut signature sizes down from 132B to 98B, and a combined signature from 186B to 162B.  This is not a new idea and I think some Schnorr signature implementations do this, but we'd have to check if it works out here.

## Shared e hybrid signatures

I'm pretty sure you can add random stuff into $e$ and it's fine, because it's a hash function.  If you squint, this is already happening in BIP340, which uses a tagged hash function, which turns $e$ from
$$
e = h(R, P, m)
$$
into
$$
e = h(tag, tag, R, P, m)
$$

The tags are fine, because it's a hash function so you could put whatever you want in there.  We don't even think of the tags as "in" the input, we think of it as a different hash function, so we'd usually write it as $h_{tag}(R, P, m)$.

What if we were sending $(s, e)$ signatures, and the signatures from the 2 different curves shared the same $e$?

Define 
$$ 
e_2 = h(R_2, P_2, m)
\\
e_5 = h(R_5, P_5, m)
\\
e_{combo} = h(e_2, e_5)
$$

Now when we sign, written out explicitly it would be:
$$
s_2 = k_2 + h(h(P_2, R_2, m), e_5)x_2
\\
s_5 = k_5 + h(e_2, h(P_5, R_5, m))x_5
$$
those hash output coefficients are the same, so another way to write it is
$$
s_2 = k_2 + e_{combo}x_2
\\
s_5 = k_5 + e_{combo}x_5
$$
The hybrid signature is then $(s_2, s_5, e_{combo})$.
Verification would be:
$$
R_{2maybe} =  s_2G_2 - e_{combo}P_2
\\
R_{5maybe} =  s_5G_5 - e_{combo}P_5
\\
e_{2maybe} = h(R_{2maybe}, P_2, m)
\\
e_{5maybe} = h(R_{5maybe}, P_5, m)
\\
e_{combo} \stackrel{?}{=} h(e_{2maybe}, e_{5maybe})
$$

If 32B hashes are OK, this would take the hybrid signature down to 130B. (32B $e_{combo}$ + 32B $s_2$ +  66B $s_5$)

I don't have a proof that this is safe, but it sure *looks* safe to me, because for the purposes of verifying a single signature, you can just think of that extra hash in $e$ as an opaque tag.  In one case the tag is a postfix instead of a prefix, but it shouldn't matter where you put the tag.

If anyone has one of those newfangled "LLMs" I keep reading about in the newspaper, maybe they can use that to make some kind of "lean" proof that this construction is just as safe.  Or maybe I should get with the times and try to figure out how to set up my own lean machine :) 

## Downsides:

Sending (s, e) instead of (s, R) means some batch verification techniques no longer work.

This is kind of novel so people might want to stay away.  (But then, we're in pretty novel territory anyway, defining BIP340.521 Schnorr signatures.)

The space savings aren't really that impressive, shaving off a few dozen bytes, especially since we're also talking about ~5KB SHRINCS signatures.

Maybe some other things, feel free to add some!

## TLDR: 

You can probably get P-521 & secp256k1 combined signature sizes down to around the same size as 2 secp256k1 signatures.

| Signature type   | Total Size |
|------------------|------------|
| (s2, R2, s5, R5) | 186B       |
| (s2, e2, s5, e5) | 162B       |
| (s2, s5, e)      | 130B       |

Anyway I thought this was interesting!  I doubt this will be part of a future signature scheme in Bitcoin, but who knows, it's good to get ideas out there.  Also if you see any problems with it please post them here.

Oh, also -- to the extent that this is a novel technique (maybe someone else already thought of this?  I didn't look too hard), I renounce any claims to patent it - have fun & use it for whatever.  This is just something I thought up and decided to write down.