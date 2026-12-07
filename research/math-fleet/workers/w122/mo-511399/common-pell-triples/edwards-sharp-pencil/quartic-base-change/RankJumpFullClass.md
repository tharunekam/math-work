# Rank jump at w=13 and the complete positive split class

The third positive input 702 at w=13 supplies a third independent rational elliptic point. There are exactly two primitive positive integral models with a positive input on the entire split isogeny class. All rational origins and unbounded positive inputs are included.

| Coefficients | Inputs and square roots |
|---|---|
| (3,4,29587) | 14 → 31863, 702 → 11087335, 2465 → 72931956 |
| (519,688,29587) | 14 → 5384847 |

## The full group

On Y²=X(X−p)(X−q), p=29587 and q=118336, take (118348,355044), (5088964,11312766972), (249359236,3936491767740). They arise from target inputs 0,14,702. The 2465 point is, up to sign, the first basis point translated by the right branch. Two-descent at infinity and 2,3,19,43,173,29587 gives rank at most three. The three points and two rational branch generators have five independent Kummer classes, proving rank three and two-saturation. Good point counts at 5 and 7 are 8 and 12, bounding torsion by four.

For nontorsion R we have ĥ(R)>1/5. The homogeneous abscissa duplication forms are (n²−pq d²)² and 4nd(n−pd)(n−qd). At an odd bad prime two roots collide to depth s while the third stays distinct. Translate a colliding root to zero and truncate the abscissa valuation to t in [0,s]. The common valuation is 2t and the next t is min(2t,2s−2t), by comparing the two terms in the numerator for 2t<s, 2t=s and 2t>s. At t=s the numerator valuation is 2s and the denominator valuation is at least 2s. Substituting in the recurrence shows that the discounted sum is t(2s−t)/(2s). For 4R it vanishes at depths one (19,173,29587) and two (43). At 3 the depth is three and the correction to canonical height is at most (2/3)log 3.

At 2 the valuations of p and q are 0 and 6. For odd n the numerator is odd. At v₂(n)=1,2 its valuation is 4v₂(n); at v₂(n)=3 the denominator valuation is eight; and at v₂(n)≥4 the numerator valuation is twelve. Thus the common valuation is at most twelve and the canonical-height cost at most 2log 2. On 4R and its doubles the real abscissa is at least q, giving archimedean cost at most (1/3)log(q/(q−p)). It follows that

    16 ĥ(R) ≥ log 344 − 2log 2 − (2/3)log 3 − (1/3)log(118336/88749) > 16/5.

The final inequality uses 344>256, 118336/88749<3/2, log 2>0.69 and log 3<1.1. Four exact doublings of the three listed points give reduced numerator lengths 1515,1167,3352 bits. Each subsequent numerator is at most the fourth power of its predecessor. Their canonical heights are bounded above by 2.054,1.582,4.544. Three-dimensional sphere packing and Hadamard’s determinant inequality bound the square of the index by 4·2.054·1.582·4.544·5³<86². Every odd prime through 83 is saturated by 66 good-prime reduction witnesses, largest prime 6569. The verifier independently counts every finite curve, reduces the basis and reconstructs the finite coefficient rows. The rational group is the stated free basis plus E[2].

## Every origin on the split class

The interval height and lattice enumeration gives a Gram eigenvalue lower bound 0.880, reduces the coefficient bound from 45 to 12, visits 7,813 oriented words and prunes 7,729. Among 335 finite translates nine destinations remain. Testing 484,767 origin candidates leaves the two primitive models in the table. Their origins are 118348 and 20355856/169. The marks for the latter use the first generator translated by the right branch.

The endpoint products pq and q(q−p) are nonsquares because q=344², p is prime, and q−p=3³·19·173. The middle product is negative. Every rational two-neighbor is nonsplit and has only its dual rational two-edge. An odd-prime isogeny ℓ would yield a rational cyclic degree 4ℓ isogeny at a two-neighbor by composing across two distinct two-torsion directions. The rational cyclic-isogeny classification leaves only ℓ=3. At 5 the trace is −2, whose characteristic discriminant −16 is nonsquare modulo 3. This excludes 3 and all odd primes. Existence of an odd isogeny is invariant under a two-isogeny. Thus the class has only one full-split vertex. [Rational cyclic isogenies, Theorem 1.1](https://par.nsf.gov/servlets/purl/10563321)

Run `node verify.mjs` from this directory. The JSON certificate records the finite witnesses and every accepted coefficient word and origin.

An independent final sieve runs in `verify-sections.py`. For Z=n/d let j=Z/H=1+ax≥2. Then D=n−pdj divides j(n−pd), hence divides n(n−pd). Enumerating these divisors recovers j, the integer second ratio j(n−pd)/D and third ratio j(n−qd)/(n−qdj). The primitive input is the gcd of the three ratios minus one, taken componentwise. Testing their product recovers precisely the four marks in the table. This replay considers 324,108,972,1404,540,2160,1620,243,324 divisors at the nine destinations respectively.
