# An expanding window of excluded offsets and the complete six-bit classification

Write q=2^m and use the derivative of x↦x^(q+h) over GF(q²) at difference one. For every m≥3 and every **positive odd h≤q^(1/8)** this derivative has a fibre of size at least six. The offset can grow with the dimension. No coprimality hypothesis is needed for this lower bound.

For every m≥6 and every odd 1≤h≤63, the only **four-uniform permutations** in this family are the following Bracken–Leander powers.

| m | Ambient degree | h | q+h |
| ---: | ---: | ---: | ---: |
| 6 | 12 | 9 | 73 |
| 10 | 20 | 33 | 1057 |

The same classification transfers to the Frobenius orbits of these exponents and to their permutation inverses by the usual invariance of differential uniformity.

## Uniform estimate

In [the all-odd-offset proof](../variable-positive/ALL-ODD-OFFSETS.md), write h−1=2^(e+1)r with r odd and h+1=2^j b with b odd. In its generic case the model degree is bounded by δ=4(D−1)max(D,b−1), where D=1+2^e(r−1). Here D≤(h−1)/2 and b−1≤(h−1)/2. Consequently δ≤(h−3)(h−1)<h². The sufficient bound q≥δ⁴ therefore follows whenever q≥h⁸.

If h+1 is a power of two, the base-field derivative is constant on q inputs. The norm case h=1 has q inputs per occupied fibre. For h=11 the separate odd-m classification gives six inputs for m≥5 and the even-m conic needs only q≥40⁴; the bound 11⁸ exceeds 40⁴. For h=1+2^j the inequality q≥h⁸ implies m>2j and m≥4, which puts the rotated exponent in the previously proved antipodal-cubic exclusion. These cover all exceptional branches of the asymptotic proof.

## The finite window

The verifier enumerates every pair with m≥6, h≤63 odd and 2^m<h⁸. It checks the exponent q+h for invertibility and compares it to the full named Frobenius and inverse orbit list. For the cubic branch it requires 0<j<m and 2j≠m before applying the general exclusion. The only midpoint permutations are precisely the two powers in the table. For the q+11 branch it checks the half-degree parity and the applicable lower endpoint.

There are exactly 1,000 pairs below the moving cutoff. Of these, 456 are nonunits, 92 have a constant base derivative, 62 use the antipodal-cubic obstruction, 11 use the q+11 theorem, and two are the named positive cases. For the remaining 377 the enclosed table gives three disjoint original pairs. The verifier evaluates all 2,262 inputs directly over the stated binary field. The finite positive identifications use the standard Bracken–Leander theorem.

For the search, a trace-one input x has x^q=x+1. Its folded tag T=x²+x lies in the base field and the derivative is T·P_(h−1)(T), where P_j(X²+X)=X^j+(X+1)^j. Starting from a base-field derivative value, polynomial factorization produced two trace-one tags for 371 of the 377 pairs. For six small exceptions the program directly enumerated full-field inputs. The independent verifier uses neither the factorization nor any generic irreducibility assumption when it replays a recorded fibre.

The certificate rows are m, h, low binary modulus, η, output, and three packed input representatives. In the relative tower ω²+ω=η an integer A+2^m B encodes A+Bω. The second point in each pair differs by one. Irreducibility of every base modulus and absolute trace one of η are checked independently.

    python3 verify.py 63
    python3 verify.py 63 --build

The first command only needs the final witness table. The second reconstructs it from the trace tags and the small-exception list, then repeats the full verification. The search source and seed are included for reproduction.
