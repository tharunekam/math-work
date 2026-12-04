# The held-out degree-20 exponent, without a field survey

In the coordinate model `F₂[X]/(X²⁰+X³+1)`, encode a polynomial by its binary coefficient word. Addition is XOR and the class of `X` has word 2. Packet 115 already checked that this polynomial gives a bijective model of the canonical `GaloisField 2 20` and that the chosen generator is primitive. The tabulated degree-20 value `a(20)=3` is due to Sean A. Irvine in Sajid Khan Hussain's OEIS A401119 entry. This note explains how to certify one of the negative exponent classes in an independent Lean formalization.

Put `M=1048575`, `q=1024`, `d=25559`, and `d'=(64d) mod M=587201`. Because `d'+1=(q−1)574`, the mixed-circle construction of the w23 pair-counting team applies with `gcd(574,q+1)=41` and `gcd(575,q+1)=25`. Its specialization here only selects the inputs: the proof of the particular negative case is independent of the general criterion.

Write `v=X^(M/41)=655594` and `z=X^(M/25)=794739`. Define `r=v/(v+1)²=334430`. The second allowed selector `u=z²=857943` satisfies `Tr₁₀(r(u+u⁻¹))=1`, where `Tr₁₀` sums the first ten Frobenius conjugates of an element of the order-1024 subfield. Set `e=u²=557470` and `t=r+(e+e⁻¹)r²=311155`; then `Tr₁₀(t)=0`. The constructed outer-field input is `x=(ev+1)/(v+1)²=891803`, with `x^q=16286`. Solving the linear equation `Y²+Y=t` by row reduction on just the twenty coordinate basis vectors gives `y=841656` and `y^q=y`. There is no scan over derivative inputs.

The three pairs `(x,x+1)`, `(x^q,x^q+1)`, and `(y,y+1)` provide the following direct certificate, reordered by the smaller word in each pair:

| `s` | `s+1` | `s^25559` | `(s+1)^25559` | `s^587201` | `(s+1)^587201` |
|---:|---:|---:|---:|---:|---:|
| 16286 | 16287 | 766205 | 251958 | 234676 | 938811 |
| 841656 | 841657 | 342721 | 872970 | 84367 | 822784 |
| 891802 | 891803 | 400411 | 947408 | 731887 | 453984 |

XOR in each of the first three power pairs gives 551115; the last three give 903055. Interchanging the two members of a pair preserves its derivative. The six inputs are distinct, so the derivative sets have cardinality at least six for both exponents, excluding both from differential uniformity four. The outputs also satisfy `551115^64=903055` in this coordinate field, as predicted from the exponent rotation.

The numerical extraction independently recomputes each of the twelve derivatives by carryless polynomial multiplication and reduction. The Lean candidate instead uses the already checked logarithm window kernel: it binds both coordinate words of each pair to proposed generator powers, checks their powers and output, and injects the six words into the canonical field. Its finite verification uses `decide +kernel`. Packet 137 contains the complete census candidate; this note by itself is not a compiler receipt or a solution of the all-dimensions conjecture.
