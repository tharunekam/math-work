# Relative norm multipliers in every extension degree

Let K=GF(Q) and L=GF(Q^l), Q a power of two, l≥2. Put e=(Q^l−1)/(Q−1) and let N(x)=x^e be the relative norm. Let s be a power of two and d≡s+h e modulo Q^l−1. Write F(x)=x^s N(x)^h on nonzero inputs and set F(0)=0. Define g=gcd(h,Q−1) and k=gcd(lh,Q−1), using nonnegative gcds even for signed h.

The number of original inputs x outside K for which F(x+1)+F(x) lies in K is **g e−k**, and the total number of inputs with ground output is **Q+g e−k**. This extends the quadratic identity in THEOREM.md. Moreover every relative extension degree l≥3 excludes every such exponent from differential uniformity four, for every ground field size. An arbitrary norm multiplier H and arbitrary additive numerator admit the stronger generality below.

For nonendpoint x, write n=N(x), n'=N(x+1). The derivative is x^s(n^h+n'^h)+n'^h. Outside K, x^s is outside K, so the output belongs to K exactly when n^h=n'^h. The transformation z=x/(x+1) is a bijection of nonendpoint inputs onto L minus {0,1}, preserves membership in K, and sends the condition to N(z)^h=1. The norm kernel has e elements, and there are g possible norms. Of these ge elements, exactly k lie in K*, where N(z)=z^l. This proves the exact count without choosing a quadratic coordinate or a basis.

Including all ground and nonground points satisfying the common multiplier condition gives ge−1 nonendpoint inputs. Each of these outputs is in (K*)^h, of size (Q−1)/g. The two endpoints also have value one. Thus
```
Δ(F) ≥ 2 ceil(g(ge+1)/(2(Q−1))).
```
In the quadratic case this can improve the rounded g²+1 lower bound for small parameters.

In fact let A:L→L be any additive map, H:K*→L any function, and F(x)=A(x)H(N(x)) off zero. For the e−1 nonendpoint inputs with N(x)=N(x+1), the derivative equals A(1)H(N(x)). Consequently the maximum is at least 2 ceil((e−1)/(2(Q−1))). For l≥3 and Q≥4 this is at least Q+4: (e−1)/(Q−1)≥(Q²+Q)/(Q−1)>Q+2. For Q=2 the same count is at least six when l≥3. These exclusions use only the single increment one.

Equivalently, a useful general counting inequality says that if a function on a binary field of size M+1 agrees with an additive map on B+1 points, then Δ M≥B(B+1). Count ordered pairs of distinct agreement points by their nonzero difference. For a monomial x^d, take the B=gcd(d−2^j,M) nonzero solutions of x^d=x^(2^j) and also zero. This yields the same bound as the multiplier argument when B=ge. The relative *exact* mass additionally identifies all inputs with ground output.

The multiplicative order of two modulo e is l log₂Q: it divides this integer and e>sqrt(Q^l), so it cannot divide a proper divisor of that integer. Therefore every Frobenius orbit of exponents restricting to a Frobenius on the norm kernel has a unique representative d≡1 modulo e. This gives exactly
```
(Q−1) ∏_{p | Q−1, p does not divide l} (1−1/p)
```
permutation orbits in the family. Indeed d=1+h e and e≡l modulo p, so for each p not dividing l precisely one h modulo p is forbidden. For l≥3 all these orbits are excluded; for l=2 the finer coprimality condition and orbit counts of THEOREM.md apply. Exclusions described with different subfields can overlap and are counted separately in this formula.
