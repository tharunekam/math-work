# Distinct bad outputs from the mixed signs

This is an ordinary quantitative corollary of the unconditional mixed-sign
argument (Git blob 8fc2eef75ad2d9e9691835ee8ded6e57e48f145b), not a
Lean receipt. Use the same q,K,L,s and coprime divisors A,B>1 of q+1.
Let B(a) denote the set of outputs b for which f(x+a)+f(x)=b has
at least six distinct inputs. Then every nonzero increment satisfies

    |B(a)| ≥ ceil(max(A−1,B−1)/min(A−1,B−1)).

If m is odd, choose the sign of s so 3|B. In this case the stronger bound is

    |B(a)| ≥ (A−1)/2,   A=gcd(s−1,q+1).

All the counted outputs at increment one lie in K. It is possible for
further outputs to be bad, in either K or its complement.

Indeed, for every v up to inversion in μ_A\{1} the mixed-sign proof
selects at least one inverse pair u in μ_B\{1}. Write
r=1/(v+v⁻¹), η=u², τ=η+η⁻¹ and t=r+τr². Every selected (v,u) gives
the six-point output b=1/t. For fixed u, the map r↦r+τr² is injective
on the trace-one set: equality at distinct r,r′ would force
r+r′=1/τ. But Tr(r+r′)=0 while Tr(1/τ)=1, since η is a nonidentity
norm-one element. The latter follows from the same telescoping
Artin–Schreier identity as Tr(r)=1. The map v↦r is injective modulo
inversion (v is a root of its binary quadratic X²+r⁻¹X+1).
Consequently each b occurs for at most (B−1)/2 of the selected pairs.
There are at least (A−1)/2 such pairs, giving the quotient bound.
Output Frobenius f↦f^q exchanges A,B and fixes every b∈K, proving
the symmetric assertion. Homogeneity identifies all other nonzero
increments by a bijective output scaling.

When 3|B, take u to be a primitive cube root for **every** v.
Then u+u⁻¹=1, so Tr((u+u⁻¹)r)=1 automatically. There is no division
by the number of possible u: the fixed-u injectivity gives (A−1)/2
distinct b directly. For odd m, 3|q+1 and exactly one of ±s is −1
modulo 3, so that orientation always has 3|B. This result is size-free,
even when the subgroup index is too large for a character-sum estimate.
