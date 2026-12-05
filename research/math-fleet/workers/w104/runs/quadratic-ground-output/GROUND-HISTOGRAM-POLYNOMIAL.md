# A binary polynomial encoding every ground-output multiplicity

Use the notation of `GROUND-FIBRES.md`. Fix a finite field K of order q in characteristic two, its quadratic extension F, and d>0. Write P_d(z²+z)=z^d+(z+1)^d, and S={t∈K: absolute trace(t)=1}. No permutation assumption is needed.

For each unordered edge {t,s}⊂S with t≠s and shared value w=P_d(t)=P_d(s), let
$
r=t+s,\qquad B=tP_{d-1}(t)+sP_{d-1}(s).
$
Define the monic quadratic over K
$
E_{t,s}(Y)=Y^2+
\frac{B P_d(r)+wrP_{d-1}(r)}{r^d}Y+
\frac{B^2+Bw+w^2r}{r^d}.
$
Then the polynomial
$
G_d(Y)=\prod_{u\in K}(Y+P_d(u))\prod_{\{t,s\}} E_{t,s}(Y)^2
$
has multiplicity at y∈K **exactly one half the number of physical inputs** in F with (x+1)^d+x^d=y. Every root is in K. In particular,
$
\max_{y\in K}\#D_d^{-1}(y)\le4
\iff G_d(Y)\mid (Y^q-Y)^2 .
$

To prove the identity, the pairs of ground inputs correspond to all trace-zero u=x²+x in K. The pairs with x+x^q=1 correspond to all trace-one u=x²+x. Together they give the first product, one factor per u. For an edge put v²+v=r. Its two ground outputs are (wv+B)/v^d and (w(v+1)+B)/(v+1)^d. Their product times r^d equals B²+Bw+w²r. Their sum times r^d equals
$
B((v+1)^d+v^d)+w(v(v+1)^d+(v+1)v^d)
=B P_d(r)+wrP_{d-1}(r).
$
Thus their monic quadratic is exactly E_{t,s}. Each output contributes four physical inputs per occurrence, giving its square. The complete disjoint enumeration in the earlier theorem proves the multiplicity formula. Since Y^q−Y contains each element of K exactly once, the divisibility criterion follows.

Three immediate tests follow. The map P_d on all of K must be at most two-to-one. There can be at most q/4 unordered equal-value edges among the trace-one tags, since deg G_d=q+4·(number of edges). Finally, any one edge with B P_d(r)+wrP_{d-1}(r)=0 gives eight distinct physical inputs at one ground output, even if all other edges and the entire first product are discarded. All three tests use only half-field arithmetic. The complete divisibility criterion also detects collisions between different edges and collisions of an edge with an ordinary P_d value.

The independent executable test covers every positive exponent through q²−1 for q=4,8,16,32, including all nonpermutations. It compares each predicted multiplicity against the full input enumeration in an independently represented original field.

For a power permutation, P_d(u) is nonzero for every u∈K, because all representatives are derivatives of distinct inputs. The same holds for every root of E. Consequently the degree bound improves to q+4e≤2(q−1), or e≤q/4−1 for q≥4. Write H(Y)=∏_{u∈K}(Y+P_d(u)) and J(Y)=∏E_{t,s}(Y). The complete ground bound holds precisely when H divides (Y^q−Y)^2, J is squarefree, and gcd(H,J)=1. Indeed G=HJ² and all roots split over K. If P_d is at most two-to-one and it has k double values, K has exactly k missing values and at most k−1 missing nonzero values. Thus 2e≤k−1 is necessary for a permutation. This sharper count uses the actual image size of the folded polynomial.
