# Extending the reciprocal gap to bands seven and eight

This is a follow-up to PROOF.md in this directory. All statements are for the same normalized quadratic/cubic inverse-subfield chart; no unrestricted differential-uniformity upper bound is claimed.

The small-minimum quadratic norm argument in PROOF.md actually applies to any c>=2 with h>=3c+8. If k,l>=2, k<=l and k<=c+2, there is no pair. If k>c+2, the other argument forces A=B, h+c even, m=-u, and

    V=2^((h-c)/2), x=(a-b)/2,
    x^2=V^2*u*(9u-2^(c+1))+u,
    2^(c+1)/9 < u < 2^c/3, u=1 mod 8.

These statements do not depend on the earlier restriction c<=6; that restriction was only used in the final evaluation of the small list of u.

For c=8 and h>=32, the list is u=57,65,73,81. All four possibilities are impossible:
* u=57: x^2=57(V^2+1). Since 3 divides x, 3 must divide V^2+1, contradicting V^2=1 mod 3.
* u=65: x^2=65(73V^2+1). Since 5 divides x, 5 must divide 73V^2+1. But V^2 mod 5 is 1 or 4, neither of which works.
* u=73: x^2=73(145V^2+1), which is 2 mod 3.
* u=81: x^2=17577 V^2+81. Taking |x|>9, the product (|x|-9)(|x|+9)=17577 V^2 has one factor of 2-adic valuation exactly 1. The other must be at least V^2/2, whereas both are <133V+9<V^2/2 for V>=4096, as holds here.

For c=7 and h>=29, only u=33 or 41 remains. Write j=(h-7)/2; h must be odd. The two equations are

    x^2=1353*4^j+33, or x^2=4633*4^j+41.

The explicit modular certificate in modular_sieve.py gives the necessary condition j=-4 mod M, M=443520, for BOTH equations. For each listed pair (p,o), 4^o=1 mod p and o divides M. A square must belong to the finite set {r^2 mod p: 0<=r<p}. Thus the admissible j modulo M can be found by exact intersection of the finite sets of allowed j modulo o, with no assumption about primality or minimality of o. For each equation the intersection is exactly {443516}. This implies h=-1 mod 887040; it does not rule out the infinite residual congruence class or claim a complete solution of the two Pell-type equations.

For h=6,...,31, both c=7,8 were independently checked by bounded discriminant reconstruction and direct inverse enumeration of the smaller odd numerator. The latter enumerated 2,096,870 raw numerators. The only nonempty bands occur at h=6 (one c=7 pair and seven c=8 pairs), h=7 (two and six), h=8 (one c=8), h=9 (two c=8), and h=10 (one c=8). All h=11,...,31 have no such pairs. Exact coordinates are retained in the audit.

Therefore for h>=11 there is no nonsharp reciprocal pair in bands c=2,...,8 unless h=-1 mod 887040, in which case only band c=7 is still possible. The exceptional sharp pair is excluded from four-uniformity by the earlier all-h>=2 sextic theorem, as explained in PROOF.md. Consequently under the same two inverse-subfield assumptions:
* every noninverse four-uniform reciprocal pair for h>=11, h not congruent to -1 mod 887040, has k+l>=h+9 and combined complementary binary weight >=3h+11;
* in particular this holds for every even h>=12 and every h in 11,...,887038;
* for the unresolved odd congruence class, the previously proved >=3h+9 bound still holds.

This is an ordinary arithmetic theorem with small finite exact certificates, not a complete Lean proof. The c=7 Pell equations and the large remaining high-complement-weight chart constitute real residual work. Earlier finite census and sextic credits are preserved.
