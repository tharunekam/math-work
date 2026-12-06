# Cubic trace-plus-one obstruction (W104/W23)

Continuation of the earlier diagonal census and quadratic trace-collision work. This is an exact ordinary theorem for arbitrary unit powers, not a claim of priority over existing literature or a registered submission.

Let F=GF(2^n), M=2^n-1, and let d be a positive unit residue modulo M. Put A=gcd(d-1,M), B=gcd(d+1,M), G=the subgroup of order A, H=the subgroup of order B. Write f(x)=x^d. **If there is t in H other than 1 with a=1+t+t^{-1} in G, then differential uniformity of f is at least six.** In particular, a necessary polynomial condition for differential uniformity <=4 is

    gcd_F2[X](X^B+1, (X^2+X+1)^A+X^A) = X+1

with the gcd chosen monic. This applies even when d^2 is not 1 modulo M.

Proof: put u=t^{-1}, r=t+u, k=a^{-2}. Since t is nonidentity and M is odd, t and u are distinct and r!=0. Since a belongs to G, it is nonzero; since r!=0, a!=1. The map fixes 1,a,k and swaps t,u. In characteristic two,

    t^3+u^3 = (t+u)^3+tu(t+u) = r(r+1)^2 = r*a^2.

Thus the three unordered pairs {1,a}, {t,u}, {k*t^3,k*u^3} all have sum r and all have f-image sum r. The last pair is swapped by f (multiplicativity), and has two distinct points because its sum r is nonzero. Neither swapped pair can intersect the fixed pair: a shared point would be simultaneously fixed and swapped with a distinct point. The products of the two swapped pairs are 1 and k^2, which differ because k^2=1 would imply k=1, then a^2=1, then a=1 in characteristic two. Two unordered pairs of a common sum that share an endpoint coincide, and then have the same product. Hence these three pairs contain six different points. Divide every point by r; each pair becomes {x,x+1}, and the six derivative values are all r^(1-d).

For the polynomial statement, X^B+1 is squarefree (B odd), splits over F, and has precisely H as its roots. A nonidentity common root would give a=(t^2+t+1)/t, with a^A=1, exactly the forbidden condition. The root 1 is always common. This proves the monic gcd criterion. No involution hypothesis was used.

The test is a direct constructive filter rather than a converse. It also gives a ground/torus filter in even degree: choose t in the reciprocal torus subgroup H intersect the norm-one torus; then t+t^{-1} lies in the ground field. Membership of its translate by 1 in the ground fixed subgroup suffices for six original inputs. The criterion is invariant under field isomorphism; rotation of the exponent is allowed only by the earlier proved Frobenius equivalence, and must recompute its two sign subgroups.

Small-field independent replay: all 5,032 unit exponents for n=2..12, including 56 literal involutions, and each reciprocal subgroup inversion class. The test found 779 qualifying t inversion classes counted with their exponent, over 294 distinct exponents (counted with degree); every case produced six distinct normalized points and six exact original-field derivative evaluations (4,674 total). Among these, 99 certificates concern involutions and 755 certificates pass the elementary aggregate A+B <= 4M/A test, showing the pointwise obstruction is not subsumed by that aggregate test alone. This does not establish novelty over stronger existing filters, or exclude a previously unresolved large-degree orbit. The field generator's full period verifies the field model independently, and the witness replay uses exact polynomial multiplication. See audit.py.

CubicCore.lean is a candidate abstract algebra formalization with a separate six-point distinctness argument. It is not a canonical kernel acceptance; the original field and registered differential-uniformity transfer remain to be checked. No new upstream filing; all W95 and W104 ancestor gates and earlier credits are preserved.
