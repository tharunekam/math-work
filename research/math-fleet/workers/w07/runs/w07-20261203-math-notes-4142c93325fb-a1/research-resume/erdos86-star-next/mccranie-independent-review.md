# Independent private review of the three-prime manuscript

I checked the stated three-prime bounds for all positive even ordinary exponents a,b and Euler exponent e≡1 mod 4. The derivation is valid under its stated assumptions. I did not identify a missing exponent case or a division by a potentially noninvertible residue. The following are the algebraic and inequality checks I used.

* With N=k+1 and F=(p−1)(r−1), expanding σ(p^a)σ(r^b) gives DF=−dM+k(p^(a+1)+r^(b+1)−1). Positivity of D gives k<p, even without an Euler factor. If D≤kr, then D F≤krF<kr^(b+1), since b≥2 and F<r². Thus d>0. More generally, d>0 alone gives rh<N(p−1)≤(p−1)², with h=p−k−1≥1. The bounds on the two endpoints of the convex expression (p−2)(p/r²+r/p³) are strictly below 1. Hence a≥3 contradicts d≥1 for all D>0 in this branch. With a=2, H=p²+p+1, the other bracket is Np² modulo the larger prime r, nonzero since r>p>N. Also kH<r³. For D≤kr both terms on the right of the remaining identity are nonnegative and strictly below r³, so their absolute difference is below r³, excluding all b≥3. For unrestricted D>0 and b≥4 the absolute difference reaches r^b, forcing D(r−1)≥r^b+kH and C>r^(b−2)≥M^(1/3).
* At a=b=2 I rederived T=v(u−1)+u²+u+1, so T−uv=u²+u+1−v>0. Substituting the reduced T and d into the quadratic gives the displayed w(A−w), with w,A of opposite parity. Since d≤k, d²−3k−D<A−1, and every integer w between 1 and A−1 has w(A−w)≥A−1. Thus w>A, giving positive odd j. Expansion yields D=k[j(d+3)−3]+(d+j)². This also proves D≥k+4 without assuming the Euler equation. For D>kr the bound follows since r>p>k≥3.
* For e=1, rearranging the hyperperfect equation gives D(q+1)=(k+1)v²−k+1. The eliminant H₀ is congruent modulo D to α⁵P(k) by reducing powers of αk. Therefore D divides H₀ without requiring an inverse of α modulo D. Its constant term modulo 2 is α⁵[(d+j)²+1], which is odd. The remaining terms contain β², which is even. Since β≤α+1≤2α, |X|≤4α≤4C. The bound |P(X)|<100000 C⁷ follows from (5·132²+5)C⁷<100000 C⁷, giving k<100000 C¹¹ for the reduced branch. For D>kr, C>r>k suffices for the theorem's growth assertion.
* For e≥5, the first Euler identity gives Dq>kS, since after division by q^(e−1) the extra positive terms in kS dominate (k−1)/q^(e−1). The second identity gives q⁵<k(S+q). The alternative q≥S violates q>k≥3. Therefore S⁴<2kC⁵, whence k¹⁵<2C⁵ because S>M>k⁴.
* For D<3k+16 parity gives D≤3k+14 and r≥11 guarantees D≤kr. The only smaller odd prime pair potentially allowing k<p is p=5,r=7,k=3, which violates D>0. Thus the reduced parametrization applies. Its monotonicity forces d=j=1, hence D=k+4. For e≥5, k¹⁵≥3¹⁵>2(7/3)⁵ is incompatible with the Euler estimate. For e=1, the discriminant calculation gives (r−p)²=4(k+2). Reducing modulo D in the Euler divisibility gives D dividing 4327, a prime, hence k+2=4325. This is between 65² and 66². The bound D≥3k+16 follows, giving q<(k+1)M/(3k+16)<M/3.
* For the absolute bound, when d<0 the fact that d≤−1 gives DF>M, so C>M^(1/4) using k<M^(1/4) and F<pr≤M^(1/2). The d>0 case with b≥4 was checked above. For the remaining reduced case, p<3k follows from d>0. Also r<(k+2)d+3k+j+1≤2kC+6C+3k+1<9kC as k≥3, C≥1. Thus M<729k⁴C²<729·10²⁰ C⁴⁶. Substituting into q<(1+1/k)M/C gives q<5 M^(45/46). The constant follows by the exact test 4⁴⁶·729·10²⁰<15⁴⁶. In the e≥5 branch, q⁵<2(k+1)M<4 M^(5/4), which more than suffices.

I also replayed the manuscript's standard-library arithmetic checks. Their scope is the identities and finite arithmetic. The preceding inequalities establish coverage of the unbounded cases. This review does not establish priority or the full conjecture.

## Optional additional restriction

The same eliminant rules out (d,j)=(3,1). This strengthens q<M/3 to q<M/5 for all solutions under the same assumptions, without changing the absolute exponent bound. It is a separate deduction, not a prerequisite for the reviewed claims.

If D>kr then q<(k+1)M/(kr)≤(4/33)M<M/5 since r≥11. Otherwise the reduced parametrization holds. The manuscript already excludes (1,1). For (3,1) we have C=3+16/k≤25/3, contradicting k¹⁵<2C⁵ when e≥5. When e=1, D=3k+16 divides |H₀|=11,681,613=3²·97·13381. Since D≡1 mod 3 and D≥25, the only possible values are 97, 13381 and 1,297,957. Both displayed prime factors can be verified by trial division through their square roots. The square of (r−p)/2 must be 3k²+11k+12 in this case.

| D | k | Required square | Integer square root |
| ---: | ---: | ---: | ---: |
| 97 | 27 | 2,496 | 49 |
| 13,381 | 4,455 | 59,590,092 | 7,719 |
| 1,297,957 | 432,647 | 561,555,038,956 | 749,369 |

All three required squares lie strictly between consecutive squares. The remaining choices have d≥5 or j≥3. For d≥5 the defect is at least 5k+36. For j≥3 it is at least 9k+16. Either bound exceeds 5(k+1), giving q<M/5. No exclusion of solutions in the remaining range is asserted.
