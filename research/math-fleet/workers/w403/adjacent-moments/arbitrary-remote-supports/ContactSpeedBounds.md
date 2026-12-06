# Five velocity classes close to the lowest line of offsets

This strengthens the [five-small-speeds theorem](FiveSmallSpeeds.md) for a nonconstant ordinary/exceptional moment identity on a positive arithmetic ray. No cardinality bounds are imposed. Write \(v>0\) for a moving velocity and \(e\) for its integral offset. Fixed marks have positive offsets. Put \(\rho=\min e/v\) over all moving marks on both sides and call \(e-\rho v\) the residual of a mark. An integral parameter translation can make \(\rho\) nonnegative without changing any residual.

**Every speed \(u\) with a mark on \(e=\rho v\) has an additive relation**
\[
  m u=v_1+\cdots+v_l,\qquad
  1\le m\le4,\quad 1\le l\le15,\quad v_i\ne u.
\]
These are individual marks at other speeds on one side, and their residuals have sum at most 11. In particular some other speed lies in \([u/15,4u]\). The speed \(u\) may be the largest one present.

**At least five distinct speeds at most \(256u\) have marks with residual less than 1040.** The successive upper bounds on velocity are \(u,4u,16u,64u,256u\); the corresponding upper bounds on residual are \(0,11,56,252,1040\), the last three strict. The conclusion applies to every speed on the lowest line, regardless of how many smaller velocities exist.

### Extracting an actual small term

Retain only the marks of speed \(u\) and the fixed marks. At degree \(qu\) its discrepancy is
\[
 q!2^{q\ell}\big(W_{q+1}(C)e_q(A)-\tbinom{q+2}{2}W_{q+3}(B)e_q(D)\big),
\]
where \(\ell\) is the smallest offset at \(u\) across the two sides, and the two moving masks are shifted by \(\ell\). The constant equation holds. If just one moving mask is odd the bracket for \(q=1\) is odd. Otherwise both are odd and the [independently replayed 512 test](FourthCoefficientObstruction.md) supplies a nonzero bracket modulo 512 for some \(1\le q\le4\).

For the chosen contact speed, \(\ell=\rho u\). Since the full coefficient agrees, there is an actual term involving a different positive speed whose 2-adic valuation is at most \(q\rho u+\nu_2(q!)+8\). A term with \(k\) moving marks and total degree \(qu\) has valuation at least \(\sum e_i+\nu_2(k!)\): the fixed-base moment is odd and \((d)_k/k!\) is an integer on both sides. Therefore
\[
 \nu_2(k!)+\sum_i(e_i-\rho v_i)\le\nu_2(q!)+8\le11.
\]
Since \(\nu_2(16!)=15\), at most 15 marks occur. Remove any copies of \(u\), obtaining the asserted positive relation. The largest remaining summand is at least \(u/15\).

### Quantitative form of the subgroup tests

Put \(F(g)=\lceil\rho g\rceil\). Say a coefficient fails at precision \(H\) if the difference of its two order-one and order-three values after division by \(2^{F(g)}\) is nonzero modulo \(2^H\). In any nonempty subgroup of \(r\le4\) velocity classes assume each has a mark of residual at most the integer \(C\), and retain all its marks and the two fixed bases. Some positive degree \(g\le4\max v\) fails at precision
\[
 H=4C+B_r,\qquad (B_1,B_2,B_3,B_4)=(12,28,32,46).
\]

Here are the details ensuring the finite-precision assertion follows from the [actual subgroup certificates](PrimitiveVelocityBound.md). For one speed use the displayed bracket with \(\ell-\rho u\le C\). After division by \(2^{F(qu)}\) its valuation is strictly less than \(4C+12\). Induct on \(r\). If the full subgroup has no failure at the stated precision, each proper subgroup’s failure from the inductive bound requires an outside contribution at the same degree. The equal-degree relations underlying the primitive-determinant bound, the numerical-semigroup filters, and the shorter one- and two-group tests all follow. They only use the presence of such a contribution, bounded by four times the largest speed of that proper subgroup.

The distinct-atom filter also works at this precision. For an atom \(s\) the singleton comparison equates the two minimal offsets at that speed, since its two fixed-base multipliers are odd and the smaller offset is at most \(F(s)+C\). If atoms \(s,t\) had no other representation of their sum, the mixed coefficient on the two sides would have valuations \(1+\ell_s+\ell_t\) and \(2+\ell_s+\ell_t\). Their difference survives after division by \(2^{F(s+t)}\) at precision \(2C+2\) (use \(\ell_s+\ell_t\le\rho(s+t)+2C\)). This is within \(4C+B_r\).

The surviving primitive pairs, triples and quadruples are exactly among the five, 136 and 774 spectra covered by the published all-phase tests through degree \(4\max v\). Their respective verified precision ceilings are 28, 32 and 46. Let \(\rho_G\) be the minimum offset-to-speed ratio inside the subgroup. Its largest speed has some mark of residual at most \(C\), so \(0\le\rho_G-\rho\le C/\max v\). For \(g\le4\max v\), dividing by \(2^{\lceil\rho_G g\rceil}\) instead of \(2^{F(g)}\) costs at most \(4C\) bits. The earlier two-speed test used only an integral shift in primitive units; additionally dividing by the remaining ceiling can only decrease the valuation. This proves the bound in every branch.

If the subgroup contains a mark on the global line, \(\rho_G=\rho\), and the \(4C\) loss is unnecessary for its own finite-spectrum test. The proper-subgroup filters still use \(4C+B_{r-1}\), and the atomic comparison uses \(2C+2\). For \(r=2,3,4\) we may therefore use \(H=\max(4C+B_{r-1},B_r,2C+2)\).

### Iteration

Begin with the contact speed and take an outside mark in its proved relation: its velocity is at most \(4u\) and residual at most 11. For each larger subgroup chosen so far, the coefficient failure requires an outside term of valuation \(<F(g)+H\). Since valuations are integral, the sum of all moving residuals in that term is at most \(H-1+F(g)-\rho g<H\). Each is nonnegative. One new mark therefore has residual \(<H\), and its speed is at most \(g\le4\max v\). Applying the sharpened bounds for \(C=11,56,252\) gives \(H=56,252,1040\), respectively.

This is an unrestricted necessary condition on families in @kamijyojapan's problem. It does not decide an isolated pair or the two open children of the registered reduction. Earlier contributions to the adjacent-moment problem are due to @RoaringRagnar, @YizhiJiao and @jknollm.

[Exact-arithmetic checks](verify-contact-bounds.cjs) · [Results](contact-bounds-check.json)
