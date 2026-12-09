# Finite quintic construction from the leading output coefficient

Use the [signed decimal coefficient construction](../pell/inverse-output-construction.md) with centered input numerator \(R=r_0+r_1X+r_2X^2+r_3X^3+r_5X^5\) and output index \(S=s_0+s_1X+s_2X^2+s_3X^3+s_4X^4\). Both normalized constant terms satisfy \(r_0>0,s_0\ge0\), and \(s_4>0\). The coefficient of \(X^8\) is nonzero, so \(r_3r_5\ne0\). The unsigned words are \(B_i=[X^i]5(S^2+S)\); the signed values at internal groups are \(E_i=-[X^i]R^2/8\), \(1\le i\le8\). In particular \(s_1,s_3\ge0\); \(s_2\) can be negative. All internal groups obey \(|E_i|\le B_i\le19|E_i|\). Their lowest nonzero decimal digits agree up to sign modulo ten. If \(v_p(E_i)\le v_{p'}(E_i)\), for \(\{p,p'\}=\{2,5\}\), then \(v_p(B_i)=v_p(E_i)\), provided the first valuation is strictly lower; the same holds on equality because the lowest nonzero digit is then a unit at both primes. [Signed-word bound](../independent/digit-ratio-review.md)

The group \(B_8=5s_4^2\) gives finitely many \((r_5,r_3)\) and seam pairs by the same `high_rows` inversion as for the cubic. In particular \(r_3r_5=-4E_8\). The allowable leading absolute coefficient is the one specified by the top digit, times a nonnegative power of ten. Hence the finite input is just \(s_4\).

## Restrictions before reconstructing the interior

Set \(P=(\pm R-3)/2\), choosing the sign to make its leading coefficient positive. The [coefficient restrictions](polynomial-coefficient-filters.md) imply \(4\mid r_i\) for \(i=1,2,3,5\), and \(5\mid r_i\) for \(i=1,2,3\). If \(5\nmid r_5\) then \(5\mid r_0\). Also
\[
 S^2+S\equiv (R-r_0)/4\pmod2.
\]
Indeed the seam used in the mod-five proof shows \(2Q_i\equiv [X^i]G\pmod2\), where \(G=P(P+3)/2\). At the top \(Q_{10}=0\) while \(G_{10}=([X^5]P)^2/2\) is even. At the constant term \(2Q_0\) is even. Expanding \(G-G(0)\) gives \((P-P(0))/2\bmod2\). Global sign does not matter modulo two. Comparing coefficients shows \(s_4,s_3,s_2\) even, \(8\mid r_5,r_3\), and \(r_2/4\equiv r_1/4\equiv s_1\pmod2\).

* If \(v_2(r_5)=3\), then \(E_5=-(r_5r_0+r_2r_3)/4\) has \(v_2(E_5)=1\) and \(v_5(E_5)\ge1\). But \(B_5=10(s_4s_1+s_3s_2)\) is divisible by four. This excludes that state.
* Suppose \(20\mid s_4\) and \(5\mid r_5\). If \(r_2/4\) were odd, then \(E_4=-(r_2^2+2r_1r_3)/8\) would have \(v_2=1\) and \(v_5\ge2\). Yet \(B_4=5(s_2^2+2s_1s_3+(2s_0+1)s_4)\) is divisible by four. Hence \(8\mid r_2,r_1\). Now \(100\mid E_4,E_6\) where \(E_6=-(r_3^2+2r_5r_1)/8\). Since \(B_6=5(s_3^2+2s_4s_2)\), we get first \(5\mid s_3\), and then from \(B_4\), \(5\mid s_2\). Thus \(500\mid B_6\), and \(25\mid B_5\).
* In this branch, \(v_2(r_5)=4\) gives \(v_2(E_5)=2\). If \(v_5(E_5)\ge2\), this contradicts \(8\mid B_5\). Otherwise the only possibility is \(v_5(E_5)=1\), which contradicts \(25\mid B_5\).
* Still in this branch, if \(v_5(r_3)=1\) and \(v_5(r_5)\ge2\), then \(v_5(E_6)=2<v_2(E_6)\), contrary to \(500\mid B_6\).
* Write \(b_2=v_2(r_3)\). Suppose \(2b_2<4+v_2(r_5)\), \(j=2b_2-3\le\min(2v_5(r_3),v_5(r_5)+1)\), and \(j<v_2(s_4)+2\). Then \(v_2(E_6)=j\le v_5(E_6)\). The odd value \(j\) cannot equal \(v_2(B_6)\), since \(2s_4s_2\) is divisible by \(2^{j+1}\) and \(s_3^2\) has even valuation when nonzero. The same contradiction holds if \(s_3=0\).

## An effective all-coefficient bound

Fix a surviving top. Let \(a=|r_5|, b=|r_3|, z=s_3, v=|s_2|\) and put
\[
 M=40s_4/a,\quad K=19(M^2+40b/a)/40,\quad L=38bs_4/a,\quad N=19b^3/(40a).
\]
Group seven yields \(|r_2|\le Mz\). Group six gives \(|r_1|\le (40(z^2+2s_4v)+b^2)/(2a)\). Group four now gives
\[
 v^2+2s_1z+(2s_0+1)s_4\le Kz^2+Lv+N.
\]
For any positive trial bound \(Z\), take a rational \(V\) at least the positive root of \(V^2-(L/Z)V-K-N/Z^2=0\), and set \(J=K+LV/Z+N/Z^2\). For all \(z\ge Z\), this implies \(v\le Vz\), \(s_1\le Jz/2\), and \((2s_0+1)s_4\le Jz^2\). The terminal equation and \(|E_0|\le B_0\) give \(r_0^2\le9+40s_0(s_0+1)<16(2s_0+1)^2\). On the other hand group six forces \(|r_1|\ge\eta z^2\) whenever
\[
 \eta=\bigl((40/19)(1-2s_4V/Z)-b^2/Z^2\bigr)/(2a)>0.
\]
Group two satisfies \(r_1^2\le8B_2+2r_0|r_2|\), where \(B_2=5(s_1^2+(2s_0+1)s_2)\). Substitution therefore gives
\[
 \eta^2 z\le 10J^2/Z+40JV/s_4+8JM/s_4.
\]
When the right-hand side is strictly less than \(\eta^2 Z\), no \(z\ge Z\) works. Doubling \(Z\) eventually reaches this inequality: \(V,J\) stay bounded and \(\eta\to20/(19a)>0\). The program uses exact rational arithmetic with an outward integer bound for the square root defining \(V\).

## Reconstruction at each allowed value of \(s_3\)

Invert \(B_7=10s_4s_3\) down from the known seam, recovering \(r_2=-4E_7/r_5\). The preceding quadratic inequality bounds \(v\) even when \(s_3=0\). For each signed \(s_2\) in this finite interval, invert \(B_6\) and solve for \(r_1\). For each of the ten possible digits below group four, decode the known \(E_4\) to obtain \(B_4\) and its upper digit. This fixes
\[
  (2s_0+1)s_4+2s_1s_3=B_4/5-s_2^2.
\]
For \(s_3>0\) this gives a bounded interval and one congruence for \(s_1\), and determines \(s_0\). Invert \(B_5\) between its two known seam digits to solve for the positive odd \(r_0\). At \(s_3=0\) the displayed relation fixes \(s_0\); invert its terminal group first to get all \(r_0\) and decode \(E_5\) to obtain \(s_1\). Finally test the terminal group and groups one through three from each units digit, with exact words and matching seam. This is a finite construction for each fixed \(s_4\), with no input bound on the other seven coefficients.

The [top-state receipt](quintic-top-results.json) records 1,970 states through \(s_4=400\). Arithmetic filters eliminate all states below 400. Four states remain at 400, with pairs \((r_5,r_3)=(800,-4000),(8000,-400)\) and both simultaneous sign reversals. Their strict \(s_3\) bounds are respectively 536,870,912 and 67,108,864. The full calculation at 400 is **not** claimed. [Top inversion and bound](quintic_frontier.py) · [Interior reconstruction](quintic_reconstruct.py)

These are ordinary coefficient calculations. A positive identity is still needed to settle the registered infinitude problem.
