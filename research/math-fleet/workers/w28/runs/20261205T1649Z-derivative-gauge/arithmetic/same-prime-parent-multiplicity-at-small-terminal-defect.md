# Actual parent multiplicities at a common terminal prime

Fix \(0<x<1\). Suppose the ordinary Euler law has bounded upper symmetric density at \(x\), or take any rational \(x\) without a density hypothesis. Write \(R_v=\varphi(v)/v,\ t=(R_m-x)^{-1},\ E_m=m/t=\varphi(m)-xm,\ V_j(m)=t(\log m/\log t)^j/[m(\log t)^2]\). Labels are positive squarefree, \(Y<t\le2Y,\ L=\log Y\). All constants below can depend on \(x\), and those involving \(V_j\) on the fixed \(j\) and fixed upper exponent \(A\). This is a count of true labels, not of candidate arithmetic offsets.

**Rank forced even at real centres.** Uniformly over positive squarefree \(m\) of rank \(k=\omega(m)\),
\[
                         \log t\ll_x 2^k .                               \tag{1}
\]
For real finite-upper-density centres, prime-intensity-tilt.md in the parent run directory already proves (1), more generally for absolute gaps on both sides, by grouping primes at a suitable reciprocal-sum stopping index. The blocks below give an alternative positive-side proof adapted to the ancestry estimate and the multiplicity application. At rational \(x=a/b\) in lowest terms the sharper explicit constant from sharp-rational-gap.md already follows from Nielsen's first-crossing result, since every prefix of a positive \(m\) remains strictly above \(x\). We give one argument for finite upper density at real \(x\) and for rational \(x\). Both supply the pointwise prefix separation \(T_v\ll_x v\log(2v)\) whenever \(R_v>x\). For rational \(x\) use \(T_v\le b v\); for the bounded-density cylinder proof see largest-prime-cofactor-packing-for-deeply-aligned-successors.md. No smoothness condition on \(m\) is needed for (1).

Order its primes increasingly. A step from \(v\) to \(vq\) has \(T_{vq}=T_v q/(q-Q_v)\), \(Q_v=1+xT_v\), and is called critical here if \(q\le2Q_v\). Every noncritical step grows time by a factor at most 2. Group the process in consecutive blocks ending at critical steps, leaving a possibly empty noncritical tail. For a block starting at \(v\), after \(i\) prime insertions from the root, of length \(r\ge1\), the final prime is at most \(C_x2^rT_v\). All its predecessors in the block are smaller. If \(a=\log(2v)\), \(a'=\log(2v')\) at the next checkpoint, separation at the initial label yields
\[
 a'\le(r+1)a+r\log(2+a)+C_x r^2 .
\]
First \(a_i+C\le C_x^{i+1}\) at all checkpoints: each such update multiplies \(a+C\) by at most \(C_x^r\) for a suitably enlarged constant. Thus \(\log(2+a_i)\ll_x i+1\). As \(r+1\le2^r\), the increase of \(a_i/2^i\) from one checkpoint to the next is at most \(C_x(i+1)/2^i\), uniformly in \(r\) by boundedness of \(r^2/2^r\). Summing over distinct checkpoint indices gives \(a_i\ll_x2^i\). Through the remaining noncritical tail \(T_m\le2^{k-i}T_{v_i}\); taking logs and applying separation once more proves (1), including the case with no critical step.

**Packing at a prescribed divisor.** For every positive squarefree integer \(B\) and every \(e>0\),
\[
 \#\{m:B\mid m,\ Y<T_m\le2Y,\ 0<E_m\le e\}
       \ll_x 1+\frac{e^2Y\,2^{\omega(B)}}{B^2 L}.                     \tag{2}
\]
If \(B=p\) is prime this bounds, in particular, all ordered parents at the *same* largest prime \(p\). The strict range \(e<c_x p\sqrt{L/Y}\) contains at most one such parent, for a sufficiently small constant \(c_x>0\).

Indeed write \(m=Bn\). The rank bound gives \(\varphi(n)\) divisible by a fixed power of 2, \(D_{Y,B}\gg_x L/2^{\omega(B)}\), common to all such \(n\). Use that every odd prime in \(n\) contributes at least one factor 2 to \(\varphi(n)\); take \(1\) if the indicated bound is small, otherwise take the greatest power of 2 below a suitably small constant times \(L/2^{\omega(B)}\). We have \(n\le2eY/B\). The fractions \(R_n\) lie in an interval of length \(\le1/(xY)\), since \(R_m=R_B R_n\), \(R_B\ge R_m>x\). Distinct squarefree \(n_1,n_2\) have distinct ratios. To check equality, cancel all primes common to the supports. If a prime remains, the largest one appears in exactly one denominator and divides none of the remaining (strictly smaller) decremented primes on either side, an impossibility. Thus the integer \(\varphi(n_1)n_2-\varphi(n_2)n_1\) is nonzero and a multiple of \(D_{Y,B}\). The fractions are separated by at least \(D_{Y,B}/(2eY/B)^2\). Interval packing proves (2); when this strict separation exceeds the interval length there is at most one. The argument works for closed, open, or half-open choices at the ends.

For \(B=p\), the exact resultant is
\[
 (p-1)(\varphi(n_1)n_2-\varphi(n_2)n_1)=E_{pn_1}n_2-E_{pn_2}n_1 .
\]
If \(x=a/b\) and the integer residual \(K=bE_{pn}\) is fixed, distinct parents satisfy
\[
 b(p-1)(\varphi(n_1)-\varphi(n_2))=ap(n_1-n_2).
\]
For \(p\nmid b,\ p>2\), their integer spacing is at least \(b(p-1)D_{Y,p}/\gcd(ap,b(p-1)D_{Y,p})\gg_x pL\), since \(p\nmid b(p-1)D_{Y,p}\). For a fixed \(p,K\) there are at most \(1+O_x(KY/(p^2 L))\) possible parents. The full packing (2) also compares different defects, without summing this initial 1 over each \(K\).

**Weights and the hypotheses for vanishing.** Let \(0<E_m\le e_0\le Y^A\). If the set with \(B\mid m\) in an individual dyad is nonempty, let \(e_*\) be its actual least defect. Its true weight satisfies
\[
 \sum V_j(m)\ll
       \frac1{L^2}\left(\frac1{e_*}
            +\frac{e_0Y\,2^{\omega(B)}}{B^2 L}\right).                 \tag{3}
\]
An empty set contributes zero. Indeed \(h_m=\log(E_m t)/\log t\le1+A+o(1)\). Sort \(E_m\) by doubling intervals starting at \(e_*\) and apply (2) at their upper endpoints; the two geometric sums give (3). At rational \(x=a/b\), \(e_*\ge1/b\). For any fixed \(0\le s<2,\epsilon>0\), prescribe **one arbitrary prime** \(p=p(Y)\) in each ordinary dyad with \(p^2\ge Y/L^s\), and take \(e_0\le L^{2-s-\epsilon}\). Then (3) is \(O_x(L^{-2}+L^{-1-\epsilon})\): the full series over dyads is absolutely convergent with no distribution hypothesis. More generally at rational \(x\) an assigned family of marked divisors is summable with multiplicities whenever the ordinary dyad sum of the right side of (3), summed over that family and with \(1/e_*\) replaced by \(b\), converges.

At a real point of bounded upper density only, an eligible \(m\) has \(1/E_m\ll_x L\) on this polynomial-size sector by separation. At a point of **ordinary finite differentiation**, including derivative zero, the sharper estimate is \(1/E_m=o(L)\), uniformly over all eligible \(m\) on each large dyad. Here eligibility \(P^+(m)\le T_m\le2Y\) suffices. In the full ordinary random Euler product fix exactly the prefix pattern \(m\) through \(2Y\). Its probability is \(\prod_{q\le2Y}(1-1/q)/\varphi(m)\gg 1/(mL)\). The independent remaining expected multiplicative loss is \(O(\sum_{q>2Y}q^{-2})=O(1/(Y L))\), by the ordinary prime upper bound. Markov places it within \(1/(Y\sqrt L)\) of \(R_m\) with probability \(1-O(1/\sqrt L)\). At a finite derivative the full measure of this interval is \(o(1/Y)\) uniformly over \(R_m\in x+[1/(2Y),1/Y]\). This follows by subtracting the two expansions at \(x\), including possible endpoint atoms by an arbitrarily small enlargement; the density remainder is uniform on this compact shrinking range. Hence \(Y/(mL)=o(1)\) and the claim follows. Equality of ratios of different non-squarefree integer representatives is irrelevant: the prefix pattern is canonically squarefree.

Consequently whenever \(e_0Y/(p^2 L)=o(L)\), the whole low-defect mass at a prescribed largest prime per ordinary dyad is \(o(1/L)\) at every point of finite differentiation. Its contribution on *each* doubling interval of log time tends to zero, by summing over \(O(L)\) ordinary dyads with logs comparable to \(L\); its cumulative mass through \(X\) is \(o(\log\log X)\). At a finite positive derivative this is negligible relative to the calibrated unrestricted zeroth mass, and therefore relative to every fixed original nonnegative integer moment by the lower height bound. It need not be absolutely summable under finite differentiation alone because no rate in \(1/e_*=o(L)\) was used. Under mere bounded upper density this proof gives its stated upper, without asserting the uniform little-o for the singleton contribution. Lowering (3)'s second term does not prove the same estimates simultaneously for all possible choices of the largest prime.

**An exact collision.** With \(x=13104/14089,\ p=73\), the two ordered parents \(1247,1633\) produce \(m=73n\) in the same \(2^{14}<T_m\le2^{15}\) dyad, with the same integer residual \(K=73584\) and strictly subunit positive offsets. The registered algebra, squareness checks, 2-adic resultant divisibility, strict offsets and exact dyadic endpoints can be replayed in same-prime-parent-multiplicity-replay.cjs. Thus equality of \((p,K)\) can occur; the spacing restriction is doing arithmetic work.

Earlier W28 rational-farey-rank-log-saving.md uses 2-adic numerator spacing on inserted divisors at rational \(x\); sharp-rational-gap.md gives the stronger explicit rational rank constant. w28-microscopic-prime-origin-packing.md controls all-parent offset mass and dispersion of normalized terminal ordinates, and w28-critical-prime-location-and-parent-packing.md controls distributions of the mark location. Here the real rank bound is an alternative derivation of the established gap; the counts at a fixed actual factor, the integer collision example, and arithmetic summation for repeated parents use the finer small-defect data of the labels.
