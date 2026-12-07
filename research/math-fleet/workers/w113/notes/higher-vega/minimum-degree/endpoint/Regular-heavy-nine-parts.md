# A sharper sparse-half bound for regular cyclic graphs

Let a finite triangle-free graph be maximal and admit a homomorphism to \(C_k=\operatorname{Cay}(\mathbb Z/(6k),\{\pm k,\ldots,\pm(2k-1)\})\). If it is \(n/3\)-regular, it has a set of \(\lfloor n/2\rfloor\) vertices spanning at most
\[
                       \frac{n^2}{36\sqrt2}.
\]
The constant is approximately \(0.01964186\). For real capacities summing to one the conclusion supplies a true half of that unordered edge mass. It also applies to all regular weighted words of full and singleton columns with the actual cyclic adjacencies. The statement is an upper bound; the computation below illustrates how closely the specific displayed policies can approach it.

The [regular cyclic prefix theorem](Regular-cyclic-sparse-halves.md) supplies a cut where each phase has total \(1/3\). It also establishes that a full column has equal opposite-site capacities and at least two equal phase masses. A saturated cyclic image splits into a word of such full columns and singletons with precisely its original adjacencies. All its occupied sites have weighted degree \(1/3\). These statements also hold with arbitrary nonnegative capacities and exact regularity on the occupied word. A finite maximal triangle-free graph is a complete blow-up of its occupied image: any missing edge between adjacent image sites would need a common neighbor, which would project to a triangle. This permits the weighted argument.

## The nine parts determined by a full column

Consider a full column of total mass \(p\), with phase masses \(m_0=u,m_1=m_2=b\). Each of its two opposite sites in phase \(i\) has capacity \(m_i/2\). Write \(d=u-b,\ q=1-p\). Thus \(u=(p+2d)/3,\ b=(p-d)/3\). In particular \(m_i\le1/3\) by the balanced cut.

Each exterior vertex sees exactly the two sites of one heavy phase \(i\). Let \(N_i\) be the class of these exterior vertices and \(n_i\) its mass. It is independent since its vertices share a neighbor. The degree of either heavy site in phase \(i\) gives
\[
                n_i=\frac13-\frac{p-m_i}{2}.
\]
An exterior vertex in \(N_i\) has degree \(1/3-m_i\) within the exterior. Thus for exterior edge masses \(e_{ij}\) between the three independent classes,
\[
          \sum_{j\ne i}e_{ij}=n_i(1/3-m_i).
\]
In particular \(n_1=n_2=(2q-d)/6\), \(n_0=(q+d)/3\), and
\[
 e_{12}=n_1(1/3-b)-\tfrac12 n_0(1/3-u)
       =\frac{(q+d)^2}{18}.
\]
Within the full column each different pair of phases spans the two matching edges of its six-cycle. Its entire internal edge mass is
\[
 H=\frac{2ub+b^2}{2}=\frac{p^2-d^2}{6}.
\]

Two types of genuine half give the bounds below.

1. **Two heavy phases.** For distinct \(j,k\), take all of heavy phase \(j\) and every exterior vertex in the third class \(N_i\). These vertices span zero edges. Fill the half with mass \(r=(1/3-m_j+m_k)/2\) from heavy phase \(k\). This is possible when \(m_j+m_k\ge1/3\), since \(m_j\le1/3\). Every such unit sees precisely \(m_j/2\) of the chosen vertices. The cost is
   \[
                   \frac{m_j(1/3-m_j+m_k)}4.
   \]
   If \(p\ge2/3\), all three phase pairs satisfy the feasibility inequality.

2. **Alternating heavy sites.** Take three alternate sites of the full six-cycle, every exterior vertex in \(N_1\), none in \(N_2\), and half the capacity on each vertex in \(N_0\). This has mass \(1/2\). To evaluate its cost, write the selection as \((w+x)/2\). The signed capacities \(x\) equal \(\pm w\) on the alternating heavy sites, \(w,-w,0\) on the three exterior classes \(N_1,N_2,N_0\). Their sum is zero. The term linear in \(x\) in the unordered edge sum is zero because all weighted degrees equal \(1/3\). The original edge mass is \(1/6\). Each exterior vertex sees two opposite heavy signs of equal magnitude, so the signed cross term between heavy and exterior vanishes as well. The signed internal and exterior contributions are \(-H\) and \(-e_{12}\). Hence this actual half has cost \(E\) with
   \[
                   36E=1+p-2p^2-qd+d^2.
   \]

## A column of mass at least two thirds

Put \(\tau=1/\sqrt2\). First suppose \(d\ge0\). The two equal heavy phases give cost \(b/12=(p-d)/36\). Also \(u\le1/3\) gives \(d\le q/2\), so the alternating half costs at most \((1+p-2p^2)/36\). If \(p\le\tau\), the first cost suffices. If \(p\ge\tau\), the second suffices because \(1+t-2t^2\) decreases for \(t\ge2/3\) and equals \(\tau\) at \(t=\tau\).

If \(d=-s<0\), use \(j\) of mass \(b\) and \(k\) of mass \(u\). Its cost multiplied by 36 is
\[
                  (p+s)(1-3s)\le p-s,
\]
as \(p\ge2/3\). If this cost exceeds \(\tau/36\), then \(p>\tau+s\). In the alternating half the excess of 36 times its cost over \(\tau\) is
\[
            -(p-\tau)\bigl(2(p+\tau)-1\bigr)+s(q+s).
\]
Here \(s\le q\) because \(n_0\ge0\); hence \(q+s\le2/3\), whereas \(2(p+\tau)-1>1\). The excess is negative. This proves the claimed upper bound whenever a full column has mass at least \(2/3\).

## All other column sizes

Use the three selections of the regular cyclic prefix theorem, each taking all of phase \(j-1\) and the earliest \(x=1/6\) from phase \(j\). If any target ends at a seam or a singleton, its cost is at most \(1/72\). Otherwise at most two distinct full columns contain the three interior crossings. The median \(t\) of a full column is common to its three cumulative phase intervals; their respective lengths are \(m_i\).

If all crossings occur in one full column of mass \(p\le2/3\), a phase of mass at most \(1/5\) gives cost at most \(1/72+(1/5)^2/8=17/900\) by the prefix identity. If instead all phases exceed \(1/5\), every pair is feasible in the two-heavy-phase policy. Take \(j\) of middle mass, \(k\) of smallest mass. The middle mass is at most \((2/3-1/5)/2=7/30\). Its policy costs at most \((7/30)/12=7/360\).

Suppose two full columns have crossings, one with exactly one and the other with exactly two. Write their masses as \(p_1,p_2\). In the first column the unique crossing belongs to the exceptional phase \(u>b\) of a triple \((u,b,b)\). The regular prefix identity gives excess over \(1/72\) at most \(D_1(p_1-D_1)/12\), where \(D_1=u-b\): its boundary potential is \(-D_1^2/8\), and the two remaining phases miss \(x\), so \(2|x-t|\ge b\). In the second column the crossing phases are the two equal masses \(b,b\), with \(u<b\). Each has zero boundary potential. The two-width correction is \((b^2-4(x-t)^2)/8\), and \(2|x-t|\ge u\). Thus their common excess is at most
\[
                 (b^2-u^2)/8
                    =D_2(2p_2-D_2)/24,\qquad D_2=b-u.
\]

If the largest independent mass \(\alpha\) is at least \(41/100\), the independent-set bound of Razborov gives \(\alpha(1/2-\alpha)/2\le369/20000\) up to \(\alpha=1/2\); a larger independent set contains a half. For real graph weights, the same inequality follows by rational blow-ups and continuity of the finite box-constrained optimum. [Razborov, *More about sparse halves in triangle-free graphs*, Theorem 3.6](https://people.cs.uchicago.edu/~razborov/files/halves.pdf)

If \(\alpha\le41/100\), the two independent phase partitions at the seams on either side of each full column give \(D_i\le D=2(41/100-1/3)=23/150\). When either \(p_i\le2/5\), the corresponding excess is at most \(Dp_i/12\), so the cost is at most \(19/1000\). Otherwise both \(p_i>2/5\), and \(s(p_1-s)\) and \(s(2p_2-s)\) increase on \([0,D]\). Substitute \(D\) in both bounds. Since \(p_1+p_2\le1\), their minimum is at most
\[
 \frac{D}{12}\min(p_1-D,p_2-D/2)
 \le \frac{D}{12}\left(\frac12-\frac{3D}{4}\right).
\]
Adding \(1/72\) gives less than \(19/1000\). Consequently the entire regime with all full masses at most \(2/3\) has cap \(7/360<1/(36\sqrt2)\). Concave two-coordinate rounding yields a floor half in the original unweighted graph. The small-column estimates also retain the stronger bound proved earlier when all full masses are at most \(1/2\).

## Physical arithmetic checks

[The integer verifier](verify_regular_heavy.mjs) constructs 614 distinct indexed test cases as actual weighted sites of \(C_k\), deriving edges directly from cyclic distance. It checks every occupied degree at 10,888 sites. Across 1,628 full columns it computes the three exterior classes from opposite-neighbor pairs, checks the literal exterior and internal edge identities, then builds and prices 2,960 feasible two-phase halves and 1,628 alternating halves. Its examples include one-pivot, two-pivot and singleton/seam cases and both signs of the exceptional heavy mass. All 614 upper checks use the squared rational inequality \(\beta^2\le1/2592\). The [receipt](regular-heavy-replay.json) records the exact counts and source digest. The universal result follows from the analytic inequalities and applies to every finite word.
