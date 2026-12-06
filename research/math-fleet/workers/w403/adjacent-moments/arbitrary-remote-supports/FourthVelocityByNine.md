# Four distinct positive velocities by nine times the minimum

**Every nonconstant positive collision ray has at least four distinct velocities in $[u,9u]$, where $u$ is its least positive velocity.** This concerns both sides' combined physical speeds in the adjacent-support problem of @kamijyojapan. Fixed bases, multiplicities and mark offsets are unrestricted. The earlier one-, two-, and three-class cutoff alone gave $64u$.

## The eleven possible triples

Suppose no fourth velocity appears by $9u$. The [third-velocity theorem](ThirdVelocityBySix.md) gives a second speed $v\le4u$ and a third $w\le6u$. If $u$ divides $v$ but does not divide $w$, the atom sum $u+w$ needs a second representation. Below that degree the only nonmultiple is $w$; consequently the sum requires a separate velocity and contradicts the assumed absence of a fourth. If both are multiples of $u$, dividing the three by $u$ gives $(1,p,q)$ where $2\le p\le4$ and $p<q\le6$, nine possibilities.

If $v$ is not divisible by $u$, the mixed atom comparison at $u+v$ forces $w=u+v$. Indeed another speed strictly between $v$ and $u+v$ cannot participate in an alternative representation because every additional speed is at least $u$. Write $v/u=P/Q$ in lowest terms. Some subset containing a nonmultiple must enter a coefficient of degree $tu$ at $1\le t\le4$: otherwise these rows would satisfy the [already excluded one-class identity](FourthCoefficientObstruction.md) by themselves. Each nonmultiple involved is $v$ or $v+u$ and is congruent to $v$ modulo $u$. The number of such marks is at least $Q$, giving $P u=Qv\le4u$. The only nonintegral ratios are $3/2,4/3$, giving scaled triples $(2,3,5),(3,4,7)$.

## Bounds on the least class offsets

For the three speeds $s_i$, let $m_i$ denote the least offset across the two sides in class $i$. A moving multiplicity vector $c$ has total size $k$, degree $c\cdot s$, and coefficient valuation at least
$$
 c\cdot m+U(c),\qquad U(c)=\nu_2(k!)+\sum_i\binom{c_i}{2}.
$$
Each individual group has distinct integer offsets. The exceptional rising factorial is also divisible by $k!$, and all fixed-base moments are odd. If every representation of $s_i$ other than its singleton costs strictly more than $m_i$, equality forces both sides to attain $m_i$.

For each pair $i,j$ of distinct classes with $s_i+s_j$ among the tested degrees, a real collision must therefore satisfy at least one inequality from the following three lists:

1. $c\cdot m+U(c)\le m_i$ for a nonsingleton representation of $s_i$.
2. $c\cdot m+U(c)\le m_j$ for a nonsingleton representation of $s_j$.
3. $c\cdot m+U(c)\le m_i+m_j+1$ for a representation of $s_i+s_j$ different from the designated mixed pair.

If the first two options fail, the ordinary mixed pair has valuation exactly $m_i+m_j+1$, whereas the exceptional pair has valuation $m_i+m_j+2$. The third list must supply a term able to affect the lower bit.

## Unequal offset scales at coincident physical degrees

For a triple $A,B,A+B$ in coprime units, regard the velocities as the bidegrees $(1,0),(0,1),(1,1)$. Write $\alpha=m_A$ and $\beta=\min(m_B,m_{A+B}-m_A)$. In these coordinates subtracting $i\alpha+j\beta$ from every actual term gives nonnegative integral residual offsets with one attained mark on the axis and one transversely. The fixed masks are unchanged. In the physical coefficient at $Ai+Bj$, with $0\le j<A$, any other bidegree has the form $(i-tB,j+tA)$ for $t\ge1$. After dividing the *physical* row by $2^{i\alpha+j\beta}$ its extra valuation is at least $t(A\beta-B\alpha)$.

Consequently an inconsistency modulo $2^H$ in the independent bivariate rows proves that the actual minima obey
$$
 A m_B-Bm_A\le H-1 \quad\text{or}\quad A m_{A+B}-(A+B)m_A\le H-1.
$$
Indeed if both inequalities failed, all the other bidegrees would vanish at the tested precision. For these bivariate checks the fixed mask has zero low bit, the axis has a unit mark and at least one of the two transverse classes has a unit mark. Singleton parity at each bidegree identifies these bits on both sides. The source sums literal subset contributions, including rows with two or more transverse marks.

## Exact coefficient checks

At each ordinary modular-lift node every class with a visible bit has an exact minimum, after adding its phase normalization. Each remaining class has a known lower bound on its minimum. The contact condition fixes at least one class, leaving at most two unknown nonnegative excesses. The verifier discards a branch only when the preceding disjunctions have no simultaneous **real** solution, which suffices for arbitrary integer offsets. For each choice of inequalities the nonnegative orthant makes the polyhedron pointed; if nonempty it has a vertex. The archived replay tests the exact rational intersections of the boundary lines against every inequality using integer arithmetic. An independent elimination of linear inequalities gave precisely the same modular frontier at every phase and depth.

| Primitive speeds | Tested degree | Slope phases | Modular systems | Highest closing precision |
|---|---:|---:|---:|---:|
| 1, 2, 3 | 8 | 4 | 8,679 | 32 |
| 1, 2, 4 | 8 | 4 | 2,260 | 30 |
| 1, 2, 5 | 8 | 6 | 607 | 28 |
| 1, 2, 6 | 8 | 6 | 281 | 26 |
| 1, 3, 4 | 9 | 6 | 647 | 28 |
| 1, 3, 5 | 8 | 7 | 170 | 24 |
| 1, 3, 6 | 8 | 6 | 92 | 22 |
| 1, 4, 5 | 9 | 8 | 253 | 22 |
| 1, 4, 6 | 8 | 8 | 67 | 18 |
| 2, 3, 5 | 10 | 8 | 327 | 12 |
| 3, 4, 7 | 15 | 12 | 375 | 8 |

Each listed degree is at most nine times that row's least speed. All closing frontiers are empty. Run `node verify-fourth-speed.cjs` and compare [the complete phase ledger](fourth-speed-check.json).

The previous [four-class discrepancy by degree four times the maximum](FiveSmallSpeeds.md) now forces **at least five distinct velocities by $36u$**. In particular, the primitive five-class case has minimum one by [the common-smallest theorem](FiveShareSmallestVelocity.md), hence maximum at most 36. Combining $s_3\le6$ and $s_4\le9$ leaves 813 of the 52,812 primitive minimum-one spectra in the structural enumeration. These are restrictions on collision rays. The original adjacent-support assertion and both children of [the signed reduction](https://www.lefttosolve.com/r/52181) remain open.
