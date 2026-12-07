# Exact finite words from continuous three-phase degree inequalities

Let three phase masses increase along a linearly ordered interval. Write \(C_i(t)\), \(i\in\mathbb Z/3\), for their continuous nondecreasing cumulative masses, starting at zero and ending at \(V_i\). An earlier vertex in phase \(i\) can be joined to a later vertex of phase \(i-1\); reversing phase names gives the other convention. Suppose phase \(i\) can increase only where
\[
                          C_{i+1}-C_{i-1}\ge b_i.               \tag{1}
\]
Precisely, (1) holds \(dC_i\)-almost everywhere. Each \(b_i\) is an arbitrary fixed real number. Given any mesh size \(\eta>0\), there is a **finite** ordered word of weighted single-phase vertices with exactly the same three total masses, in which every positive step satisfies the same inequality at its prefix. The word differs from the original ordered adjacency, after coupling the points by phase mass, on unordered pair mass at most \(2\eta\) when \(\sum V_i\le1\).

This is an exact constraint-preserving discretization. Independent rounding of three lists of thresholds could destroy a tight original comparison. The mesh used below includes all its translated thresholds.

## A finite set of levels on each mass axis

Put a finite mesh of gap at most \(\eta\) on each \([0,V_i]\), including both ends. Regard the three axes as three copies of the real line. Between axes \(i-1\) and \(i+1\) translate by \(+b_i\) from the former to the latter, and by \(-b_i\) in reverse. Close the original mesh points under all these translations before restricting back to the three compact intervals. This adds only finitely many points in each interval. Indeed the graph of axes and translations is a triangle, with a single independent cycle whose translation is \(B=b_0+b_1+b_2\), up to orientation. Within each axis an orbit is contained in a translate of \(B\mathbb Z\) when \(B\ne0\); when \(B=0\) it has at most one point on each axis. There were finitely many seeds. The reasoning includes any additional finite set of prescribed prefix coordinates as seeds.

Let \(Q_i(x)\) be the greatest retained level no larger than \(x\). A comparison \(x\ge y+b_i\) survives as \(Q_{i+1}(x)\ge Q_{i-1}(y)+b_i\). If the translated lower level belongs to \([0,V_{i+1}]\) it is retained, by construction. If it is negative the claim is automatic, and if it exceeds \(V_{i+1}\) the original comparison was impossible.

## Ordering ties at first hitting times

For each positive level on axis \(i\), make a step of size equal to the gap from its predecessor. Its time is the first time \(C_i\) reaches that level. This prescription handles a plateau by using its left endpoint. The possible jump times are finite and each phase contributes at most one step at a given time, since the original path is continuous.

At a jump time every phase about to step is eligible at the rounded prefix *before any of the tied steps*. Indeed there is positive \(dC_i\)-mass in every left neighbourhood of a first positive hit. Choose a sufficiently short left interval without any other jump, and choose a point there where (1) holds for that phase. The rounded prefix is constant on that open interval and the comparison survives rounding. No simultaneous physical point satisfying the guards for multiple phases is required.

For two tied phases, take first the phase whose step increases the other phase's guard. For three ties let \(i\) have a smallest step length. Take \(i,i-1,i+1\), in that order. The second guard only increases; the last has gained the step of \(i-1\) and lost the step of \(i\), a nonnegative net change. This makes every step legal. All final masses are retained endpoints and are therefore reproduced exactly.

To compare the word with the original ordered graph, delay each cell of a phase mesh to its hitting time. The original times of different phases coincide on zero product measure since the continuous mass coordinates have atomless time marginals. If the order of an original pair is reversed, the later point lay in the time span used to collect the earlier point's mesh cell, allowing ties at its endpoint. For a fixed ordered pair of phases \(i,j\), the mass of such pairs is at most \(\eta V_j\) since the time spans of consecutive cells of \(i\) have disjoint interiors. Summing ordered distinct phase pairs bounds the unordered edit mass by \(2\eta\sum_j V_j\). This proves the assertion. Splitting a positive atom of an original single-phase word into a consecutive mass interval does not change any adjacency.

## Finite contexts

For the forward rule above the degree of a phase-\(i\) point is \(s_i+V_{i-1}+C_{i+1}-C_{i-1}\), where \(s_i\) is its fixed mass of external neighbours. Thus any common degree floor \(d\) gives exactly (1) with \(b_i=d-s_i-V_{i-1}\). On a segment between retained columns, use the initial prefix and the later masses outside the segment in the constants. Replacing the segment by its word preserves its entire phase profile at both ends, therefore preserves all degree contributions to external vertices. A triangle among three singleton phases would require a directed cycle in a strict total order.

## Opening a full six-cycle without lowering the degree floor

Consider a full column inside a cyclic representation at degree floor \(1/3\). Write \(m_i\) for its three opposite-pair masses. Each of its two opposite sites of phase \(i\) has mass \(m_i/2\). The six completed site degrees are exactly \(1/3\). Indeed their sum is two, and subtracting opposite degree equations gives equality of opposite capacities. The same conclusion holds for a positive-mass limit of full columns in graphs with minimum degree approaching \(1/3\): every one of the six original rows was bounded below before passing to the limit, even if one of the limiting capacities is zero.

For an ordered cyclic model choose the orientation of (1), and use the *absolute* cumulative phase masses. The three thresholds are \(b_i=1/3-V_{i-1}\), whose sum is zero. Set \(Y_i=C_i-a_i\) with constants \(a_{i+1}-a_{i-1}=b_i\). The singleton move in phase \(i\) is eligible precisely when \(Y_{i+1}\ge Y_{i-1}\). Let \(I_i,T_i=I_i+m_i\) be the translated prefix before and after the full column. A site sees earlier phase \(i+1\), later phase \(i-1\), and exactly half of each of those phases in its own column. Its degree equality says that the three midpoints \((I_i+T_i)/2\) are identical, say \(s\). In particular \(M=\max I_i\le s\le m=\min T_i\).

There is a legal singleton word of at most seven positive pieces from \(I\) to \(T\). If \(I_k=M\), raise coordinate \(k-1\) to \(M\); its positive guard entry is the maximum. The remaining coordinate can be raised to \(M\) since the other two are equal. From \((M,M,M)\) to \((m,m,m)\) use three equal increments in order \(i,i-1,i+1\). From the terminal vector \(T\) construct a reverse path: when \(T_k=m\) decrease coordinate \(k+1\) to \(m\), since the negative guard entry is the minimum, then decrease the last coordinate. Reversing these moves is legal since a phase's guard is independent of its own coordinate. Omit zero increments. Every piece has degree at least \(1/3\); all old external incidences and phase totals agree. Only internal edges of the column change, at cost at most \((\sum m_i)^2/2\) in unordered units. For a family of light full columns these edit costs add. This includes the boundary with a zero limiting phase.

[Uniform subthreshold consequence](Uniform-subthreshold-ordered-hosts.md) · [Original-word and midpoint replay](verify_guarded_words.mjs) · [Receipt](guarded-word-replay.json).
