# Eye constraints for six-turn Savage Go cycles

Assume both shortfalls of a six-turn capture cycle place exactly one stone. Number the turns modulo six, with A's shortfall on turn 0 and B's on turn 3. Write \(A_i,B_i\) for the sets immediately after turn \(i\), \(C_i\) for the enemy stones captured on that turn, and \(c_i=|C_i|\). The complete-turnover lemma gives \(B_0\subseteq B_3\) and \(A_3\subseteq A_0\). All of \(B_0\) dies on turn 4 and is reconstructed on turn 5. All of \(A_3\) dies on turn 1 and is reconstructed on turn 2. Turns 2 and 5 each capture three distinct singleton groups, all newly placed on the immediately preceding turn. [Turnover lemma](structural/SHORT-CYCLES.md)

Let \(H_0\) be the empty points left unfilled by A's placement on turn 0, before its captures. Each group of \(B_0\) has at least four such liberties. An *eye* in the following argument is a currently empty point all of whose neighbors belong to \(B_0\). Its neighbors can belong to different B groups. There is no assumption about conventional Go life.

## A surviving liberty is an eye

Fix a group \(G\) of \(B_0\) and a point \(h\in H_0\) adjacent to it. Suppose \(h\notin B_3\). Since \(h\notin A_0\) and \(A_3\subseteq A_0\), it is empty at the beginning of turn 4. To capture \(G\) on that turn, A must place a stone on \(h\). At the beginning of turn 0 it is empty again, so B removed that stone on turn 5. The three turn-5 removals are singleton groups. Every neighbor of \(h\) thus belongs to \(B_5\). Furthermore, a turn-0 residual hole cannot touch \(C_0\), by the shortfall lemma. Consequently all its neighbors belong to \(B_5\setminus C_0=B_0\). [Shortfall lemma](NO-CONSECUTIVE-SHORTFALLS.md)

These B stones all survive through turn 3. A could not place at \(h\) on turn 2 because that would create a singleton without a liberty. B could not have occupied it on turn 1 and lost it on turn 2, since that B stone would have joined surviving \(G\). It is therefore a residual hole on turn 3 as well. Two such holes touching the same component of \(B_3\) would belong to a single component of the complement of the turn-2 A stones. Indeed, that B component and both unfilled holes are disjoint from \(A_2\). The residual-hole lemma on turn 3 excludes this. Thus for each \(G\), at least three of its four initial residual liberties belong to \(B_3\setminus B_0\).

## A count across distinct eyes

At least two of the three turn-5 singleton vacancies remain unfilled on turn 0, since A places one stone. Let their number be \(e\in\{2,3\}\). Each of these \(e\) points is an eye. All its neighbors belong to \(B_5\), and its turn-0 residual chamber cannot touch \(C_0\). Each is empty on turn 3, as it must receive its new A stone on turn 4. The preceding argument shows that they touch distinct components of \(B_3\).

For each eye choose an adjacent group of \(B_0\). That group's component in \(B_3\) contains at least three distinct new \(B_3\setminus B_0\) stones on other original liberties. Different eyes require disjoint sets of three. Every chosen component dies on turn 4, because it contains \(B_0\). Continuing the game through turn 4 requires a further \(B_3\setminus B_0\) stone in a component that survives. Counting B's placements on turns 1 and 3 and its three losses on turn 2 gives

\[
c_0-1=|B_3\setminus B_0|\ \ge 3e+1.
\]

Therefore \(c_0\ge8\), and \(c_0\ge11\) when A's singleton placement does not reoccupy any turn-5 vacancy. Swapping the colors gives \(c_3\ge8\), or \(c_3\ge11\) if all three turn-2 vacancies are left unfilled on turn 3. Each of \(B_0,A_3\) contains at least two distinct groups.

## Every vertex must change

Every vertex of a connected board must change its status during such a period. An always-B vertex would belong to \(B_0\) and be captured on turn 4. The same reasoning excludes always-A vertices. If a vertex stayed empty throughout the period, any neighbor that was ever occupied could never be captured, since its group would retain that empty liberty. Its neighbors therefore all stay empty. Connectivity would force the board to remain empty.

These are necessary conditions on the one-stone shortfall case. They leave open the existence of a capture cycle. [Original problem](https://mathoverflow.net/questions/455291/go-variant-cyclic-or-not)
