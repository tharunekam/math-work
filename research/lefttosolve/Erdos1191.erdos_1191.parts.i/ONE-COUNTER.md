# Quadratic growth for Sidon sets recognized by one counter

Suppose a fixed nondeterministic one-counter automaton accepts exactly the canonical positive base-$b$ representations of a Sidon set $A$. The counter takes nonnegative integer values. A transition reads one digit or the empty word, tests zero or positivity if needed, and changes the counter by $-1$, $0$, or $1$. Then
$$
|A\cap[1,x]|=O((1+\log_b x)^2).
$$
The implicit constant depends on the automaton and base. A deterministic one-turn automaton attains this order.

## Height of a shortest computation

Pighizzini and Prigioniero proved the linear height reduction for general pushdown automata. Their Theorem 10 deletes silent transitions while preserving the transitions that consume input. The argument below specializes that proof to one counter and gives the constant used in the counting bound. [Theorem 10, Appendix, pp. 14–15](https://doi.org/10.1016/j.ic.2025.105329)

Use an initial counter of zero and accept after the entire input has been consumed with counter zero in a designated final state. Final-state acceptance at arbitrary height reduces to this convention by allowing a silent transition from each old accepting state into a new mode that only drains the counter and then accepts at zero. Let $q$ be the number of states after these modifications.

Fix an accepted input of length $n$ and choose an accepting computation with the fewest transitions. Let $H$ be its maximum counter height. We claim $H\le q^2(n+1)$. The case $H=0$ is immediate. Fix a time $p$ at height $H$. For each $1\le h\le H$, let $L_h$ be the last time at height $h$ up to and including $p$, and let $R_h$ be the first time at height $h$ from $p$ onward. These times exist because the counter starts and ends at zero and moves by unit steps. The $L_h$ increase strictly, the $R_h$ decrease strictly, and $L_H=R_H=p$.

For $1\le h<H$, mark the boundary between $h$ and $h+1$ if a digit is read from $L_h$ to $L_{h+1}$ or from $R_{h+1}$ to $R_h$. These transition intervals have disjoint interiors and share no transition, so at most $n$ boundaries are marked. Removing the marked boundaries partitions the $H$ levels into at most $n+1$ consecutive blocks.

Within a block the pairs of control states at $(L_h,R_h)$ are distinct. Indeed, if levels $i<j$ had the same pair, delete the silent slices from $L_i$ to $L_j$ and from $R_j$ to $R_i$. Lower the part from $L_j$ to $R_j$ by $j-i$. Its original height is everywhere at least $j$ by the choice of the two times and the unit-step hypothesis. After lowering, every height on this part is at least $i\ge1$, so the truth of each zero or positivity test is preserved. The matching pairs give valid joins at both ends with the same counter heights. The shortened computation reads the same input and still accepts, contradicting minimality. Each block therefore has at most $q^2$ levels, proving the claim.

## Counting distinct accepted values

Adjoin a fresh initial mode that consumes arbitrary leading zeros and then enters the original initial state silently at counter zero. Apply the height bound to this padded automaton. For a fixed length $n$, construct vertices $(p,s,h)$ with $0\le p\le n$, state $s$, and $0\le h\le q^2(n+1)$. Include each enabled transition inside this box. A silent edge has weight zero and stays at position $p$. Reading digit $d$ advances from $p$ to $p+1$ and has weight $d b^{n-1-p}$. Add an output vertex reached with weight zero from the accepting configurations at position $n$. The accepting path weights are exactly the positive members of $A$ below $b^n$. The height lemma supplies a path for every padded input, and every path in the box is a valid computation.

Every directed cycle stays at a single position and uses only silent edges. Contract each strongly connected component and retain all intercomponent edges, including parallel edges with different weights. Between any two vertices of a component there is a path of weight zero, so this contraction preserves the path weights from the initial configuration to the output. The resulting acyclic graph has $O((n+1)^2)$ edges, since the original automaton has a fixed finite transition set.

At each vertex take the support of path weights from the initial vertex, including the empty path of weight zero there. The initial component has support $\{0\}$, since all such paths stay at position zero. Every other support is the union of predecessor supports translated by their edge weights. The output is Sidon. The verified translation-circuit inequality [W69Circuit.ncard_le_wires](W69Circuit.lean) therefore bounds its cardinality by the number of edges whenever it has at least two elements. Outputs of size zero or one satisfy the same asymptotic estimate directly. Taking $n=1+\lfloor\log_b x\rfloor$ gives the claimed bound.

## A sharp deterministic one-turn example

For integers $1\le u<v$, take $N(u,v)=27^u+3\cdot27^v+9\cdot27^{u+v}$. Its canonical base-27 word is
$$
9\,0^{u-1}\,3\,0^{v-u-1}\,1\,0^u.
$$
Increment once on the initial $9$ and on every zero before the $3$. Keep the counter fixed through the $3$, the middle zeros and the $1$. Decrement on each trailing zero and accept at the end only when the counter is zero. Finite control enforces the displayed tag order, so the counter changes direction at most once.

A pair sum has no carry because each column contains at most two of each of the tags $1,3,9$, and even the bound $2+6+18=26$ is below 27. The three ternary digits of the column total recover the multiplicity of each tag. Thus the sum determines the three unordered pairs of $u$ values, $v$ values and $u+v$ values, including repetitions. If both coordinate pairs have distinct entries, crossing the pairing of $u_1,u_2$ and $v_1,v_2$ cannot preserve the sum pair because $u_1+v_1$ equals neither $u_1+v_2$ nor $u_2+v_1$. If a coordinate repeats, its pairing gives the same unordered records. This proves the Sidon property.

The word length is $u+v+1$, and the count of pairs $1\le u<v$ with $u+v+1\le n$ is $\lfloor(n-2)^2/4\rfloor$ for $n\ge2$. Thus $A(x)=\Theta((\log_{27}x)^2)$. For a prescribed base $b\ge2$, perform the construction in radix $B=b^\ell\ge27$. The canonical base-$b$ encoding begins with the fixed canonical expansion of $9$ and then uses length-$\ell$ blocks for subsequent radix-$B$ digits. Finite control can decode each block and execute the same counter action at its end, preserving deterministic one-turn recognition and quadratic growth.
