# One-new-row exchange and ghost nesting by switching column assignments

A row below can be an ordinary vertex or a private clone for one ghost edge. A ghost clone assigned to its allowed column represents exactly that ghost edge. For an ordinary mathematical matching problem with a finite feasible comparison cost, forbidden clone-column pairs may be given a cost greater than that comparison cost. No smaller or equally good solution can then use a forbidden pair when all other costs are nonnegative. The following argument gives the weaker, sufficient exchange used by the [finite ghost-volume proof](ghost-volume-bridge.md).

## Switching a block of full column assignments

Let $r,s:I\hookrightarrow A$ be two injections assigning rows to the same finite set of columns. Define $f(c)=d$ when $s(c)=r(d)$ for an old column $d$, which is unique. If no such $d$ exists put $f(c)=c$. Declare $c\sim d$ when $f^u(c)=f^v(d)$ for some nonnegative integers $u,v$. This is an equivalence relation: in composing two such witnesses, iterate each equality enough further times to align the middle column's powers. If $s(c)$ is unused by $r$, the point $c$ is fixed by $f$. Consequently two columns in the same class that both introduce previously unused rows must coincide.

For one equivalence class $B$, define $r_B$ to use $s$ on $B$ and $r$ elsewhere. This is injective. A collision between the two choices would have the form $s(c)=r(d)$, in which case $f(c)=d$ and both columns lie in the same class. Similarly $s_B$, which uses $r$ on $B$ and $s$ elsewhere, is injective. Every row in both original supports is used by both new assignments: write it as $r(d)=s(c)$ and apply the same class property. At most one row used by $r_B$ is absent from $r$, because any such row comes from a fixed point in $B$. Both supports have cardinality $|I|$, so at most one row used by $r$ can be absent from $r_B$.

For any real cell costs, the change from $r$ to $s$ is the sum over all classes of the changes from $r$ to $r_B$. Thus if $s$ is cheaper, some class gives a strict improvement, preserves all common rows, and introduces at most one previously unused row. Moreover the total of the costs of $r_B$ and $s_B$ equals the total of the costs of $r$ and $s$ for every individual class, by adding the equality separately at each column.

## Returning to size-$k$ matchings

For two size-$k$ matchings on $n$ columns, add a public set of $n-k$ distinct zero-cost dummy rows and assign them bijectively to each matching's unused columns. Each augmented assignment covers every column. Both use every dummy, so every single-class switch still uses every dummy and has exactly $k$ real or ghost-clone rows. The strict improvement above therefore gives an actual size-$k$ improvement. This proves the needed one-new-row property on ordinary or clone-augmented boards, including improvements that only permute old rows. It does not require the false, stronger alternatives printed in Lemma 4.

## Comparing an old and new optimum

Let the old optimal size-$(k-1)$ matching forbid a column $b$, and the new optimal size-$k$ matching use the full board. Retain $n-k$ public dummy rows and add a private dummy row $p$. Complete the old matching using all public dummies and assign $p$ to $b$. Complete the new one using all public dummies and no $p$. The old feasible complete assignments thus use all public dummies and fix $p$ at $b$, while new ones use all public dummies and omit $p$. Assume the support of the old optimum among its real and ghost-clone rows is unique. Uniqueness of the matching itself is sufficient; arbitrary permutations of public dummy labels are allowed.

Take a class $B$ other than the class of $b$. The switch $r_B$ is old-feasible, since $p$ remains at $b$; the complementary switch $s_B$ is new-feasible, since the only occurrence of $p$ in $r$ lies outside $B$. Optimality of the two assignments and their conserved total cost imply that $r_B$ is an old optimum. It therefore retains every old real or ghost-clone row. On the class containing $b$, the switch loses the private row $p$, since it never occurs in $s$. The one-row loss bound shows that it cannot also lose an old real or ghost-clone row.

If an old real row $r(c)$ were absent in $s$, switching the class of $c$ would lose that row: no other old column has it and new values never do. Both cases above rule this out. Hence every old ordinary row and every old ghost clone participates in the new optimum. Since each ghost clone has only one permitted column, its ghost edge persists as well. This proves the nesting needed to identify exactly one new row or ghost edge at the larger optimum.

The proof is deterministic. Applying it after conditioning in the continuous-cost model additionally uses almost-sure uniqueness, the measurability of the revealed cost data, and the exponential-race law.
