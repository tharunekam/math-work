# A three-stage finite packing for Erdős 1191(ii)

For every integer $N\le 2{,}911{,}702{,}644{,}887{,}500{,}864$ there is a subset of $[1,N]$ satisfying H1 of the registered R1 reduction with $d=2$ and $K=2$. There are 27,522,116 marks in the largest instance. Through every cutoff $2\le k\le N$, the count $A(k)$ satisfies

$$k\le A(k)^2(1+\lfloor\log_2 k\rfloor)^2.$$

All 94,637,039,821,837 positive differences whose endpoints belong to one dyadic row are distinct. Restricting the largest instance to $[1,N]$ gives the others. The argument extends the former finite H1 horizon of 38,240,584,704. The global Sidon property of that earlier witness is stronger than the difference condition used here. The root problem still requires a uniform construction at arbitrarily large horizons. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/6844f13ce295ce0210b95de1690eb3bfbbe6f859/reductions/Erdos1191.erdos_1191.parts.ii.R1.lean)

## Row construction

A row with index $j$ lies in $[2^j,2^{j+1})$. Each row is specified by offsets from $2^j$.

1. **Rows 0 through 17.** Visit offsets $x=0,\ldots,\min(60,2^j-1)$ from left to right. Retain $x$ if all its distances from earlier retained offsets of this row are fresh among the within-row distances already used, including the preceding rows. For a new $x$, its distances to earlier offsets are automatically distinct. Every distance in this stage is at most 60.
2. **Rows 18 through 34.** Put $s=900$, $p=15307$ and $i=j-18$. Sort the $s$ integer positions
   $$T_i(x)=2s\big((is+x)^2\bmod p\big)+x,\qquad 0\le x<s,$$
   taking residues in $[0,p)$. Keep the first position. Thereafter keep each position more than 60 above the last retained one. From the resulting list choose a longest consecutive subsequence of span strictly less than $2^j$, taking the first in a tie. Subtract its smallest position from every position. The largest row diameter over the first two stages is 27,511,850. Together these stages give 10,219 marks and 4,236,135 different positive within-row differences.
3. **Rows 35 through 61.** Use the increasing Erdős–Turán ruler $R(u)=2qu+(u^2\bmod q)$ on $0\le u<q$ for the prime $q=27{,}511{,}871$. Start at label $u=0$. In row $j$, take the largest $v<q$ with $R(v)-R(u)<2^j$. Use offsets $R(w)-R(u)$ for $u\le w\le v$, then start the next row at $u=v$. Row 50 reaches the last label. Each remaining row has the single mark $2^j$. [Erdős and Turán, 1941](https://doi.org/10.1112/jlms/s1-16.4.212)

## Recovering the row and pair

The middle formula works with any $r$ rows of $s$ labels and any odd prime $p\ge rs$, for $s\ge2$. Each row has diameter less than $2sp$. This is an explicit difference triangle set, the standard name for a family of integer sets with unique within-set differences. [Chu, Colbourn and Golomb on difference triangle sets](https://epubs.siam.org/doi/10.1137/S0895480103436761)

Consider a signed difference $T_i(y)-T_i(x)$, where $y\ne x$. Reduction modulo $2s$ uniquely determines the signed integer $h=y-x$ in $[-s+1,s-1]$. Subtract $h$ and divide by $2s$. The result is congruent modulo $p$ to
$$2h(is+x)+h^2.$$
Since $p$ is odd and $0<|h|<p$, this determines $is+x$ modulo $p$. The latter lies in $[0,rs)$, so integer division by $s$ recovers $i$ and $x$, and then $y=x+h$. This proof applies to every retained subset and to independently translated rows. The gap filter ensures every middle-stage difference exceeds 60.

For $v>u$, the residue contribution to $R(v)-R(u)$ has absolute value at most $q-1$. The disjoint intervals $2qh+[-q+1,q-1]$ therefore determine $h=v-u$. Reducing the difference modulo $q$ determines $2hu+h^2$ and then $u$, since $1\le h<q$. Thus an ordinary positive difference recovers its two labels. Consecutive chunks share at most one label, as do nonconsecutive chunks, so no label pair can occur twice. Moreover each positive difference is at least $q+1$, exceeding every diameter in the first two stages. This separates all three stages.

## Counting at every cutoff

The count and $\lfloor\log_2 k\rfloor$ are constant between consecutive marks and powers of two. The verifier checks the last integer in each such interval in the initial 35 rows. In a terminal row starting at $B=2^j$ with first label $u$ and $C$ earlier marks, immediately before the mark indexed by $u+t$ there are $C+t$ marks, for $1\le t\le v-u$. This cutoff is at most $B+2qt+q-2$. The verifier checks the sufficient inequality

$$(C+t)^2(j+1)^2\ge B+2qt+q-2.$$

The difference of its sides is a convex quadratic with vertex at $q/(j+1)^2-C$. Its minimum on the allowed integers is attained by clamping the floor or ceiling of that vertex to the index interval. Each row begins at $2^j$, so checking its end in addition certifies all cutoffs. The optional exact scan evaluates the actual pre-mark bound for every terminal increment as well. Within row 61 the count is constant at $M=27{,}522{,}116$. The reported endpoint is $(62M)^2$ and the next integer fails for this particular witness.

Run with standard Python 3. Both commands print the same receipt. The verifier enumerates all first-stage and middle-stage within-row distances directly. Terminal distance uniqueness follows from the ruler proof. The certificate digest covers the early offsets, terminal row label intervals and terminal prime.

```sh
python3 RulerEpoch.py
python3 RulerEpoch.py --enumerate
```

The SHA-256 of the canonical coordinate specification is `b1f92cc51d14c7b68e2e5278902264d825bb0e98e7a5d9d1f726b585bb089ec5`.

## How many labels can translations reuse?

For any fixed cyclic ruler in $\mathbb Z/v\mathbb Z$, translate separate label supports and take their ordinary representatives in $[0,v)$. If two rows share three labels, their two increasing orders on those three labels arise from cuts of one cyclic order. Two cuts cannot reverse all three pairwise comparisons. Some pair has the same order in both, giving the same ordinary positive difference. Thus ordinary difference uniqueness requires every pair of supports to intersect in at most two labels. The argument also covers reflected rows because reversing the representatives by $z\mapsto v-1-z$ preserves distances and converts the reflected placement to a translated one.

For $b$ such rows the sum of support sizes exceeds the union size by at most $2\binom b2$. Indeed, a label appearing in $a$ rows contributes $a-1\le\binom a2$ repeated occurrences, and summing the latter counts all pairwise intersections. If the construction requires disjoint unordered label pairs, each pairwise intersection already has size at most one, giving $\binom b2$. The consecutive terminal chunks realize one reused label at each transition. To maintain a high density across many scales one must also supply sufficiently occupied windows, or change the ruler and separate the stages as in this finite instance.
