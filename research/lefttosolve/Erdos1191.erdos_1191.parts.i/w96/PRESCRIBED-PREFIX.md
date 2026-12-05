# Prescribing an arbitrary finite prefix at constant density cost

Let $F$ be a finite Sidon set of natural numbers and $S$ any infinite Sidon set. For every $\epsilon>0$ there is an infinite Sidon set $A$ whose first $|F|$ marks are exactly $F$ and whose counting function satisfies
$$
A(x)\ \ge\ S\big((x-C)/(3+\epsilon)\big)-C
$$
for some finite $C=C(F,S,\epsilon)$. In particular
$$
\liminf_{x\to\infty} A(x)\sqrt{\log x/x}
\ \ge\ (3+\epsilon)^{-1/2}
\liminf_{x\to\infty} S(x)\sqrt{\log x/x}.
$$

Consequently the assertion that *every* infinite Sidon set has zero critical lower limit is equivalent to the same assertion restricted to extensions of **any single prescribed finite Sidon prefix**. The coefficient and the point after which a quantitative bound holds can change. No such conclusion follows for a specified coefficient or a specified finite horizon.

## Placing the new sums

Take $B=\max(F\cup\{1\})$ and an integer $m$ with $m>2B+2$ and $6B/m\le\epsilon$. Set $K=3m+6B$ and $r=m+2B$. For $z=mi+j$, $0\le j<m$, put
$$
\phi(z)=Ki+r+j.
$$
This map is strictly increasing, satisfies $\phi(v)-\phi(u)\ge v-u$ for $v>u$, and has $\phi(z)\le (3+\epsilon)z+r$. If two image pairs have equal sums, their sums of low digits $j$ agree modulo $K$. Both low-digit sums are in $[0,2m-2]$ and $K>2m-2$. They are equal as integers, and the sums of high digits $i$ agree too. Thus $\phi$ maps every Sidon set to a Sidon set.

Delete an initial segment of $S$ so the remaining marks have no two points at distance at most $B$. This is possible since a Sidon set represents each of the integers $1,\dots,B$ as a positive difference at most once. Let $T$ be the image under $\phi$ of the surviving tail. Every element of $T$ exceeds $2B$, and two distinct members differ by more than $B$.

In $F\cup T$, old–old sums are smaller than sums involving any new mark. Equal mixed sums have equal new marks because two distinct new marks differ by more than any two old marks. The old summands then also agree. A mixed sum has residue in
$$
[r,r+m-1+B]=[m+2B,2m+3B-1]\pmod K.
$$
The residue of a new–new sum lies in the reduction of
$$
[2r,2r+2m-2]=[2m+4B,4m+4B-2].
$$
The part before the wrap starts above the mixed range. The part after the wrap ends at $m-2B-2<r$. Hence no mixed sum equals a new–new sum. Both summands may coincide in either of the same-type sums. This proves the Sidon property for $A=F\cup T$.

Only a fixed finite number of original marks have been deleted. All remaining $z\le(x-r)/(3+\epsilon)$ contribute a point of $A$ by $x$, which proves the counting inequality. For any fixed $t>0$ and shift $C$, $\sqrt{((x-C)/t)/\log((x-C)/t)}\,/\sqrt{x/\log x}\to t^{-1/2}$. This gives the liminf conclusion, also for counts which disregard the mark zero.

The construction supplies an equivalence for the full conjecture. Producing a positive critical lower limit or ruling it out still requires control at every sufficiently large scale.

## A topological consequence

Give infinite increasing Sidon sequences the topology whose basic open sets prescribe a finite initial segment. For integers $j,N\ge1$, the set of sequences having $A(n)/s(n)<1/j$ at some integer $n>\max(N,1)$ is open and dense. A finite prefix ending past $n$ decides that inequality. To obtain the inequality inside any prescribed prefix, choose $n$ so large that the fixed number of marks is less than $s(n)/j$, and place the next mark beyond $n$. This can be continued indefinitely by taking each new mark larger than twice the current maximum. Thus the sequences with zero critical lower limit are a countable intersection of open dense sets.

If even one counterexample has lower limit $L>0$, then for every $0<d<L/\sqrt{3}$ the sequences with lower limit at least $d$ are also dense. Given any basic open set, choose $\epsilon>0$ so that $L/\sqrt{3+\epsilon}>d$ and apply the prescribed-prefix construction to its defining marks. These positive-density sequences would form a subset of the meager complement of the zero-liminf sequences. Thus a generic zero-liminf statement in this topology holds regardless of the answer to the full conjecture.
