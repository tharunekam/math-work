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
