# Dyadic Sidon blocks through scale 123

For every integer $0\le j\le123$, there are sets $B_j\subseteq[2^j,2^{j+1})\cap\mathbb N$ of size $k_j=\lceil 2^{j/2}/(j+2)^2\rceil$ such that every positive difference from a pair in a single block occurs just once among all the blocks. These 124 blocks contain **742,200,785,480,940** points. The largest block contains **208,701,085,205,325** points. [FiniteHorizon123.lean](FiniteHorizon123.lean) proves the full coded 124-band existence and cardinality statement in the pinned kernel. The unbounded block problem and Erdős 39 remain open. [50-module kernel receipt](finite-124-kernel.json)

For scales 0 through 71 use the greedy, ordinary-ruler and cyclic-ruler prefix described in [the scale-122 construction](arc-horizon.md). Its largest block diameter is at most $W=322,000,000,000,000$. The replay reconstructs the prefix sizes, span bounds and capacities.

## A parity check on rank differences

Let $p=775,000,000,000,019$, $M=2p$, $c=376,000,000,000,000$ and $F(i)=4i^2+i$. The replay proves $p$ prime by recursive Lucas certificates. The native Lean kernel independently certifies the same prime by a chain of large multiplicative orders. [Lean primality certificate](LiftedPrime.lean)

The integer replay’s witness at $p$ is 2, with $p-1=2\cdot13\cdot91,139\cdot327,057,487$.

A block uses an origin $u\pmod M$ and width $w\le c<p$. For $0\le i<M$ retain only digits $z_i=(F(i)-u)\bmod M<w$, and give rank $i$ the mark $ci+z_i$. The two ranks $i,i+p$ of a class modulo $p$ have polynomial residues separated by $p\pmod M$. At most one lift of a class lies in the chosen arc. Once a block selects a class, no later block uses that class. Translation of the whole block preserves its differences.

Marks increase with physical rank since $w\le c$. Each mark has parity $i-u\pmod2$. If two within-block differences are equal, their positive rank gaps $g,g'$ have the same parity, even when the two blocks use different origins. The corresponding low-digit increments each have magnitude at most $c-1$, so $|c(g-g')|\le2(c-1)<2c$. Hence $g=g'$. Reducing the equal differences modulo $p$ gives

$$
g\bigl(4(i+j)+1\bigr)\equiv g\bigl(4(a+b)+1\bigr)\pmod p
$$

for endpoint ranks $i>j$, $a>b$. The class of $g$ is nonzero because its endpoints have distinct classes. Invertibility of $4g$ and then of 2 gives $i\equiv a$ and $j\equiv b\pmod p$. Disjoint block class sets force the two pairs to belong to the same block. Its unique lifts then identify both endpoints. Each later block is Sidon, and all its positive differences are distinct from those in other later blocks.

Any pair separated by at least two physical ranks has gap at least $2c-(c-1)>W$. To avoid all prefix differences it suffices to exclude the consecutive pairs whose marks are at distance at most $W$.

## Four stationary windows

For a stationary run use $i=A+t$ and $u=F(A)\bmod M$, with $w=c$. In each row choose $K$ so $b=8A+1-2Kp$ is small. The eligible digits are $(4t^2+bt)\bmod M<c$.

| Scale | $K$ | $A$ | Range of $t$ | $b$ | Eligible ranks |
|---:|---:|---:|---|---:|---:|
| 72 | 4 | 775,000,000,000,019 | [−6,274,605, 6,274,605] | 1 | 12,549,211 |
| 73 | 1 | 193,750,000,000,005 | [−8,638,579, 8,638,579] | 3 | 17,277,159 |
| 74 | 2 | 387,500,000,000,009 | [−40,000,000, 10,000,000] | −3 | 25,270,444 |
| 75 | 3 | 581,250,000,000,014 | [−90,000,000, 10,000,000] | −1 | 37,231,699 |

The identity $(8t+b)^2=16(4t^2+bt)+b^2$ counts these ranks exactly using square-root intervals. The physical interval length bounds every span by $c(t_{\max}-t_{\min})+c-1<2^j$. On consecutive ranks the raw polynomial increment is $8t+b+4$ modulo $M$, of magnitude under 721,000,000. A different representative differs by $M$ and is outside the permitted low-digit increment range. Thus consecutive mark gaps exceed $W$. The four rank windows are disjoint modulo $p$.

## Short physical windows

For $76\le j\le98$, reserve fresh consecutive windows in increasing order starting at rank 6,274,606, each of length

$$
n_j=\left\lfloor(k_j-1)M/c\right\rfloor+1.
$$

Over all $M$ origins an individual rank appears exactly $c$ times. Some origin therefore supplies at least $\lceil n_jc/M\rceil\ge k_j$ ranks. The final exclusive endpoint is 833,894,346,545, below the next special window. All these ranks have $0<8i+5<M-(c-1)$. A negative representative of this increment is below $-(c-1)$, so adjacent eligible digits must increase. The corresponding mark gap exceeds $c>W$. Every short span is at most $c(n_j-1)+c-1<2^j$. The smallest surplus below $2^j-1$ is 5,528,153,621,914,323,419,136.

## Full windows and the bad-edge budget

For $99\le j\le123$, the entire physical span fits because $c(M-1)+c-1<2^{99}$. Process these scales in decreasing order. Given $v$ free classes modulo $p$, let

$$
d_0=c-W,\qquad w=\min(c,2v+d_0),\qquad n=(w-d_0)/2 .
$$

Both $d_0$ and $w$ are even. Over the $M$ origins, the $2v$ free lifts supply $2vw$ eligible rank occurrences. Each bad consecutive pair has digit decrement $d$ with $d_0\le d<w$. The congruence $8i+5\equiv-d\pmod{2p}$ forces $d$ odd and determines $i\pmod p$. There are at most two physical starts. For each, choosing the following digit in $[0,w-d)$ determines its origin uniquely. Consequently the total bad-edge count over all origins is at most

$$
2\sum_{\substack{d_0\le d<w\\d\ {\rm odd}}}(w-d)
=2(1+3+\cdots+(2n-1))=2n^2 .
$$

Deleting one endpoint per bad edge leaves an eligible subset with all gaps greater than $W$. Averaging gives at least $\lceil(vw-n^2)/p\rceil$ points in one such subset. Keep $k_j$ of them and remove only their classes from availability. Ties can be settled by taking the least admissible origin and then the lexicographically least admissible rank set.

Initially 774,797,628,489,712 classes remain. The least surplus above quota is **560,089,161,658** at scale 115. There $v=85,701,871,830,613$, $w=225,403,743,661,226$, and the guaranteed size is 15,448,660,534,354. After the allocation at scale 99, 32,799,248,006,395 classes remain. Translating each block's first mark to $2^j$ puts its last mark below $2^{j+1}$.

## One finite Sidon set

For each source point $x$ in the block at scale $j$, set
$$
E(x)=491x+123+(-1)^j j.
$$
The low digit lies in $[0,245]$. Thus $E$ is strictly increasing, and exactly $k_j$ images lie in the dilated interval $[491\cdot2^j,491\cdot2^{j+1})$. The single image set has **742,200,785,480,940** distinct positive integers. It is Sidon by the bounded assembly theorem at $J=123$. That theorem decodes equal pair sums into equal ordinary sums and equal unordered dyadic labels, then uses uniqueness of the within-block differences to recover the unordered pair of summands. Its hypotheses here follow from the joint finite construction. [Lean assembly theorem](BoundedSidonAssembly.lean)

The [exact-arithmetic replay](lifted_horizon.py) verifies the complete 124-scale schedule beside the existing prefix files. The capacity and construction arguments above establish the finite statement. The pinned kernel checks all 124 quotas, the unwrapped intervals, the 23 short-window inequalities, all 25 terminal capacities and their minimum slack. The kernel verifies every integer in each of the 32 stationary intervals and recovers both endpoints of any coincident pair in a disjoint class allocation. An injective code counts the bad adjacent pairs at terminal scales, and finite averaging constructs a list of exactly the required number of surviving vertices from the incidence totals. The 23 short windows satisfy the exact adjacent-gap and span requirements in Lean. The frequency lemma counts exactly the origins that admit each given residue. The kernel now joins these arguments to the complete 72-row prefix and proves the 124-band Sidon theorem. [End-to-end theorem](FiniteHorizon123.lean) · [Kernel receipt](finite-124-kernel.json) [Short-window geometry](TwoLiftSmallWindow.lean) · [Origin frequency](ArcOriginFrequency.lean) [Arithmetic proof](Arc123Arithmetic.lean) · [Endpoint uniqueness](TwoLiftAllocation.lean) · [Independent arithmetic review](lifted-independent-check.json)


The terminal selection theorem constructs the required number of actual physical ranks from any admissible free-class list meeting the numerical quota. It counts the eligible rank occurrences, removes one endpoint per bad edge at each origin, and selects a surviving list. Removing those ranks from the free inventory consumes exactly one class per rank. [Selection proof](TwoLiftFiniteSelection.lean) · [Inventory update](LiftedInventory.lean) · [Kernel receipt](two-lift-finite-selection-kernel.json)

All three primes in the earlier bands are also kernel-verified. At scales 42–71, deleting one endpoint for each forbidden difference already leaves enough marks in every row. The least spare supply is 1,117 marks at scale 42. [Prefix numbers](PrefixCyclicSimple.lean) · [Remaining formal obligations](prefix-proof-map.md)

The 25 terminal selections can be made in one sequence. From any duplicate-free inventory of 774,797,628,489,712 classes below the prime, Lean constructs one list of 25 blocks in the required order. Each block meets its exact quota and passes precisely its unused residue classes to its successor. Every positive mark gap exceeds the earlier diameter and is less than its scale bound. The final unused list has exactly 32,799,248,006,395 classes. [Terminal family theorem](TerminalChain.lean)

[TerminalFamily.lean](TerminalFamily.lean) exhibits a starting class inventory and one simultaneous 25-block terminal allocation. It proves that every rank consumes a class from that starting inventory, that different blocks use disjoint classes, and that every positive mark difference recovers the block and both physical ranks.

[LiftedRows.lean](LiftedRows.lean) gives one simultaneous family on every scale from 72 to 123. Every positive difference recovers its scale and both endpoints. The [retirement proof](InitialLiftInventory.lean) removes precisely the earlier rows’ residue classes before any terminal allocation. [Kernel receipt](lifted-rows-kernel.json)
