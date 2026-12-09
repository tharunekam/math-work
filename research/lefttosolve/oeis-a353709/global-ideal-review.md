# A353709: transfer from an admissible low residue to earlier terms

The greedy comparison gives a counting inequality for the exact low bits of earlier terms. It also shows why an argument using only the possible projected masks and their frequencies encounters an obstruction for three bits. The surjectivity question remains open in this analysis.

## A finite-prefix inequality

Fix a cutoff of $b$ low bits, and fix $0\le s<2^b$. Call a time $t\ge2$ free for $s$ if $s$ is bit-disjoint from both $a(t-1)$ and $a(t-2)$. For $N\ge2$, let $F_s(N)$ count the free times in $[2,N]$, and let $C_s(N)$ count indices $0\le i<N$ with $a(i)\equiv s\pmod{2^b}$. Take $H\ge b+1$ with $a(t)<2^H$ through $N$. For an integer $x$, write $w_b(x)$ for the number of its set bits at positions $j\ge b$. Then

$$
 \sum_{\substack{2\le t\le N\\ t\ {\rm free\ for}\ s}} w_b(a(t))
 \ \le\ 2^b(H-b)C_s(N).
$$

Indeed, take a free time $t$, put $x=a(t)$, and mark a set bit $j\ge b$ of $x$. Remove the low $b$ bits of $x$, erase bit $j$, and append $s$ as the low residue. The result is

$$
y=x-(x\bmod 2^b)-2^j+s<x.
$$

The retained high bits are disjoint from both predecessors because $x$ was eligible. The new low bits are disjoint from both because $t$ is free for $s$. The least-unused rule therefore forces $y$ to have appeared strictly before $t$. Its low residue is exactly $s$. From $y,j$ and $x\bmod 2^b$ one recovers $x$, hence its unique index $t$ by injectivity. This counts at most $2^b(H-b)$ preimages per earlier value $y$. Restricted to free times with one fixed low residue of $x$, the factor $2^b$ drops out. Replacing the low bits can introduce digits absent from $x$, so this comparison uses numerical priority beyond submask heredity.

There is a second comparison requiring no erased bit. If $s<z<2^b$, every free choice with $x\equiv z\pmod{2^b}$ sends injectively to the earlier value $x-z+s$. Thus the number of those choices through time $N$ is at most $C_s(N)$.

## Frequency consequence

The checked cubic bound allows $H=\max(b+1,\lceil\log_2(N^3+1)\rceil)$. The number of possible $x<2^H$ with $w_b(x)<H/32$ is at most

$$
2^b\,8^{H/32}(1+1/8)^H.
$$

For each such high-bit subset of size $k$, $8^{-k}\ge8^{-H/32}$, and the sum of these weights over all subsets of the high bits is at most $(1+1/8)^H$. For fixed $b$ the displayed bound is $o(N)$, since $3(3/32+\log_2(9/8))<1$. Injectivity makes this a bound on indices as well as values. On all remaining free times the marked-bit inequality gives

$$
C_s(N)\ \ge\ \frac{F_s(N)-o(N)}{32\,2^b}.
$$

Consequently, along any subsequence on which both normalized counts converge, a positive frequency of free times for $s$ implies a positive frequency of the exact residue $s$. The converse follows from disjointness at the time of every choice of that residue, up to two initial terms and the endpoints. In particular, a fixed one-bit residue is free at least a third of the time up to an endpoint error, since successive terms carrying its digit are at least three positions apart.

The same exchange gives a tail-dimension bound. Fix $B$ with $s<2^B$. Suppose every used supermask of $s$ has at most $d$ set digits in positions $j\ge B$. At an $s$-free time, the chosen value can then have at most $d+1$ digits in these positions. Otherwise erasing one such digit and replacing the bottom $B$ bits by $s$ gives an earlier used supermask with at least $d+1$ tail digits. Consequently

$$
F_s(N)\ \le\ 2^B \sum_{k=0}^{d+1}\binom{H-B}{k}
\ =\ O_{B,d}\bigl((1+\log N)^{d+1}\bigr)
$$

for $H=\max(B+1,\lceil\log_2(N^3+1)\rceil)$. In particular, finitely many used supermasks force $F_s(N)=O_s(1+\log N)$ by choosing $B$ above all their digits. Conversely each singleton $s$ has used supermasks with arbitrarily many digits above any prescribed cutoff, because the one-third free-frequency bound rules out every finite $d$.

## A three-bit obstruction

For three observed digits, consider the cyclic word

`0, 2, 5, 0, 2, 4, 0, 3, 4, 0, 1, 6, 0, 1`.

Every three consecutive masks, including triples that cross the end of the word, are pairwise bit-disjoint. Each proper submask of $7$ occurs with positive frequency. Every adjacent pair contains a nonzero mask, so $7$ is never free. In residue order $0,1,2,3,4,5,6,7$, the occurrence counts per period are $5,2,2,1,2,1,1,0$ and the free-time counts are $14,6,6,2,6,2,3,0$. These counts satisfy the frequency implication and the bound above. They also satisfy the sharper fixed-residue comparison for every $s<z$. For $s=0$ there are at most two occurrences of any fixed $z>0$; for a singleton $s$ there are at most two as well. For $s=3,z=4$, the one case where the crude total count could fail, just one of the two choices of $4$ is free for $3$. The other two-bit residues have at most one occurrence of each larger residue.

This is a word on projected residues. It makes no assertion about the observed prefix of A353709, any specific missing integer, or the existence of a full greedy trajectory realizing this word. It demonstrates that the strict transfer inequality, its positive-frequency consequence, pairwise spacing and a hereditary projected support can all hold for a missing face with three digits and no missing proper subface in the projection.

The comparison loses the predecessor context when it sends $x$ to the earlier $y$. A proof that requires the new residue to appear next to another prescribed residue cannot obtain that from this injection. Recovering such temporal information, or using competition between distinct high parts, remains the missing step.

## The same obstruction with exact priority within each row

A row denotes one fixed choice of all bits above the three projected positions. In the actual sequence, the choice within a selected row must be the smallest eligible low residue still unused in that row. Even this exact local rule is compatible with the projected cycle above if the choice between rows is left unspecified.

Number the 14 positions of the cyclic word from 0 through 13. Write $(k,i)$ for slot $i$ in period $k$. The following table assigns the slots to distinct abstract rows, with a new row of each type for every integer $k$. The entries for one row are in increasing chronological order.

| Row | Assigned slots | Low residues chosen |
|---|---|---|
| $A_k$ | $(k,0),(k+1,10),(k+2,5),(k+3,2)$ | $0,1,4,5$ |
| $B_k$ | $(k,3),(k+1,13),(k+3,1),(k+4,7)$ | $0,1,2,3$ |
| $C_k$ | $(k,6),(k+1,4),(k+2,8),(k+3,11)$ | $0,2,4,6$ |
| $D_k$ | $(k,9)$ | $0$ |
| $E_k$ | $(k,12)$ | $0$ |

Every slot occurs once. Successive uses of any one row are separated by at least three positions. For a nonzero slot, the sets of *smaller* residues disjoint from the preceding two low masks are, in order of slot number,

| Slot | Chosen residue | Eligible smaller residues |
|---:|---:|---|
| 1 | 2 | 0 |
| 2 | 5 | 0, 1, 4 |
| 4 | 2 | 0 |
| 5 | 4 | 0, 1 |
| 7 | 3 | 0, 1, 2 |
| 8 | 4 | 0 |
| 10 | 1 | 0 |
| 11 | 6 | 0, 2, 4 |
| 13 | 1 | 0 |

Each listed smaller residue occurred earlier in its assigned row. Each row starts at 0, and its used residues form a downset at every stage. This two-sided scheduling example therefore respects exact within-row minimality at every slot, while the all-three-bits residue is permanently unavailable. It leaves the order and bitwise compatibility of *different* row identifiers unspecified. In particular it does not establish a trajectory of the full numerical recurrence, with the prescribed seeds or otherwise.
