# Dyadic Sidon blocks through scale 118

There are 119 finite Sidon blocks $B_j\subseteq[2^j,2^{j+1})$, for $0\le j\le118$, of sizes $k_j=\lceil 2^{j/2}/(j+2)^2\rceil$, with pairwise disjoint sets of positive internal differences. The final block contains **40,031,996,687,738** points. The construction below gives a finite integer certificate and does not require listing the largest blocks. Run `python3 parity_horizon.py` beside `band_rulers.py` and `review_bands.py`. The certificate uses integer arithmetic and recursive Lucas primality checks. [Replay](parity_horizon.py)

Use the existing seed on scales 0–22. Its maximum span is 29. For the next three bands use disjoint consecutive index runs in the ruler $T_i=2qi+(i^2\bmod q)$ and give scale $j$ exactly $k_j$ indices. Translate the first selected mark to $2^j$ in every construction below. A span strictly less than $2^j$ puts the full block in its prescribed interval. The established ruler argument gives unique positive differences within a band. Its minimum gap exceeds $q$, which exceeds every earlier span. [Ordinary ruler construction](band-rulers.md)

| Scales | Prime $q$ | Indices used | Maximum span through band |
|---|---:|---:|---:|
| 23–28 | 67 | 64 | 2,413 |
| 29–41 | 3,067 | 3,065 | 4,918,589 |
| 42–69 | 17,737,747 | 17,737,707 | 170,980,483,058,100 |

## One ruler for scales 70–118

Let $W=170980483058100$, $p=170980501294949$, $h=(p-1)/2$, $r_i=i^2\bmod p$ and $S_i=pi+r_i$ for $0\le i<p$. The $S_i$ increase strictly. Each selected block uses ranks from just one of the residue halves $[0,h]$ and $[h+1,p-1]$. Its low-digit differences therefore lie in $[-h,h]$.

Suppose two positive differences coincide. Write them as $p(a-b)+r_a-r_b$ and $p(u-v)+r_u-r_v$. The discrepancy of their low-digit differences is a multiple of $p$ of absolute value at most $2h=p-1$. Hence $a-b=u-v=\delta$ and $r_a-r_b=r_u-r_v$. Reducing modulo $p$ gives $\delta(a+b)\equiv\delta(u+v)$. Since $0<\delta<p$ and 2 is invertible, $a=u$ and $b=v$. This works even when the pairs lie in different halves. Unique positive differences imply the Sidon property inside each block. Disjoint index sets separate internal differences across blocks.

**Scales 70 and 71.** Use $0,\ldots,k_{70}-1$ and $p-k_{71},\ldots,p-1$, respectively. Both runs lie in the lower residue half since $(k_{70}-1)^2$ and $k_{71}^2$ are at most $h$. The exact spans are $p(k_{70}-1)+(k_{70}-1)^2$ and $p(k_{71}-1)+1-k_{71}^2$. The first run has adjacent gaps at least $p$. The second has adjacent gaps at least $p-2k_{71}+1>W$.

**Scales 72–94.** Starting at index $k_{70}$, reserve a separate window of $2k_j-1$ consecutive ranks for each scale. Choose $k_j$ ranks from its majority residue half. The replay checks that the windows fit before $p/4$ and before the terminal run, and that $p(2k_j-2)+h<2^j$. For consecutive selected ranks $i,i+1$, the unreduced residue increment $2i+1$ is at most $h$. A wrap modulo $p$ would cross from the upper to the lower half, so a pair in one half has gap at least $p$. For ranks differing by at least two, the gap is at least $2p-h>W$.

**Scales 95–118.** The full span of any single-half selection is at most $p(p-1)+h<2^{95}$. Split all ranks into four bins by index parity and residue half. Each bin contains at least $(p-1)/4$ ranks. Indeed, $p\equiv1\pmod4$, hence the nonzero squares are invariant under $z\mapsto-z$, with exactly one member of each such pair in each half. Each nonzero square has two roots $i,p-i$ of opposite parity. The extra root zero only increases a bin. Any distinct ranks in the same bin differ by at least two, giving gap greater than $W$.

Discard all earlier reserved ranks, including the unused members of the majority windows. At most 110,016,052,946 ranks are discarded from any bin. The resulting per-bin capacity bound is 42,635,109,270,791. Assign scales in decreasing order to a bin of smallest current load and take unused ranks there. The four resulting loads are 40,031,996,687,738, 34,175,289,077,999, 34,174,107,921,817, and 34,185,496,427,543. Every block is therefore available, all new positive gaps exceed $W$, and the common-ruler argument handles comparisons between any two new blocks.

This is a finite certificate for the dyadic block conditions. The raw union need not be Sidon because it can have mixed sums from different pairs of scales. Lean kernel verification of this 119-scale construction remains open.
