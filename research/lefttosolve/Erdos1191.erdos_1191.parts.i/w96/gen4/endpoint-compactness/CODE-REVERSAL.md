# Endpoint codes and the bounded critical profile

This is a mathematical companion to [the reduction](reductions/Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.lean). It gives the reverse implication as well as the forward transport. The finite inequalities below have Lean source in the [endpoint suite](../peak-tradeoff/). The bounded-profile reduction and its transport have separate verification statuses. The universal scalar dichotomy remains open.

## Which arrays are endpoint codes?

Let $b:\mathbb N\to\mathbb N$. For each $i>0$ with $b_i>0$, form the cell $\{b_i,b_i+i\}$. The compatibility condition requires $b_{y-x}=x$ whenever $x<y$ are selected from any two cells. The cells are allowed to be the same. The entry $b_0$ is unused.

Take the union of all cells and subtract one from every mark, obtaining $A$. If $b_i=x+1$, the cell at $i$ contains $x+1$ and $x+i+1$, so $x,x+i\in A$. Conversely, if $x,x+i\in A$ and $i>0$, apply compatibility to the two cells that contain $x+1,x+i+1$. Thus
\[
 b_i=x+1\quad\Longleftrightarrow\quad x,x+i\in A.
\]
Every positive gap in $A$ has just one lower endpoint. Hence $A$ is Sidon, including the double-sum cases. Conversely every Sidon ruler defines a compatible array by assigning one plus the lower endpoint of each represented positive gap and zero to every missing gap. Empty and singleton rulers give the same zero array.

Define
\[
 S(N)=\sum_{i=1}^N \left\lfloor\sqrt{\left\lfloor N/b_i\right\rfloor}\right\rfloor,
 \qquad N/0=0.
\]
In the recovered ruler this is exactly the sum of $\lfloor\sqrt{N/(x+1)}\rfloor$ over pairs $x<y$ with $y-x\le N$. Terms with $x\ge N$ vanish, even if the ruler is infinite.

## A linear endpoint mean forces a regular counting profile

Write $c_j=|A\cap[0,2^j]|$. Suppose that $N\le mS(N)$ and $S(N)\le BN$ for every sufficiently large integer $N$. In particular $m,B\ge1$.

The finite Sidon energy inequality in `W96PeakEndpointUpper.weighted_square` gives
\[
 S(4^n)^2\le1042(n+1)4^n c_{2n+1}^2.
\]
Taking $n=\lfloor(j-1)/2\rfloor$ gives $2\cdot4^n\le2^j\le4\cdot4^n$ and $n+1\le j$. The lower endpoint bound at $4^n$ yields, at every sufficiently large $j$,
\[
 2^j\le d j c_j^2,\qquad d=4168m^2.
\]

Here is the converse use of the layers in `W96PeakEndpointLower.weighted_dyadic_lower`. Fix large $k$, put $P=2^{16k}$, $N=16P$, $M=c_{16k}$, and, for $0\le i<k$, let $u=2k-i$ and
\[
 f_i=2^{6k+i}c_{2u},\qquad Z=\sum_{i<k}f_i .
\]
Since $2u\le4k$, the bound just obtained at $2u$ implies
\[
 P=2^{12k+2i}2^{2u}\le4dk f_i^2.
\]
Choose $i$ minimizing $f_i$. Multiplying by $k^2$ and using $k f_i\le Z$ gives $kP\le4d Z^2$.

The same finite layer estimate gives $MZ\le2S(N)$. For completeness, the powers $2^{6k+i}$ assigned to an eligible lower mark $x\le2^{2u}$ sum to at most its weight at $N$: each eligible power is at most half that weight and the powers double. All such $x$ lie below $2^{4k}$. The lower profile also gives $2c_{4k}\le M$ for large $k$, since otherwise $M\le2(2^{4k}+1)$ would contradict $2^{16k}\le16dkM^2$. Thus at least $M/2$ marks up through $N$ are above $2^{4k}$. Pairing them with the eligible lower marks proves the claimed bound. The upper mean now gives
\[
 kPM^2\le4d(MZ)^2\le16dB^2N^2,
 \qquad k c_{16k}^2\le4096dB^2 2^{16k}.
\]
For any large $j$ choose $k=\lceil j/16\rceil$. As $16k-j\le15$ and $c_j\le c_{16k}$,
\[
 j c_j^2\le 2^{31} d B^2 2^j.
\]

If $0\in A$, delete it. For large $j$ the first bound implies $c_j\ge2$, so the new count is at least $c_j/2$ and the upper bound is preserved. Increasing the lower-profile parameter to $8d$ gives the strict lower inequality used in the reduction. Truncating this single positive-integer ruler at each requested dyadic horizon gives a counterexample to the finite parent if the array dichotomy fails.

## The other direction and dependencies

If the finite parent fails, @Narden91's ultrafilter compactness lemma gives a single positive Sidon set with uniform lower and upper critical counting bounds. The accepted parent of @PetrouilFan uses the set-cardinality version. The layers of `W96PeakEndpointLower.weighted_eventual_lower` give an eventual linear lower bound for $S$. For an eventual upper counting bound $jc_j^2\le C2^j$, the finite square-energy inequality gives $S(4^n)^2\le2084 C(4^n)^2$. Monotonicity and a power of four between $N$ and $4N$ give the eventual linear upper bound at all integer horizons. This yields a counterexample to the scalar dichotomy. The integer formulation has one unknown sequence, one compatibility test and a single endpoint average.

The square-root weighting of marks over finite intervals occurs in the classical Erdős block argument. The finite Sidon pair and one-interval estimates used by the present square-energy proof come from connoranderson's canonical R3.H2.R1, PR 18715, with its original count credit to Ronandt. The compactness lemma is from canonical R2.H1.R1, blob `1c49d0f85b0002720324a59ce8ba6dc5c8ed1eaf`. The reverse inequalities here use only the finite square bound and the lower-layer estimate. They require neither a density-transfer theorem for perfect rulers nor an asymptotic inversion.

## Finite check

Run `node check_codes.mjs`. The program enumerates every partial array whose recovered marks are contained in $[0,H]$ for $0\le H\le8$. It compares cross-cell consistency with an independent unordered-sum Sidon test and reconstructs every admitted code. In all it checks 409,113 arrays. At $H=8$, exactly 131 of 362,880 arrays are compatible, corresponding to 140 Sidon subsets after the empty and the nine singleton rulers are identified. These counts check the finite conventions at zero and at double sums. A second reader independently checked the layer constants, the half-population condition and the final dyadic interpolation.
