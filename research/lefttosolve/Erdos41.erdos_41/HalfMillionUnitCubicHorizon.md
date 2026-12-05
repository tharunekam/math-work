# A 500,000-rank finite obstruction with integer arithmetic

There is no strictly increasing nonnegative ordinary $B_3$ row $a_1,\ldots,a_{500000}$ with $a_i\le i^3$ for all $i$. The following certificate gives an integer lower bound strictly above its integer upper bound, using the rank block and discrepancy estimates of [PairWeightedCubicHorizon.md](PairWeightedCubicHorizon.md). It does not enumerate rows. The unrestricted root at arbitrary cubic multipliers is still open.

The complete replay is [verify_half_million_unit_horizon.js](verify_half_million_unit_horizon.js). Run it with Node.js and no packages. All numbers in the certificate are integers or explicit ratios of integers; no numerical integration, floating-point square roots or trained parameters enter the verification.

## Upper bound with vertex charges

Write $n=500000$ and $h=2800^3$. Give every rank a nonnegative integer charge $\lambda_i$ and every ordered pair symmetric weight $v_{ij}$ with $2v_{ij}^2\le\lambda_i+\lambda_j$. Put $L=\sum_i\lambda_i$ and $L_{\max}=\max_i\lambda_i$. As in the companion proof, let $V$ be the weighted pair sums smeared uniformly to their right over a real interval of length $h$, $H=\int V^2$, and $K_h(d)=(1-|d|/h)_+/h$.

At discrepancy $d$ other than zero or an old single difference, all quadruples are primitive (no value occurs on both sides), and their total coefficient is at most $2L$. If $d=a_i-a_j\ne0$, the ordered old pair $(i,j)$ is unique. Every nontrivial pair row of this discrepancy is obtained from $\{a_i,z\},\{a_j,z\}$ with one common $z$: append the opposite old endpoint to each side and use ordinary triple uniqueness. Its total coefficient is thus at most
\[
           4\sum_t v_{it}v_{jt}\le 2L+n(\lambda_i+\lambda_j).
\]
At discrepancy zero, equal pair sums give identical unordered pairs and the total coefficient is at most $2\sum_{i,j}v_{ij}^2\le2nL$. Consequently
\[
       H\le 2L+2nL/h +2n L_{\max}\!
                 \sum_{\substack{d\ne0\\d\ {\rm old\ difference}}} K_h(d).       \tag{1}
\]

Use $k=1764$ anchors from the initial segment. If $F(t)$ counts positive old differences at most the real number $t\ge0$, every such difference $x-y$ may be padded by any old anchor $z$ among the first $k$, except $y$. The integer $x-y+z$ belongs to $[1,t+k^3]$, and each output has at most two choices by uniqueness of the proper signed pair $\{x,z\}-y$. Thus $(k-1) F(t)\le2(t+k^3)$. Integrating for $0\le t\le h$ and including both signs gives
\[
           \sum_{d\ne0,\ {\rm old}} K_h(d)
                  \le \frac{2(h+2k^3)}{h(k-1)}.
\]
This yields an explicit rational upper bound $H\le U_{\rm num}/U_{\rm den}$ with $U_{\rm den}=h(k-1)$.

## Lower bound by a decreasing test

Partition the ranks into blocks by taking the next right endpoint to be the larger of its predecessor plus one and $\lfloor81r/80\rfloor$, truncating at $n$. A block with right endpoint $r$ and cardinality $c$ receives vertex charge
\[
        \left\lfloor 10^{16}\min\{1,\,5600(n-r)^4/(rn^4)\}\right\rfloor.
\]
Put $v_{ij}=\lfloor\sqrt{\lfloor(\lambda_i+\lambda_j)/2\rfloor}\rfloor$. The integer Newton square root in the verifier also checks the budget $2v_{ij}^2\le\lambda_i+\lambda_j$.

The physical bucket endpoints start at $h/16$ and then take successive ceilings of $81/80$ times the previous endpoint, through $2n^3+h$. For a pair of blocks with right endpoints $r,s$, split the smoothing interval into four intervals of equal length. On part $\ell$, $1\le\ell\le4$, the actual physical value is at most $r^3+s^3+\ell h/4$, by the assumed cubic deadlines. Assign its coefficient to the first bucket whose upper endpoint is at least that bound. Count both orders between different rank blocks; within one block of size $c$ there are $c^2$ ordered pairs. The resulting integer mass counts four times the lower-test weight.

Merge adjacent buckets whenever the left mass divided by its width is smaller than the right ratio. After finitely many merges the ratios $g_b=M_b/W_b$ are decreasing. Use the resulting step function $g$ on $[0,\max b]$, zero above. Since each assigned portion lies physically no later than its assigned bucket endpoint, $\int Vg\ge\frac14\sum_b M_b^2/W_b$. Also $\int g^2=\sum_b M_b^2/W_b$. Cauchy–Schwarz therefore gives
\[
                    16H\ \ge\ \sum_b\left\lfloor M_b^2/W_b\right\rfloor
                       = L_{16}.
\]
Only positivity and monotonicity of this test are needed. The search for a good test does not enter the mathematical inference.

## Fully discrete interpretation

All assertions above also hold on the integer lattice without an integral over real variables. Set $V(t)=h^{-1}\sum_{i,j}v_{ij}1_{\{1,\ldots,h\}}(t-a_i-a_j)$ for $t\in\mathbb Z$, and put $H=\sum_t V(t)^2$. Two integer translates of $\{1,\ldots,h\}$ overlap in exactly $(h-|d|)_+$ sites, yielding the same kernel. The sum over positive old gaps of $(h-d)_+$ equals $\sum_{r=0}^{h-1}F(r)$. The bound on $F(r)$ therefore gives the same stated upper bound, with a possible reduction from $h^2$ to $h(h-1)$ in the intermediate arithmetic.

Every bucket of integer endpoints $b_0<b_1$ consists of $b_0<t\le b_1$ and has exactly $b_1-b_0$ sites. The four smoothing subblocks each have exactly $h/4$ sites. Since the values being smeared are nonnegative, all target sites are positive and below the last endpoint. The exact finite Cauchy–Schwarz inequality applies to the two finite arrays $V(t)$ and $g(t)$. It gives the identical lower bound $16H\ge L_{16}$, with precisely the bucket widths and masses computed by the verifier.

## Exact replay

| Quantity | Value |
|---|---:|
| Number of rank blocks | 829 |
| Physical buckets before merging | 1533 |
| Final decreasing blocks | 435 |
| Smoothing width $h$ | 21952000000 |
| Total vertex charge $L$ | 192118336437995963085 |
| $L_{16}$ | 6460766799633574947387 |
| $U_{\rm num}$ | 15529427924349905094552328775000000 |
| $U_{\rm den}$ | 38701376000000 |

The verifier checks that the blocks account for exactly $n^2$ ordered pairs, that each physical assignment goes to its first eligible bucket, and that the final test is decreasing. It then checks $L_{16}U_{\rm den}>16U_{\rm num}$ by integer multiplication. The relative separation exceeds $6317$ parts per million. This contradicts (1) and the lower test simultaneously.

## A smaller certificate at 175,000 ranks

The same verifier now replays a second obstruction with $n=175000$. This improves the bound by sharpening the count of padded positive differences. In fact
\[
              (k-1)F(t)\le t+k^3+\binom{k}{3}.
\]
There are at most $t+k^3$ possible integer outputs $x-y+z$. A duplicate output must arise from swapping $x$ and $z$ while keeping $y$ fixed, by ordinary triple uniqueness. For both padded gaps to belong to the positive-gap list, $x>y$ and $z>y$; for both orientations to use one of the initial $k$ anchors, $x,z$ both belong to that initial prefix. A duplicate therefore determines three different vertices in the prefix with $y$ the smallest. This gives at most one excess copy per unordered three-subset, hence the displayed bound. Summation over the integer triangle and both signs now gives
\[
         G:=\sum_{d\ne0,\ {\rm old}}K_h(d)
              \le\frac{h+2k^3+2\binom{k}{3}}{h(k-1)} .
\]

For this certificate use the same rank-charge formula with 3000 in place of 5600, geometric grid $321/320$, $h=1236^3$, $k=740$, and twelve equal smoothing pieces. Accordingly $144H\ge L_{144}$ replaces the four-piece lower bound. With the refined $G$ contributing $2nL_{\max}G$ in (1), the verifier outputs
\[
\begin{aligned}
 L_{144}&=27331673557624624771394,\\
 U_{\rm num}&=264773524960047190940003220443968,\qquad
 U_{\rm den}=1395403637184 .
\end{aligned}
\]
There are 2525 rank blocks, 5874 physical buckets, and 1536 final decreasing blocks. The integer comparison $L_{144} U_{\rm den}>144 U_{\rm num}$ holds with a relative margin exceeding 297 parts per million. Thus no ordinary unit-cubic row can reach index 175000. The original 500000-rank certificate remains independently reproducible.
