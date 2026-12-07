# Right-edge run lengths and a dyadic test for genuine first-wrap corrections

Write $u_j(t)=x(t,t-j)$ for the actual singleton, and let $e_r$ be the first nonnegative site where $u_j(2^r)$ differs from $u_j(0)$. The existing kernel theorems give $1\le e_r\le2^{r+1}$, strict increase of the records, period $2^r$ on every site before $e_r$, and complementation of site $e_r$ after $2^r$ ticks.

Eric Rowland proved the edge-length identity below in *Local Nested Structure in Rule 30*, Complex Systems 16 (2006), 239–258. His reflected rule 86 puts the same right frontier on the left, and his time argument is our row number plus one. His sequence A094603 records the run lengths, and A094604 records their dyadic values. The Lean source gives an independent formalization. The application here uses the published lengths to test the specific growing first-wrap agreement. [Author PDF, pp. 3–4](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf) · [A094604](https://oeis.org/A094604).

## Exact edge run

At every time $t\ge0$, the solid black run starting at the rightmost occupied site has length exactly $e_{v_2(t+1)}$. The following inward site is white.

To see the local identity, use any positive $p$ and set $e=\mathrm{record}(p)$. At time $p$, the initial word is recovered through site $e-1$, and site $e$ differs. Site zero is always black. At a positive site $j$ whose predecessor $j-1$ is black, the moving-coordinate rule is $u_j(p)=1-u_j(p-1)$. Induction from site zero now gives $u_j(p-1)=1$ for $j<e$ and $u_e(p-1)=0$. Each of these first $e$ bits repeats with period $p$; the following white bit repeats with period $2p$ by the record toggle. Take $p=2^{v_2(t+1)}$, so $t=p-1+2pq$ for an integer $q\ge0$.

The natural frequency of edge runs of exact length $e_r$ is $2^{-r-1}$. Their mean across times $0\le t<N$ converges in the extended nonnegative reals to
$$
\frac12\sum_{r\ge0}\frac{e_r}{2^r}.
$$
Each fixed frequency follows by counting multiples. If the series converges, the contribution of indices $r\ge R$ is at most $\tfrac32\sum_{r\ge R}e_r/2^r$, since only $2^r\le N$ can occur and their counts are at most $N/2^{r+1}+1$. If it diverges, truncation at any fixed $R$ gives the lower bound.

## Finite arithmetic exclusions

Put $P_r=2^r$ and $H_r=\lfloor e_r/2\rfloor$. In the following count use $a_r=\min(H_r,P_r-1)$, so that a positive residue always lies below the modulus. Throughout the actual orbit $e_r\le2P_r$, hence replacing $H_r$ by $a_r$ changes the sum of normalized thresholds by at most $\sum_r2^{-r}$.

For phase $m\ge0$ let $h_r=(-m-1)\bmod P_r$, represented from zero to $P_r-1$. Whenever $1\le h_r\le a_r$, the odd-track cell numbered $h_r$ is black. In fact $m+h_r=P_r-1+qP_r$, and the odd front coordinate $2h_r-1<e_r$ lies in the repeated black prefix. At a true first-wrap agreement at half-size $m+1$, the actual odd track must be white at all sites through $m+1$. Thus once $m+1\ge H_R$, every rank $r\le R$ with the displayed positive residue rules out that agreement.

On a complete period $2^R$, choose $m$ uniformly and let $Z$ count the ranks $0\le r\le R$ with $1\le h_r\le a_r$. Its expectation is $S_R=\sum_{r\le R}a_r/2^r$. Conditioning on the low $r$ digits, the event at $s>r$ has probability differing from $a_s/2^s$ by at most $2^{r-s}$: the allowed integers in one residue class occur every $2^r$ positions. Hence
$$
\operatorname{Var}Z\le S_R+2\sum_{r<s}(a_r/2^r)2^{r-s}\le3S_R.
$$
Cauchy–Schwarz on $Z\mathbf1_{Z>0}$ gives $\Pr(Z=0)\le3/(3+S_R)$, including the zero-expectation case. $\Pr(Z=0)$ also admits an exponential upper bound. Partition consecutive ranks greedily into blocks of total unconditioned weight at least four, ending a block immediately upon crossing four. Its weight is at most five. Given any fixed earlier digits, the sum of the changes in the future probabilities over the block is at most $\sum_{j\ge1}2^{-j}=1$. Its conditional expectation is therefore at least three. After the fixed low digits are removed, each hit condition is again a consecutive interval in the remaining residue number. The same covariance bound therefore applies conditionally, so each complete block has conditional survival probability at most one half. There are at least $\lfloor S_R/5\rfloor$ such blocks. Their combined survival fraction is at most $2^{-\lfloor S_R/5\rfloor}$.

The genuine growing-horizon correction set therefore has upper natural density at most $3/(3+S_R)$ for every finite $R$. In particular **infinite mean length of the right-edge black run implies zero density of genuine first-wrap agreements**. The previously verified signed-prefix and absolute-error identities then give the mathematical equivalence of singleton balance and raw finite-ring diagonal balance under this condition. The ring balance and the actual mean length remain undetermined.

The published records through rank 57 contribute 2.7643531730 to the partial mean and 1.9578979015 to the clipped exclusion sum. These finite values give lower bounds. No tail estimate follows from them. Rowland describes roughly linear growth in his computed range; such growth, if proved asymptotically, would put this screen in its summable regime.

The divergence threshold is exact for this arithmetic screen considered by itself. If $\sum_ra_r/2^r<\infty$, choose $s$ large with $a_s<2^{s-1}$ and $3\sum_{r>s}a_r/2^r<1$. Fix the low $s$ bits of $h=-m-1$ so $h\equiv2^{s-1}\bmod 2^s$. All earlier positive-residue tests miss, including the one at $s$. For $r>s$, either $a_r<2^{s-1}$, giving no hit in this cylinder, or the conditional hit probability is at most $(2^s+a_r)/2^r\le3a_r/2^r$. The union bound leaves positive measure passing every test in this cylinder. Other cells can still rule out every one of these phases.

The JavaScript recurrence independently checks all 131,072 times through rank 17, all 192 single-rank marked residues, and every full-width phase. Of those phases 27,102 pass these prefix tests and eight pass the entire width-21 odd-track gate. These are finite counts. The pending Lean source states the edge and actual exclusion identities. The second-moment and converse arguments above are written mathematics.
