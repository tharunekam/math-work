# Positive natural density of the A382837 inequality

Let $\chi(n)$ be the alternating sum of the positive divisors of $n$, beginning with $+n$ in decreasing order. For $n>0$, put $A(n)=\chi(n)/n$, $P(n)=\varphi(n)/n$ and $D(n)=1-A(n)-P(n)$. Membership in A382837 is exactly $D(n)>0$. The proof shows that its frequency on $[1,N]$ converges, then gives a positive lower bound for the limit. [OEIS A382837](https://oeis.org/A382837) · [OEIS A071324](https://oeis.org/A071324)

## Periodic approximants with a mean error bound

Complementing divisors $d\mapsto n/d$ expresses $A(n)$ as an alternating sum of reciprocal divisors in increasing order. Cutting the sum off at $d\le Y$ gives $A_Y$ with $|A-A_Y|\le1/Y$. Put
$$
P_Y(n)=\prod_{\substack{p\mid n\\p\le Y}}(1-1/p),
\qquad T_Y(n)=\sum_{\substack{p\mid n\\p>Y}}1/p,
$$
where $p$ runs over primes. The totient product gives $0\le P_Y-P\le T_Y$. Frequencies of multiples of $p$ are at most $1/p$. Hence the mean of $T_Y$ is at most $\sum_{j>Y}j^{-2}\le1/Y$, by telescoping $1/(j-1)-1/j$.

The function $D_Y=1-A_Y-P_Y$ has period $Y!$. For $j=i+2$, take $Y=j^2$, $r_i=1/j$ and $B_i=\{|D_Y-t|\le2r_i\}$. The discrepancy event $H_i=\{|D-D_Y|\ge r_i\}$ has frequency at most $2r_i$ at every positive sample size. Write $d_i$ for the periodic density of $B_i$. Outside $H_i$, the true band $|D-t|<r_i$ lies in $B_i$, and $B_i$ lies in $|D-t|<3r_i$.

Lean declarations include `cutoff_error`, `totientCutoff_sub_ratio_bounds`, `weightedMean_primeTail_le`, `deficitCutoff_bad_freq_le`, `squareBad_freq_le`, `squareBand_inner`, `squareBand_outer` and `squareBand_tendsto`.

## Two alternatives in a residue class

Fix $\varepsilon>0$ and consider sufficiently large $i$ with $d_i\ge\varepsilon$. Choose two disjoint blocks of small primes so the frequency of missing either block is eventually below $\varepsilon/4$. The Euler product for prime avoidance, $1-u\le e^{-u}$ and divergence of the sum of prime reciprocals give such blocks. Write $R$ for their largest endpoint, and $S$ for the part of $n$ supported on primes at most $Y$, with their full exponents. Choose $C$ so that $4/C\le\varepsilon/4$. The mean of $\log S$ is at most $4\log Y$, so the frequency of $S>Y^C$ is at most $4/C$.

For $Y\ge R$, each remaining $S$ has two distinct prime divisors at most $R$. Both cutoff functions are constant on the exact valuation cell that fixes $S$. The finitely many retained cells inside $B_i$ have total density at least $\varepsilon/2$.

Put $U=Y^{C+1}$. Choose $V>U$ with reciprocal prime mass between $1/2$ and $1$ in $(U,V]$, and put $Z=128RV$. The first alternative excludes every prime divisor in $(Y,Z]$. The second specifies exactly one prime $p\in(U,V]$ of exponent one and excludes every other prime in $(Y,Z]$. Chinese remaindering gives relative densities $w_0=\prod_{Y<p\le Z}(1-1/p)$ and $w_0\sum_{U<p\le V}1/p$. Each is at least $w/2$, where
$$
w=\exp[-2(2(C+1)+1+128R)]>0
$$
is independent of $i$. The estimate uses $\sum_{Y<p\le Y^{C+1}}1/p\le2(C+1)$ and $\sum_{V<p\le128RV}1/p\le128R$.

The Lean constructions are `exists_two_blocks_small_avoidance`, `two_primes_of_blocks`, `smoothPart_bad_fraction_le`, `sum_deficitGoodMeans_ge`, `exists_shell_with_multiplier`, `tendsto_selectedShellAt_cell` and `half_weight_le_armWeightAt`.

## Removing mass from the center of the band

Let $q$ be the least prime divisor of a retained $S$ and choose another prime divisor $r\le R$. Alternation gives $A(S)\ge1-1/q$, while the totient product gives $P(S)\le(1-1/q)(1-1/r)$. Thus $A(S)-P(S)\ge1/(2R)$. For $p>S$, the divisors of $Sp$ occur in two ordered blocks, giving $|A(Sp)-A(S)|=A(S)/p$. Also $P(Sp)=P(S)-P(S)/p$. The triangle inequality gives $|D(Sp)-D(S)|\ge1/(2Rp)$.

Set $g=1/(2RV)$. Choose the empty alternative when $|D(S)-t|\ge g/2$. Otherwise every admissible $p$ in the single-prime alternative satisfies $|D(Sp)-t|\ge g/2$. The model integer, $S$ or $Sp$, has the same divisors as $n$ through $Z$. Its deficit differs from $D(n)$ by at most $2/Z+T_Z(n)$. Thus every selected integer satisfying $|D(n)-t|<g/4$ also satisfies $g/4\le2/Z+T_Z(n)$.

A selected cell $F$ of density $e$ has a period with all prime factors at most $Z$. The upper limit of the mean of $1_F T_Z$ is at most $e/Z$. To see this, truncate the sum at $L>Z$. For each prime $Z<p\le L$, Chinese remaindering gives density $e/p$ for the integers in $F$ divisible by $p$. The unconditional remainder is at most $1/L$. Sending $L$ to infinity gives the conditional bound. Markov's inequality now bounds the upper frequency of selected integers within $g/4$ of $t$ by
$$
e\,\frac{2/Z+1/Z}{g/4}=\frac{3e}{16}.
$$

Summing the finitely many eventual inequalities, with arbitrarily small individual slacks, gives an eventual upper bound of half the total selected density. The total selected density is at least $(w/2)(\varepsilon/2)$. Thus a fixed amount $c>0$, independent of $i$, is eventually present in $B_i\cap\{|D-t|\ge\delta_i\}$, with $\delta_i=g/4>0$.

These estimates appear in `twoPrimeCoefficient`, `twoPrimeDeficitGap`, `choose_deficit_arm`, `deficit_model_error`, `eventually_weightedMean_primeTail_le`, `eventually_freq_conditional_tail_bad_le`, `deficit_bad_fraction`, `eventually_selectedUnion_bad_le_half` and `removesMass_of_selected_family`.

## Finite descent and convergence

Suppose every sufficiently late band mean $d_i$ is at least a fixed $\varepsilon>0$. Apply the preceding removal at this $\varepsilon$. Choose $i$ late enough that $r_i<c/16$, and choose a sufficiently late $k$ with $r_k<c/16$ and $3r_k<\min(\delta_i,r_i)$. Every point of $B_k$ outside $H_k$ has $|D-t|<3r_k$. Outside $H_i$ it therefore lies in $B_i$ and below the separation $\delta_i$. The removed population of frequency at least $c$ is disjoint from these points. Counting at finite $N$ and passing to the two periodic density limits gives
$$
d_k-d_i\le2r_k+2r_i-c\le-c/2.
$$
The next cutoff can always be chosen beyond the same lower index. Iterating produces a negative periodic density after finitely many steps. Nonnegativity rules that out. Hence arbitrarily late band means are arbitrarily small. The inner band comparison and vanishing discrepancy frequencies now give a narrow true band around $t$ of arbitrarily small eventual frequency.

The strict threshold events $D>t$ and $D_Y>t$ can disagree only on a true level band or an approximation exception. Given a tolerance, choose the band and then the periodic approximation so that both frequencies are eventually small. The periodic threshold frequencies converge, so the true threshold frequencies are Cauchy in $\mathbb R$. Taking $t=0$ and using the integer membership equivalence gives existence of the density.

The corresponding declarations are `deficit_removesMass`, `smallAt_of_deficit_removal`, `threshold_error_le`, `density_of_periodicApproxInDensity`, `member_iff_deficit_pos` and `density_exists`.

## Positivity

For $8!\mid n$, the reciprocal-divisor cutoff at $8$ is $533/840$ and the totient cutoff is $8/35$. The alternating error bound $1/8$ yields $D(n)\ge1/84>0$. The periodic progression of multiples of $8!$ has density $1/40320$, giving the desired strict positivity. Ivan N. Ianakiev's earlier progression of multiples of $210$ yields the stronger bound $1/210$. [OEIS attribution](https://oeis.org/A382837/internal)

The Lean proof uses `deficit_factorial_eight_lower`, `density_lower_bound_of_tendsto` and `positive_density_exists`.
