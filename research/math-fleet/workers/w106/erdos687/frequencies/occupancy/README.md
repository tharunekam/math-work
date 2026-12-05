# Coprime counts in diagonal primorial windows

Let $P_X=\prod_{q\le X,\ q\text{ prime}}q$ and choose a start $b$ uniformly modulo $P_X$. Let $U_X(b)$ count the sites in $b+1,\dots,b+X$ that are coprime to $P_X$. The table gives the exact number of starts with $U_X=k$ for every integer $5\le X\le66$. It has 666 positive bins. Omitted bins have count zero. In particular the $k=0$ bin is the diagonal empty-window count used in the reduction for Erdős 687(iii). [Occupancy counts](diagonal-occupancy.csv)

The [continuation through 101](through101/README.md) supplies 743 more positive bins at 35 new integer cutoffs. All 152 interior threshold comparisons at the eight next prime insertions are strict. Its span formula evaluates prime-step changes of every binomial moment directly from the residues occupied by a subset of sites.

A consecutive interval minimizes this variance among every finite choice of equally many sites, for every positive modulus. At the 13-primorial, moving one site preserves the exact minimum variance and changes the number of empty starts from 28 to 26. [Window shapes, equality cases and counterexamples](SHAPE-VARIANCE.md)

## A prime step preserves the mean and increases the variance

For **every odd prime** $p$,
$$
\mathbb{E}U_p=\mathbb{E}U_{p-1},\qquad
\operatorname{Var}(U_p)>\operatorname{Var}(U_{p-1}).
$$
The two random variables use their respective uniform periods. Write $Q=P_{p-1}$. Their common mean is $(p-1)\varphi(Q)/Q$, since adjoining $p$ multiplies the old density by $(p-1)/p$ while the window length increases from $p-1$ to $p$.

For $1\le d<p$, the number of starts modulo $Q$ for which two sites at distance $d$ are both units is
$$
C_Q(d)=\prod_{q\mid Q}\big(q-2+\mathbf 1_{q\mid d}\big).
$$
Here and below the index $q$ in products denotes a prime. Each local factor counts shifts avoiding the two endpoints. In the new period the probability of both endpoints surviving is $(1-2/p)C_Q(d)/Q$. There are $p-d$ pairs at distance $d$ in the new window and $p-1-d$ in the old window. Subtract the old pair count from the new one and use $\operatorname{Var}U=2\mathbb E\binom U2+\mathbb EU-(\mathbb EU)^2$ and the equality of the means, to obtain
$$
\Delta_p=\operatorname{Var}(U_p)-\operatorname{Var}(U_{p-1})
=\frac{2}{pQ}\sum_{d=1}^{p-1}(2d-p)C_Q(d).
$$

The sign becomes explicit on expanding the product. For $e\mid Q$, put $w_e=\prod_{q\mid Q/e}(q-2)$ and $n_e=\lfloor(p-1)/e\rfloor$. Then $C_Q(d)=\sum_{e\mid Q,\ e\mid d}w_e$, and summing the arithmetic progression over multiples of $e$ gives
$$
\Delta_p=\frac{2}{pQ}\sum_{e\mid Q}w_e\,n_e\big(e(n_e+1)-p\big).
$$
Every positive coefficient has even $e$, because $2\mid Q$. Terms with $n_e=0$ vanish. For all other positive coefficients, $2\le e<p$ and $e\nmid p$, so the next multiple $e(n_e+1)$ is strictly larger than $p$. The coefficient of $e=2$ is positive, and its factor $e(n_e+1)-p$ is exactly one. This proves strict increase and gives finite bounds
$$
0<\frac{p-1}{pQ}\prod_{2<q<p}(q-2)
\ \le\ \Delta_p\ <\ \frac{2\varphi(Q)}{Q}.
$$
For the upper bound each factor $n_e(e(n_e+1)-p)$ with positive weight is less than $p$, and $\sum_{e\mid Q}w_e=\prod_{q\mid Q}(q-1)=\varphi(Q)$.

The variance over a full primorial period is a classical object. Hausman and Shapiro give an exact general formula for squarefree moduli. Above, counting pairs directly gives the sign and explicit bounds for the simultaneous change in window length and modulus. [Gorodetsky, *The variance of integers without small prime factors in short intervals*, Section 1.6.1](https://doi.org/10.1007/s00209-024-03601-w)

## What the finite counts show

| $X$ | Starts with zero units | Starts with one unit | Mean units | Variance |
| ---: | ---: | ---: | ---: | ---: |
| 59 | 167,585,515,279,120 | 10,121,162,568,354,810 | 7.893048 | 2.282310 |
| 60 | 97,132,225,770,944 | 6,331,731,295,976,100 | 8.026828 | 2.259508 |
| 61 | 9,704,853,445,283,506 | 559,506,427,960,336,710 | 8.026828 | 2.366931 |
| 66 | 1,380,730,395,512,752 | 101,732,600,497,448,760 | 8.684765 | 2.465134 |

The raw counts at 61 have a period 61 times as large as at 60. Dividing by the respective periods, the probability of an empty window rises from $5.05170734\times10^{-8}$ to $8.27435193\times10^{-8}$. It increases at every one of the 15 observed prime steps from 7 through 61. The universal variance statement follows from the proof above. The zero-bin comparison here is a finite observation.

There is an exact gap criterion for this last comparison. Let $S$ count starts on the *old* wheel $Q$ whose window of length $p$ has exactly one unit. Let $G$ count gaps of length at least $p$ in one full old period, and let $B$ be its number of empty length-$p$ windows. The old window shortened to $p-1$ has $B+G$ empty starts: each gap of length $g$ contributes $\max(g-h,0)$ empty starts at length $h$. At fixed length $p$, the new prime deletes a uniformly chosen site. Each old empty window yields $p$ new empty starts, and each old singleton yields exactly one. Consequently
$
\Pr(U_p=0)-\Pr(U_{p-1}=0)=\frac{S-pG}{pQ}.
$
At $p=61$ the old wheel has $S=5{,}054{,}138{,}128{,}714{,}290$ and $G=20{,}890{,}991{,}073{,}088$, so $S-61G=3{,}779{,}787{,}673{,}255{,}922>0$. About 52.08% of the new empty windows come from old singleton windows of length 61.

The [grouped R5 comparisons](../diagonal.csv) contain 97 rows with $X\le66$. The 87 earlier rows agree exactly. Of the ten additional rows, the strict inequality holds at $x=16,\ k=2,\ X=64$. There $P_x E_X(X)=101{,}996{,}806{,}579{,}932{,}023{,}760$ and $P_X=117{,}288{,}381{,}359{,}406{,}970{,}983{,}270$. It fails in the nine other new rows, including $x=32,\ X=64$. The eventual estimate needed for Erdős 687(iii) remains open.

## Reproducing the distribution

The [moment counter](moments.c) first fixes the three residues at $2,3,5$, leaving at most 18 sites in this range. For a subset $T$ of those sites the number of completions preserving all of $T$ is $\prod_{5<q\le X}(q-|\{t\bmod q:t\in T\}|)$. Summing over $|T|=j$ gives the binomial moment $M_j=\sum_k\binom kj A_k$, with $A_k$ the count of starts with $k$ units. Descending triangular subtraction recovers every $A_k$. All intermediate binomial counts fit in signed 128-bit integers since $P_{61}2^{18}<2^{95}$. GCC or Clang on a target with 128-bit integer support can compile the counter.

The [independent Python check](../through59/check.py) propagates nonnegative counts of surviving site sets under successive prime choices. Once $2q\ge X$, two surviving sites cannot share a residue modulo $q$ because they have the same parity and are less than $2q$ apart. A state of size $k$ therefore stays at $k$ in $q-k$ choices and falls to $k-1$ in $k$ choices. This computation checks every bin, both CRT moments, the exact prime-step variance formula, and the empty bin against the earlier full gap tables wherever they overlap.

A [third check](crosscheck.py) enumerates 39,945,420 cutoff-and-start pairs by direct gcd through $X=22$, checks translated-subset CRT counts through order three at every cutoff and order four at 59 and 61, and reconstructs the old-wheel distributions at all 15 prime steps.

Run these commands from this directory.

~~~sh
cc -std=c17 -O2 -Wall -Wextra -Werror -pedantic moments.c -o /tmp/w106-occupancy
/tmp/w106-occupancy | cmp - diagonal-occupancy.csv
python3 -I ../through59/check.py --occupancy diagonal-occupancy.csv
python3 -I crosscheck.py
python3 -I ../diagonal.py | cmp - ../diagonal.csv
~~~
