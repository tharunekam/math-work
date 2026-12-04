# The antidiagonal exponential factors of the matching cost

Let $C$ be the minimum size-$k$ matching cost of an $m\times n$ board with independent rate-one exponential entries, $1\le k\le\min(m,n)$, and let $Y=(mn/k)C$. For $1\le i\le k$ set
$$
 b_i=\frac{mn}{k(n-k+i)(m-i+1)}.
$$
There are independent standard exponentials $E_1,\dots,E_k$ and an independent nonnegative $R$ for which
$$
  Y\ \stackrel d=\ \sum_{i=1}^k b_i E_i+R,\qquad \mathbb P(R=0)=\frac1{k!}.
$$
For $k\ge2$, $R$ is a finite positive mixture of sums of at most $2k-3$ independent exponential holdings of scales in $[0,1]$. For $k=1$ the residual is zero. Transposing the board reverses the list of factors. Their unscaled means $1/[(n-k+i)(m-i+1)]$ form the entire antidiagonal of the Coppersmith–Sorkin expectation. The conclusion specifies a distributional decomposition and its residual.

**Positive deconvolution.** The previously derived death-queue representation uses horizon rate $\nu_i=m-i$ at stage $i$. With $h>0$ live particles the next waiting time contributes an independent exponential holding of normalized scale
$$
 a_{i,h}=\frac{mn}{k(n-k+i)}\frac{h}{\nu_i+h}.
$$
The next event is a particle death with probability $h/(\nu_i+h)$ or horizon expiry with probability $\nu_i/(\nu_i+h)$. If all particles die, zero population earns no further cost before the next birth. Each stage starts with a birth and contributes at least one holding. This queue transform and its holding scales occur in the preceding W08 research derivation, based on Wästlund's Theorem 8 and equation (41). The exact physical Lean bridge separately identifies the transform on its convergence disk.

Designate the final positive-population holding in each stage. Its scale $a\ge b_i=a_{i,1}>0$ because $h\mapsto h/(\nu_i+h)$ is nondecreasing. For $H_a(u)=(1-au)^{-1}$ one has
$$
 H_a(u)=H_{b_i}(u)\Big[ b_i/a+(1-b_i/a)H_a(u)\Big].
$$
Independently for all designated holdings conditional on the discrete trajectory, omit the holding with probability $b_i/a$ and otherwise keep a holding of the same scale. Retain all undesignated holdings. This constructs the residual mixture. The identity of Laplace transforms for $u\le0$ proves the distributional assertion. Row one always begins with a single particle, and its designated holding disappears. In the last row ending at $r=0,1$ survivors the designated holding also has population one and disappears. At $r\ge2$ the original list already has at most $2k-r\le2k-2$ holdings. Indeed there are $k-r$ deaths and at most $k$ positive-population horizon expiries, while an ending at zero has at most $k-1$ such expiries. These facts give the uniform $2k-3$ bound. Other erasures can only shorten the list.

**Exact residual-zero endpoints.** After the first $i$ stages, let $p_{i,r}$ be the probability of no retained holding and $r$ survivors. A zero residual means exactly one original holding in every stage and erasure of every designated holding: every positive residual exponential is nonzero almost surely. With $h$ particles at stage entry, an immediate horizon expiry followed by erasure has probability
$$
 \frac{\nu_i}{\nu_i+h}\frac{b_i}{a_{i,h}}
   =\frac{\nu_i}{h(\nu_i+1)} .
$$
A death can end a zero-residual stage only when $h=1$; it then has probability $1/(\nu_i+1)$ and the holding disappears with probability one. Consequently the only possible event sequence leading to $r$ survivors consists of $i-r$ stages ending in a single death followed by $r$ consecutive expiry stages. With $(m)_i=m(m-1)\cdots(m-i+1)$,
$$
 p_{i,0}=\frac1{(m)_i},\qquad
 p_{i,r}=\frac1{(m)_i}\binom{m-i+r-1}{r}\quad(1\le r\le i).
$$
For $m>i$ the hockey-stick identity gives $\sum_r p_{i,r}=\binom mi/(m)_i=1/i!$. For $m=i$ every positive endpoint has zero probability because the final horizon rate vanishes, and $p_{i,0}=1/i!$ directly. In particular the final atom is $1/k!$, independently of both board dimensions. As a second proof, the physical high-Laplace coefficient is $\lim_{s\to\infty}s^k\mathbb E e^{-sY}=(m)_k(n)_k(k/mn)^k/k!$. Multiplication by $\prod_i b_i$ gives the same atom.

**Length and zero-free consequences.** The high-Laplace coefficient is positive, so $k$ is the largest possible number of independent nondegenerate exponential summands in a decomposition with nonnegative residual. On a square board the physical transform has a pole of exact order $2k-1$ at $u=1$. For example the positive-probability trajectory with no deaths before the infinite terminal stage contributes $2k-1$ unit holdings and all trajectory coefficients are nonnegative. Exactly $b_1$ and $b_k$ equal one when $k\ge2$; their removal leaves a residual pole of exact order $2k-3$. Hence the residual length bound is best possible uniformly for finite positive mixtures of these exponential products. The [positive-path sector theorem](SHARP_POSITIVE_PATH_WEDGE.md) then gives a zero-free slit-plane wedge $|\arg(1-u)|<\pi/(2k-3)$, excluding $u=1$. For $k\ge3$ this includes $|u|<\sin(\pi/(2k-3))$, and at $k=2$ it includes the whole slit plane. Optimality of the length bound does not establish an optimal zero-free angle for actual matching boards.

The [exact rational check](check_antidiagonal_residual.py) compares the stage-by-stage split, every endpoint atom, and the final transform with the published recurrence on 124 boards and 496 rational inputs through rank eight. [Check output](ANTIDIAGONAL_RESIDUAL_CHECK.json). Earlier expectation and distribution work includes [Wästlund's underlying recurrence](https://arxiv.org/html/2602.07563v1), [Alm and Sorkin's finite-size distributions](https://research.ibm.com/publications/exact-expectations-and-distributions-for-the-random-assignment-problem), and [Wästlund's completion problem with a given zero matching](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/completing-a-k-1assignment/5924B9594A1E0C43FD369BC43A3541A9). The recovered W08 queue note is git blob 639c46761efbd90bbf7f20aa3e9a435fa5015125. No priority claim is made.
