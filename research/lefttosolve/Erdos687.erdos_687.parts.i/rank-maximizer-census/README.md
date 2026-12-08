# All maximizing prime supports when the primorial fails, through rank 43

Write $H(k)=\max_{\omega(n)=k}j(n)$ for the largest Jacobsthal gap at rank $k$. At ranks 36, 38 and 43, exactly **one squarefree modulus** achieves this maximum, even when arbitrarily large prime factors are allowed. At ranks 35, 41 and 42 the number is exactly **two**. Ranks 27 and 30 behave differently: some maximizing supports admit three independent arbitrary large primes.

The table below classifies all fourteen ranks up to 43 where $H(k)$ exceeds the primorial gap. The input consists of the 440 balanced residue vectors in Mario Ziller's published exhaustive computation. We extend these vectors to every maximizing residue assignment by reversing his Proposition 2.7. Two implementations, one recording owners of sites and one using unions of binary masks, produced identical sorted SHA-256 digests of all 12,186 normalized phases and identical multiplicities for all 973 support patterns. [Ziller, *New computational results on a conjecture of Jacobsthal*, Proposition 2.7 and Table 2](https://arxiv.org/abs/1903.11973) · [Original numerical data](https://arxiv.org/src/1903.11973v2/anc/remainders_c.txt)

| Rank $k$ | $H(k)$ | Balanced phases in the source | All normalized phases | Support counts by number of free primes, starting at zero |
| ---: | ---: | ---: | ---: | :--- |
| 24 | 236 | 12 | 146 | 28, 8, 1 |
| 27 | 284 | 216 | 8,350 | 232, 89, 20, 2 |
| 30 | 332 | 48 | 2,708 | 165, 55, 11, 1 |
| 33 | 390 | 14 | 368 | 78, 13, 1 |
| 34 | 420 | 4 | 28 | 13, 1 |
| 35 | 438 | 8 | 8 | 2 |
| 36 | 462 | 2 | 2 | 1 |
| 37 | 482 | 4 | 34 | 16, 1 |
| 38 | 500 | 2 | 2 | 1 |
| 39 | 520 | 116 | 492 | 199, 11 |
| 40 | 544 | 4 | 38 | 18, 1 |
| 41 | 566 | 4 | 4 | 2 |
| 42 | 588 | 4 | 4 | 2 |
| 43 | 610 | 2 | 2 | 1 |

For each rank let $m=(H(k)-2)/2$. An individual support pattern specifies a fixed set $A$ of primes strictly below $m$ (including 2) and a number $d$ of distinct arbitrary primes at least $m$. Each choice of those $d$ primes gives a maximizing radical. The patterns are disjoint. Thus when the last column is $c_0,c_1,\ldots$, the number of maximizing squarefree moduli involving only primes through $z\ge m$ is exactly
$$
 \sum_{d\ge0}c_d\binom{\pi(z)-\pi(m-1)}d .
$$
Each pattern additionally records the number $a$ of normalized oriented phases. For each fixed choice of its $d$ large primes, the radical period contains exactly $a\,d!$ maximum-gap starts. For an arbitrary modulus having that radical the number in a period of the modulus is multiplied by $n/\operatorname{rad}(n)$. [All fixed prime sets, free-prime counts and multiplicities](support-patterns.json)

## The six finite families

Use the ordinary $k$th primorial as the starting support. Each line removes and adds the displayed primes; every other primorial prime stays in that support.

| Rank | Removed primes | Added primes | Gap starts per radical period |
| ---: | :--- | :--- | ---: |
| 35 | 107, 127, 137, 139 | 151, 157, 163, 173 | 4 |
| 35 | 107, 137, 139 | 151, 173, 193 | 4 |
| 36 | 127, 139, 149 | 163, 167, 173 | 2 |
| 38 | 113, 139, 163 | 191, 193, 199 | 2 |
| 41 | 73, 113, 157 | 197, 199, 211 | 2 |
| 41 | 73, 157, 173 | 197, 199, 211 | 2 |
| 42 | 137, 163, 173 | 193, 239, 269 | 2 |
| 42 | 149, 163, 173, 179 | 191, 193, 239, 269 | 2 |
| 43 | 179, 181, 191 | 199, 223, 227 | 2 |

For these ranks every row in every published balanced profile has at least two private sites. This short test already proves the completeness of the nine finite supports: a first reverse substitution requires a row with exactly one private site.

## Proof that the finite search describes all primes

Ziller's comparison of the odd and parity-reduced maxima yields $H(k)=2\Omega(k)+2>\Omega(k+1)+1$ at all selected ranks, including his bound on $\Omega(44)$ for $k=43$. Thus a maximizing modulus contains 2. If $a$ is the left endpoint of an oriented maximum gap, it is odd. The odd prime rows must cover all half-indices $i\in[1,m]$ by residues $-a/2\bmod p$. Conversely every such cover prescribes a unique $a$ modulo the radical by CRT with the parity condition; both endpoints are forced to be units by the global maximum bound. In particular, every odd row has a private site: otherwise it can be moved to $m+1$, giving an interval exceeding the global maximum.

A half-cover is balanced if every row above the $k$th prime $p_k$ covers at least two sites uniquely. In an unbalanced cover take a prime $q>p_k$ with a single private site $i$. There is a missing odd prime $s\le p_k$. Assign $s$ to $i$ and leave all other residues fixed. The replacement has only $i$ as a private site since all other sites were covered by unchanged rows. Repeating this substitution reduces the number of selected primes above $p_k$ until a balanced cover is reached. The published arrays include all of those covers in these ranks: the strict failure of the primorial ensures every balanced cover contains a prime above $p_k$.

To reverse the process, remove any currently selected prime $s\le p_k$ having exactly one private site $i$. Replace it by any unselected prime $q>p_k$ with class $i\bmod q$. The result remains a cover. For $p_k<q<m$ the program represents each prime separately. For $q\ge m$ its class through $i$ hits exactly that one site. Such a row is recorded only by the site it covers. Two of these rows occupy distinct sites because each has a private site. We can restore any $d$ distinct primes at least $m$ to the resulting $d$ marked sites in exactly $d!$ ways. Every unrestricted maximizing assignment is produced up to that relabeling, since reversing its balancing sequence yields one of our paths. Every produced state yields a true maximizing assignment since it covers all $m$ sites. The number of selected primes at most $p_k$ decreases in each reverse step, so the search terminates. Different states have different complete residue assignments after canonical relabeling.

## Consequences for the number of maximizing moduli below X

Write $A^\#=\prod_{p\in A}p$ for a fixed small support, and let $d_*$ be the largest $d$ in the relevant rank. If $d_*\ge1$, the number of maximizing squarefree moduli at most $X$ is asymptotic to
$$
 \frac{X(\log\log X)^{d_*-1}}{(d_*-1)!\log X}
 \sum_{(A,d_* )}\frac1{A^\#}.
$$
For all moduli, allowing arbitrary positive prime exponents, the same formula holds with $1/\varphi(A^\#)$ in place of $1/A^\#$. To prove this, apply Landau's fixed-order almost-prime formula to the distinct free primes. Removing a finite set of primes and allowing a free prime exponent greater than one change only the lower-order terms. For the latter, sum over the repeated prime power $w=p^a$, $a\ge2$. The terms $w\le\sqrt X$ are bounded by the corresponding fixed-order estimate with one fewer prime and the convergent sum of $1/w$. For $w>\sqrt X$, the trivial bound $X\sum_{w>\sqrt X}1/w=O(X^{7/8})$ follows from convergence at $3/4$. The one-prime base case follows from the prime number theorem. Finally sum over powers of the small primes, whose reciprocals have sum $1/\varphi(A^\#)$. The tail of the sum beyond $\sqrt X$ contributes $O(X^{3/4})$ by the finite-support Euler product at $1/2$. [E. M. Wright, *A simple proof of a theorem of Landau*](https://doi.org/10.1017/S0013091500021349)

When $d_*=0$, the squarefree count is the constant $c_0$ once $X$ exceeds all fixed radicals. Counting arbitrary prime powers gives instead the asymptotic
$$
 \frac{(\log X)^k}{k!}\sum_A\frac1{\prod_{p\in A}\log p}.
$$
For each listed support this counts positive exponent vectors in the simplex $\sum e_p\log p\le\log X$. Bounding the unit cubes of its lattice by two translated simplices differing in threshold by $\sum\log p$ gives the stated leading volume.

## Reproduction and scope

Run `python3 replay.py` to recover every normalized phase and compare its digest with [the receipts](census.json). To verify all 440 input profiles directly against the original arXiv file, run `python3 replay.py remainders_c.txt` after obtaining the linked version-2 numerical file. The code uses Python's standard library. The source extraction retains only the numerical rows for the fourteen selected ranks. The premise of complete **balanced** enumeration at ranks other than 24 is Ziller's published computation. The new unrestricted search and arithmetic counts start at that premise. Rank 24 additionally has an independent new enumeration of all balanced assignments using the one-way mandatory-support result of Hajdu and Saradha. [Independent rank-24 packet](https://github.com/tharunekam/math-work/pull/523)
