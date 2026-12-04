# Source audit of three possible fallback problems

Checked 2026-12-03 against original OEIS entries, the authors’ papers and the locally cached canonical index. The index lists a registered reduction for each problem. No live pull-request or ownership check was made for this review. No candidate computations were performed.

## A164734 — retire from the unsolved queue

For a fixed decimal string length $n$, apply descending-digit order minus ascending-digit order, padding the output to the same length. Let $a_n$ count unordered pairs of distinct strings exchanged by the map. Chai Wah Wu’s 2024 conjecture asks for the rational generating function and its coefficient recurrence

$$
a_n=a_{n-7}+a_{n-9}+a_{n-14}-a_{n-16}-a_{n-21}-a_{n-23}+a_{n-30}
\qquad(n>41).
$$

The November 2026 OEIS update by Yukihiro Kimura gives the simpler form

$$
\sum_{n\ge1}a_nx^n=x^5+\frac{x^{13}}{1-x^2}
+\frac{x^{16}}{(1-x^7)(1-x^9)(1-x^{14})}.
$$

Kimura identifies the three summands with the isolated five-digit pair, the family of lengths $13+2j$ for $j\ge0$, and the family of lengths $9u+7(p+r)$ for $u\ge1$, $p>r\ge0$. The OEIS entry states that this equals Wu’s original rational expression. Joseph Myers’s linked table gives $a_n$ for $1\le n\le140$. The classification addresses all lengths.

Mayne, Shapiro and Van Cott exhibit the three families in Theorem 1.2 and prove completeness for pairs with the same smallest digit in Theorem 1.5. Their introduction and conclusion explicitly report that **Stan Dolan proved completeness for every pair**. They cite Dolan’s *The classification of Kaprekar 2-cycles* as forthcoming. I verified their attribution in the primary PDF. I did not recover Dolan’s underlying manuscript. The result can be credited as reported, without claiming an independent verification of that manuscript. A formalization would still need a proof of the classification it uses.

The canonical index also lists `oeis-a164734.R1.H1` and `oeis-a164734.R1.H2` as proved. The adjacent OEIS entries cross-reference the map or related counts, including A151949, A164723, A164724, A164731, A164732, A164733, A164735 and A164736. The primary literature identifier is arXiv:2608.22564.

[OEIS A164734](https://oeis.org/A164734) · [Mayne, Shapiro and Van Cott, primary paper](https://arxiv.org/pdf/2608.22564)

## A342172 — open source question, expensive first unverified interval

For every $n\ge1$, the conjecture says **exactly one** unordered multiset of prime exponents attains maximum frequency among the positive integers in $[2^{n-1},2^n-1]$. The integer 1 has the empty signature. The OEIS sequence records the smallest integer having a most frequent signature, including a tie-breaking convention that keeps the sequence defined should uniqueness fail. The same entry asks separately whether every mode is squarefree.

Jon E. Schoenfield reports exhaustive counts through $n=34$. The modal signatures are empty at 1 bit, $(1)$ at 2, 3 and 5 bits, $(1,1)$ at 4 and 6 through 19 bits, and $(1,1,1)$ at 20 through 34 bits. The suggestion of a transition from three distinct primes to four around 60 bits comes from samples of parts of intervals. I found no subsequent primary proof, tied maximum or stronger exhaustive range in the targeted source searches.

The first unverified interval has $2^{34}=17{,}179{,}869{,}184$ integers. A disproof at any width needs two distinct signatures with equal counts and an upper bound on the count of every other signature. Equal counts of two nonmodal signatures would leave the question open. A046523 is the canonical-smallest-representative sequence for a prime signature. It is the OEIS cross-reference, with a different assertion. The cached canonical index lists one reduction and zero proved descendants for A342172.

[OEIS A342172](https://oeis.org/A342172) · [Signature representatives A046523](https://oeis.org/A046523)

## arXiv:2611.24563 — unrestricted Newton log-concavity remains open

In rank two, let $C_{k,d}$ be the coefficient of $t^k$ in
`∏_{i=0}^d (1 + t (i x + (d-i) y))`. Its coefficient of the Schur polynomial indexed by $(k-j,j)$ is $A_{k,j}(d)$, where $0\le j\le\lfloor k/2\rfloor$. Define the Newton coefficients by $A_{k,j}(d)=\sum_N B_{k,j,N}\binom dN$. Bérczi and Fehér’s Conjecture 3.3 in arXiv:2605.25271 is log-concavity of each resulting row in $N$, expressed by the inequality

$$
B_{k,j,N}^2\ge B_{k,j,N-1} B_{k,j,N+1}.
$$

Dong and Zhao’s Theorem 1.1 proves nonnegativity and gives exact positive support for $k\ge1$. The support consists of $k\le N\le2k$ when $j=0$, and $k-1\le N\le2k$ when $j\ge1$. Their separate ultra-log-concavity theorem concerns the Schur index. Shivam Patel’s MathDB 374934 argument concerns positivity, the original Conjecture 3.2. Neither statement resolves Conjecture 3.3.

Theorem 1.5 proves **every row with $j\le6$ or $k-2j\le9$**. These two regions cover all $k\le23$. Consequently the first row left by these inequalities is $k=24,j=7$, with potentially nonautomatic centers $24\le N\le47$. This identifies the complement of stated theorems. It gives no evidence of a violation. In Theorem 1.3 write $k=2n+\epsilon$, $j=n-m$. The paper proves a strictly stronger inequality throughout the row for $m\ge2, n\ge5(m+2)^2$, or for $n\ge10^{40}, 0<2m+\epsilon+1\le10^{-12}n$. It also proves terminal centers $2k-Q\le N\le2k-1$ for $Q\ge1, k\ge2^{38}(Q+1)$. The authors report supplementary exact checks for specific boundary estimates. I found no published global all-row finite-test cutoff beyond the explicit theorem coverage and no full resolution after their November 19 version.

The original conjecture is arXiv:2605.25271, Conjecture 3.3. The local canonical index has a reduction under `arxiv-2611.24563` and zero proved descendants. It has no separate statement path under the original paper’s identifier. Any later eligibility search should include both paper IDs, the problem title and the authors’ names.

[Bérczi and Fehér, original Conjecture 3.3](https://arxiv.org/pdf/2605.25271) · [Dong and Zhao, v2, Theorems 1.1, 1.3 and 1.5](https://arxiv.org/pdf/2611.24563v2) · [Patel’s positivity argument](https://mathdb.com/p/374934/rank-two-binomial-positivity-conjecture-for-schur-coefficien)

## Intake decision

Keep A327263 and A318988 ahead of these three for the next live eligibility check. A164734 has a credited mathematical resolution. A342172 would require a difficult modal count even to certify the first unverified interval. Rank-two Newton log-concavity has the clearest exact finite failure condition of this batch, but the extensive positive theorems leave no source-backed reason to expect an accessible counterexample.
