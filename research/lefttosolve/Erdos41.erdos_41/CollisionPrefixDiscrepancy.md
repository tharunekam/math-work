# A single B₃ selection with an error bound at every prefix

For a row of distinct integers let $e_n$ be its number of primitive collision supports on the first $n$ ranks, as in [LinearCollisionDensity.md](LinearCollisionDensity.md). The bounds below also hold for any ordered hypergraph with edge sizes $2,\dots,H$ in which an $(h-1)$-set extends to at most $B_h$ edges of size $h$. For integer triple collisions one may take $H=6$ and $B_h=6^h$.

Fix $p\in[0,1]$. For every choice of deterministic real cutoffs $L_n\ge1$, there is **one** independent rank set $T$ such that, simultaneously for all $n\ge1$,
$$
 |T\cap[1,n]|\ \ge\ pn-p^2e_n-
 \sqrt{nu_n/2}-
 \sqrt{H e_n L_n u_n/2}-
 \sum_{h=2}^H B_h\binom{\lfloor H e_n/L_n\rfloor}{h-1},
 \qquad u_n=\log(4n(n+1)).
$$
This includes finite rows, with the same constants for every prefix up to the length of the row. No bound on $e_n$ is required for the inequality.

Select the ranks independently with probability $p$. At prefix $n$ set aside every vertex of degree greater than $L_n$. There are at most $\lfloor H e_n/L_n\rfloor$ such vertices. Edges containing at most one remaining vertex are bounded by the final sum. For the other edges count the indicators that all their remaining vertices were selected. Call the sum $Y_n$. Its expectation is at most $p^2e_n$. Changing the selection of one remaining vertex $v$ changes $Y_n$ by at most $d_n(v)$, its degree in the prefix. The variables for set-aside vertices have zero effect. Hence the sum of squared bounded-difference constants is at most
$$
 \sum_{v\ {\rm remaining}}d_n(v)^2
 \ \le\ L_n\sum_v d_n(v)\ \le\ H e_n L_n .
$$
The one-sided bounded differences inequality makes the chance that $Y_n$ exceeds its expectation by more than the second square root at most $e^{-u_n}$. If the squared difference sum is zero, the variable is deterministic. The same inequality for the number of selected ranks gives the first square root with failure probability at most $e^{-u_n}$. The sum of both failure probabilities over **all** positive $n$ is at most $1/2$, since $\sum_{n\ge1}1/(n(n+1))=1$. With positive probability every estimate holds. Delete the maximum of every fully selected edge. Every deletion in a prefix comes from an edge of that prefix, proving the formula. For the concentration inequality, expose the independent variables in order. Each martingale difference has conditional range of length at most its coordinate oscillation. Hoeffding's lemma and exponential Markov give the one-sided bound $\exp(-2t^2/\sum c_i^2)$. [Bounded differences inequality, Stanford notes](https://web.stanford.edu/class/stats300b/Slides/06-concentration.pdf).

## Inexpensive prefixes in an otherwise unrestricted row

With $H\ge2$, choose
$$
 L_n=\max\{1,n^{(2H-3)/(2H-1)}u_n^{-1/(2H-1)}\}.
$$
For every fixed $C$, at **each** prefix with $e_n\le Cn$ the two degree-dependent errors are
$O_{C,H,B}\bigl(n^{(2H-2)/(2H-1)}u_n^{(H-1)/(2H-1)}\bigr)$.
Indeed $\lfloor He_n/L_n\rfloor=O_{C,H}(n^{2/(2H-1)}u_n^{1/(2H-1)})$, and squaring the second square root gives the same exponents as squaring the largest binomial term. The first square root obeys the same estimate. In particular for ordinary B₃ there is a single B₃ subsequence satisfying
$$
 |T\cap[1,n]|\ge pn-p^2e_n-O_C(n^{10/11}\log(2n)^{5/11})
 \quad\text{whenever }e_n\le Cn.
$$
The same $T$ works for every $C$, as $C$ did not enter the choice of the cutoffs. Thus linear cost at just a subsequence of ranks guarantees positive retained density **at those ranks** after choosing $p$ appropriately. On a uniformly inexpensive row the estimate holds at every rank. In the latter case it recovers the lower-density constant of the preceding note. At $p=1$ the deterministic inequality $|T\cap[1,n]|\ge n-e_n$ is sharper.

## A common computable rate if the exact conjecture holds

For an increasing row write $R_i=\max(a_i/i^3,e_i/i)$, with one-based ranks. The exact Erdős 41 statement is equivalent to the existence of a single nondecreasing computable integer function $g(i)\to\infty$ such that for **every** strictly increasing row of nonnegative integers
$$
 \limsup_{i\to\infty} R_i/g(i)=+\infty.
$$
Assuming the conjecture, finite compactness from the preceding note guarantees that for each $k\ge1$ some finite length admits no row satisfying both $a_i\le k^2 i^3$ and $e_i\le k^2 i$ at every prefix. Both predicates are decidable on finite bounded rows. Starting with $N_0=0$, search lengths above $N_{k-1}$ until one such $N_k$ is found. The search terminates under the stated assumption, and infeasibility is preserved by increasing the length. Set $g(i)=k$ on $N_{k-1}<i\le N_k$. To compute $g(i)$ it suffices to run the finite searches until a horizon covers $i$. Every row violates the $k^2$ budget at some $i\le N_k$. There $g(i)\le k$ and $R_i/g(i)>k$. Finitely many indices have bounded $R_i$, hence the violating indices escape to infinity. Conversely, a bounded-cubic ordinary B₃ sequence has $e_i=0$ and bounded $R_i$, contrary to the displayed property for every diverging $g$.

In particular, if the conjecture holds, every ordinary B₃ row satisfies $\limsup_i a_i/(i^3g(i))=\infty$ with the **same** computable $g$. The argument supplies a terminating algorithm conditional on the conjecture. Neither a proved runtime nor a proof that its searches terminate for every $k$ is presently available.

The probability bound and the rate equivalence are mathematical proofs. In the elementary grid version of the preceding note, pinned Lean 4.33.1 checks independence, every prefix's deletion bound, grid bracketing, and interpolation of the two finite count estimates in `LinearCollisionPruning.lean` and `LinearCollisionQuota.lean`. The existence of a selection with the concentration estimates is a separate formalization obligation.
