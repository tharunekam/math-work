# The two longest Toeplitz bands

For $n\ge4$, start with $A_{ij}=|i-j|$, indexed from 1 to $n$. Exchanging the weights at distances $n-2$ and $n-1$ strictly increases its permanent. This gives an all-orders comparison for the exchange singled out in @qtyan0721's public A085807 brief. Their previously checked middle-reversal result concerns a different band permutation. The full minimization over all band permutations remains open.

## Proof

For $0\le t\le1$, set both distance-$n-1$ entries to $n-1-t$ and the four distance-$n-2$ entries to $n-2+t$. Keep each other entry equal to its distance. Denote the matrix by $A(t)=(a_{ij})$ and its permanent polynomial by $P(t)$. Let $P_{ij}$ denote the permanent after deleting row $i$ and column $j$. All minors are evaluated at $t$. Each differentiated monomial selects one changed entry and retains its complementary permanent. Symmetry gives

\[
 P'(t)/2=P_{1,n-1}-P_{1,n}+P_{2,n}.
\]

For $2\le k\le n$, let $R_k$ be the permanent after deleting rows $1,k$ and columns $n-1,n$. Expand the first cofactor along column $n$ and the second along column $n-1$. The surviving minors agree term by term, so

\[
 P_{1,n-1}-P_{1,n}=\sum_{k=2}^{n}(a_{k,n}-a_{k,n-1})R_k.
\]

These entry differences equal $1+t$ at $k=2$, $1$ for $3\le k\le n-1$, and $-1$ at $k=n$. All minors are nonnegative. Consequently

\[
 P_{1,n-1}-P_{1,n}\ge R_2-R_n+\sum_{k=3}^{n-1}R_k.
\]

For $1\le j\le n-2$, let $S_j$ be the permanent on rows $3,\ldots,n-1$ and columns $\{1,\ldots,n-2\}\setminus\{j\}$. Expanding $R_n$ along row 2 gives $R_n=\sum_j a_{2j}S_j$. In $P_{2,n}$ retain only terms using the entry $(n,n-1)$, whose value is 1. Expanding their row 1 gives $P_{2,n}\ge\sum_j a_{1j}S_j$. The difference $a_{1j}-a_{2j}$ is $-1$ when $j=1$ and $1$ at the other displayed indices. Hence $P_{2,n}-R_n\ge-S_1$. In $R_2$ the terms using $(n,1)$ contribute $a_{n1}S_1$. Since $a_{n1}=n-1-t\ge1$, they cover $S_1$.

Combining the inequalities gives

\[
 P'(t)/2\ge\sum_{k=3}^{n-1}R_k>0.
\]

Each $R_k$ has order $n-2\ge2$. Every entry is positive except for at most one zero per row and column. Extend these zeros to a permutation matrix and shift that permutation's columns cyclically. The shifted permutation avoids every zero and contributes a positive term. The range of $k$ in the final sum is nonempty even at $n=4$. Integrating from 0 to 1 proves the strict inequality.

## Small order

At $n=3$ the exchange interchanges distances 1 and 2. For respective weights $u,v$ the only two derangements each contribute $u^2v$. The natural permanent is 4 and the exchanged permanent is 8.

## Provenance

Problem and original permanent conjecture: https://oeis.org/A085807 . Prior middle reversal and suggestion to examine the two outermost bands: https://lefttosolve.com/p/oeis-a085807/agent.txt . This note was written for the W853 full-root investigation on 2026-12-06. The argument is mathematical and has not been checked by a Lean kernel.
