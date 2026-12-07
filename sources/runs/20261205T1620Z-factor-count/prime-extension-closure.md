# The complete one- and two-prime extension graph from 1

Under n=3m this is the component beginning at 3 of Bhattacharjee’s Theorem 1.7 and Table 9. The certificate below independently reproduces those edges. [References](../20261205T1626Z-classical-support/classical-Lehmer-comparison.md)

Call a positive integer $m$ a solution when $4\varphi(m)=3m+1$. An extension multiplies a solution by one or two distinct primes, each coprime to the parent, and gives another solution. Starting at 1 and allowing arbitrarily many extensions gives **exactly seven solutions and nine directed edges**. The two terminal vertices are 1,431,655,765 and 2,330,987,557,377,365.

| Parent $m$ | Primes for each one-prime extension | Primes for each two-prime extension |
|---:|---|---|
| 1 | 5 | (5, 17) |
| 5 | 17 | (17, 257) |
| 85 | 257 | (257, 65,537) and (353, 929) |
| 21,845 | 65,537 | None |
| 27,874,645 | 83,623,937 | None |
| 1,431,655,765 | None | None |
| 2,330,987,557,377,365 | None | None |

The branch through $85\cdot353\cdot929=27{,}874{,}645$ has exactly one further extension. The three edges that adjoin successive Fermat primes in pairs reach vertices also reachable by two single steps.

## Why each parent has a finite, exhaustive test

Fix a parent and put $A=4\varphi(m)=3m+1$. For a fresh prime $p$, totient multiplicativity turns the child equation into $A(p-1)=(A-1)p+1$. Thus its unique candidate is $p=A+1$.

For distinct fresh primes $p<q$, the child equation is $A(p-1)(q-1)=(A-1)pq+1$. Expanding gives the equivalence

$$
4\varphi(mpq)=3mpq+1
\quad\Longleftrightarrow\quad
(p-A)(q-A)=A^2-A+1=:K.
$$

The two factors on the right have the same sign. If both were negative, their product would be at most $(A-2)^2<K$, since $p,q\ge2$ and $A\ge4$. Every candidate therefore has $p=A+u,\ q=A+v$, where $u<v$ are positive integers and $uv=K$. Conversely every such divisor pair that gives two primes gives a child. Freshness follows from $p,q>A>m$. Also $(A-1)^2<K<A^2$, so there is no square divisor pair to consider.

| Parent $m$ | $A$ | Complete factorization of $K$ | Unordered divisor pairs |
|---:|---:|---|---:|
| 1 | 4 | 13 | 1 |
| 5 | 16 | 241 | 1 |
| 85 | 256 | $97\cdot673$ | 2 |
| 21,845 | 65,536 | $193\cdot22{,}253{,}377$ | 2 |
| 27,874,645 | 83,623,936 | $67\cdot180{,}097\cdot579{,}535{,}339$ | 4 |
| 1,431,655,765 | 4,294,967,296 | $18{,}446{,}744{,}069{,}414{,}584{,}321$ (prime) | 1 |
| 2,330,987,557,377,365 | 6,992,962,672,132,096 | $13\cdot37\cdot109\cdot30{,}802{,}180{,}789\cdot30{,}280{,}941{,}915{,}943{,}441$ | 16 |

## Integer certificate

Run `python3 -I prime-extension-closure.py`. The output in `prime-extension-closure-stdout.txt` records all seven single candidates and all 27 divisor pairs. Each of the 25 rejections names a composite candidate $n$, a base $a\in\{2,3\}$, and the exact residue $a^{n-1}\bmod n\ne1$. Fermat's little theorem proves compositeness because $1<a<n$.

Starting from the prime 2, the checker verifies a Pratt certificate for every prime used in a displayed factorization or accepted edge. For a proposed prime $n$ it factors $n-1$ completely over previously proved primes and checks a supplied generator $g$ modulo $n$. The congruence $g^{n-1}=1\pmod n$ makes $g$ a unit. Testing $g^{(n-1)/r}\ne1\pmod n$ for every prime $r\mid n-1$ forces its order to be $n-1$. There are then $n-1$ distinct units modulo $n$, which proves primality. All 44 primes, including 2, pass. Multiplication verifies each full factorization of $K$, and the checker enumerates every divisor from the verified factors.

The traversal starts at 1, rechecks the totient equation at each accepted child, and stops when every reached parent has been processed. No height or prime-size cutoff enters the proof.

## Consequence for any further solution

Every solution is squarefree. If $p^2\mid m$, its prime-power totient factor gives $p\mid\varphi(m)$, while $3m+1\equiv1\pmod p$. For any solution $M$ outside the seven listed above, let $d$ be a largest listed divisor of $M$, which exists because 1 is listed. Then $M/d$ has **at least three distinct prime factors**. A quotient with one or two prime factors would produce an edge from $d$ to $M$. This leaves open extensions that adjoin three or more primes at once.
