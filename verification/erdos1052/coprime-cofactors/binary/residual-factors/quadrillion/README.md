# Every prime in an original binary factor exceeds one quadrillion

Suppose $n$ is unitary perfect, $53$ is its only repeated odd prime, $13\mid n$, and $v_2(n)=2m$ with $m$ odd. Let $p\in\{2657,3761\}$ divide $m$. Then **every prime divisor** of either of the following integers exceeds $10^{15}$.

$$A_p=2^p-2^{(p+1)/2}+1,\qquad B_p=(2^p+2^{(p+1)/2}+1)/5.$$

The indices are $p$ itself in both cases. Equivalently every prime divisor of $(4^p+1)/5$ exceeds $10^{15}$ under these hypotheses.

## Exact order for the original binary component

Both indices are prime and $1$ modulo $8$. The numerator of $B_p$ is divisible by $5$, since both powers of $2$ in it are $2$ modulo $5$. A difference of squares gives $5A_pB_p=4^p+1$. Expanding $4^p=(-1+5)^p$ modulo $25$ gives $4^p+1\equiv5p\pmod{25}$. Thus $5\nmid A_pB_p$.

For a prime $q\mid A_pB_p$, the congruence $2^{2p}\equiv-1\pmod q$ shows that the order of $2$ divides $4p$ and does not divide $2p$. Its only possibilities are $4$ and $4p$. Order $4$ would give $q\mid 2^2+1=5$. Consequently $q\equiv1\pmod{4p}$. Also $m/p$ is odd, so $4^p+1\mid4^m+1\mid\sigma^*(n)=2n$. Thus $q\mid n$, and $q\ge4p+1>53$.

## Exhausting the possible ordinary primes of a single solution

Write $O$ for the prime divisors of $n$ outside $\{2,3,5,7,13,53\}$. All are simple. The equation $\prod_{r^a\parallel n}(r^a+1)=2n$ allows each ordinary odd prime to occur at most once across all components. The binary component supplies $5$, the component $5+1$ supplies $3$, and $13+1$ supplies $7$. The four abundance factors of $3,5,7,13$ multiply to $128/65$. Since the binary and $53$ components contribute further factors greater than one, each finite subset $V\subset O$ satisfies

$$64\prod_{v\in V}(v+1)<65\prod_{v\in V}v.$$

In particular $q>64$ for $q\in O$. The reserved occurrences of $3,5,7$ give $q\equiv1\pmod3$, $q\not\equiv-1\pmod5$ and $q\not\equiv-1\pmod7$. Each such prime has a unique factorization

$$q+1=2^a53^b\prod_{r\in J}r,\qquad a\ge1,\ b\ge0,\ J\subseteq O\cup\{13\}.$$

Every $r\in J$ occurs once and $r<q$. Iterating from $q$ gives a finite tree of ordinary divisors. The verifier checks the abundance inequality for all ordinary vertices in this tree, excluding the already counted $13$ and $7$. For each edge to an ordinary prime it checks that the child has just one supplier. The three reserved incoming edges are included from the outset.

The generator starts with $13$ as an available child and tests products with $J$ empty. Each time it processes a new child, it combines that child with every subset of previously processed children whose product can fit below $(10^{15}+1)/2$. It tries all admissible powers of $2$ and $53$. Every subset eventually appears, at the iteration for its last processed member. Strong induction on $q$ therefore shows that every actual $q\in O$ up to the cutoff is generated. All of its smaller children appear by induction, and its genuine tree passes both the unique-supplier and abundance tests. This allows the generated list to contain primes that cannot coexist in a solution.

## Finite results

There are 9,583 generated candidates including $13$, with 9,582 ordinary candidates. The following table contains every candidate that satisfies the necessary exact-order congruence for the indicated $p$.

| $p$ | $4p$ | Candidate $q$ | $(4^p+1)\bmod q$ |
| ---: | ---: | ---: | ---: |
| 2,657 | 10,628 | 156,747,040,825,153 | 5,258,145,422,945 |
| 3,761 | 15,044 | 126,230,819,101 | 49,103,674,911 |
| 3,761 | 15,044 | 16,429,233,978,697 | 105,555,017,989 |

The three nonzero remainders establish the strict lower bound. This leaves both original indices possible in branches where no other exclusion applies.

Run `node verify.mjs` to reproduce [receipt.json](receipt.json), or `node verify.mjs --list` to print all candidates one per line. The generator uses exact integer bounds for its products and deterministic strong primality tests to the first twelve prime bases, $2$ through $37$. Sorenson and Webster's Theorem 1.1 proves that the smallest composite passing all twelve tests is $318665857834031151167461$, strictly above the entire search interval. [Published paper](https://doi.org/10.1090/mcom/3134) · [Theorem 1.1 in the preprint](https://arxiv.org/pdf/1509.00864)
