# Independent source review of the prime-modulus cyclic inequality

**Finding.** The candidate and its expanded guard express a disproof of the complete prime-modulus cyclic inequality in Jonathan Love’s MathOverflow follow-up. An independently prompted AI reviewer read the source discussion, archived witness, two new modules, and combined compilation input. This finding records mathematical and source-level agreement. Any fresh compiler results belong in a separate receipt tied to the combined source digest.

## The question and its quantifiers

Veronica Phan asks two questions. Her first uses two vectors of length $n+1$ and ordinary convolution, producing a vector of length $2n+1$. Her second keeps the short first vector, extends the second to length $N>2n+1$, and takes the second vector’s indices modulo $N$. ArchiMa gave an even-modulus counterexample to the second question. In a comment on ArchiMa’s answer, Love asks about a prime modulus. [MathOverflow question 512339, answer 512453 and follow-up comments](https://mathoverflow.net/questions/512339/an-inequality-related-to-the-unfair-0-1-polynomial-conjecture/512453#512453)

The proposition under review says that for each natural number $n$ there exists a real $C_n>0$ such that for every prime $N>2n+1$ and every pair of coordinatewise nonnegative real vectors $x=(x_0,\ldots,x_n)$ and $y=(y_0,\ldots,y_{N-1})$,

$$
C_n F(x)F(y)\leq F(z),\qquad
z_k=\sum_{i=0}^{n}x_i y_{(k-i)\bmod N},\qquad 0\le k<N,
$$

where $F(u)=(\sum_j u_j)(\sum_j u_j^3)-(\sum_j u_j^2)^2$. Each sum runs over the entire vector to which $F$ is applied. The theorem under review asserts the negation of this proposition.

The source writes $C_n$. Placing the existential quantifier for $C_n$ before the universal quantifier for $N$ makes that dependence explicit. The text leaves the lower endpoint for $n$ implicit. The candidate includes $n=0$, where the one-entry vector $x$ has $F(x)=0$. Taking $n\ge1$ would still include the witness. Both of Phan’s questions permit nonnegative real coefficients. Love adds only the prime restriction. [Original question and comments](https://mathoverflow.net/questions/512339/an-inequality-related-to-the-unfair-0-1-polynomial-conjecture/512453#512453)

## The witness and the expanded guard

1. At $n=2$, the proposed bound supplies a positive number $C_2$. The prime $N=7$ satisfies the strict inequality $2\cdot2+1<7$. The archived theorem gives a single length-three $x$ and length-seven $y$, strictly positive entrywise. Strict positivity supplies both nonnegativity hypotheses.
2. For that pair, $F(x)>0$, $F(y)>0$, and the cyclic output has $F(z)=0$. The archived theorem supplies a violation for every positive constant. The bridge selects $C_2$ and contradicts the assumed bound. A bound with a separate constant for every pair $(n,N)$ also fails, by the same argument at $C_{2,7}$. The candidate encodes the degree-only convention.
3. The sum runs over all $i$ from zero through $n$. For any admissible $k$, one has $i\le n<N\le k+N$. Subtracting $i$ from $k+N$ in the naturals therefore incurs no truncation. Reducing that result modulo $N$ gives the residue of the integer $k-i$. The specialization at $n=2,N=7$ reproduces the archived convolution.
4. The guard states the entire proposition beneath the negation. It restates the moment expression, supplies the cyclic sum explicitly, and uses the root-qualified bridge theorem. Its proof that $N>0$ comes from the bound on the index $k$. The candidate derives $N>0$ from the size condition. These give the same index and the same mathematical statement.

The conclusion answers the prime-modulus cyclic follow-up. The ordinary convolution inequality and the unfair 0–1 polynomial conjecture remain separate questions. General factorizations of uniform distributions on finite groups appear in earlier work. This review establishes neither priority nor eligibility for a prize. [Sherstnev, 1999](https://doi.org/10.1137/S0040585X97976957) · [Sherstnev, 2003](https://doi.org/10.1137/S0040585X97979937)

## Exact files reviewed

| Source | Bytes | SHA-256 |
|---|---:|---|
| PrimeCyclic.lean (archived witness) | 5,614 | acb05b20319ad0c1fb6e79613a6e0e9b9784674ab2f9e47246a50f00e7f8eca3 |
| PrimeCyclicCandidate.lean | 1,902 | 55702962b11980a34c0b032a076dba5be575716a3964a027a2993abd0d18120a |
| PrimeCyclicCandidateGuard.lean | 1,092 | 87a01c407b07fd45e51c6c75187c985694a1b7cc9fdfbea15eaa6e9114785aff |
| PrimeCyclicCombined.lean | 8,758 | a1012f967cb328c756cd907e28bec7b7019c88fcd461a419cbbad90a262b59c0 |

The reviewer checked each digest against the local bytes and compared the complete combined file to an independent reconstruction. It preserves the archived witness. The two added module bodies retain all declarations and proofs. Assembly removes their first import lines because their dependencies appear earlier in the same file. The appended commands request the bridge and guard axiom reports and the Lean version. The historical standalone receipt applies to the original witness and its historical fixed-dimension guard. This semantic review does not certify a new compiler run, a catalog ID, or canonical acceptance.
