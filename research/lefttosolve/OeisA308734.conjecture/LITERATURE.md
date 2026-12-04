# Sun's restricted four-square conjecture

The registered theorem requires every natural number greater than one to be a sum of four squares, with one root supported on the primes 2 and 3 and a second root supported on 2 and 5. Both of those roots are positive. The two unrestricted roots may vanish. Sun's original question has the same quantifiers. OEIS orders the two unrestricted roots to count representations, which preserves the existence question. [Sun's question](https://mathoverflow.net/questions/334474/four-square-conjecture) · [OEIS A308734](https://oeis.org/A308734)

## Exact formal gap

Put $s=(2^a3^b)^2+(2^c5^d)^2$. The accepted H1 invokes `Nat.eq_sq_add_sq_iff` to produce the two unrestricted roots whenever $s\le n$ and every prime congruent to 3 modulo 4 dividing $n-s$ has even valuation. R1 deals with multiples of four by doubling an existing representation, with a direct witness at 4. It then splits on the existence of a good residual. [Reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA308734.conjecture.R1.lean) · [Accepted H1](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA308734.conjecture.R1.H1.lean)

H2 quantifies over $n>1$ with $4\nmid n$. Its premise says that **for every** admissible choice of all four exponents there is a prime $q\equiv3\pmod4$ dividing that residual to odd order. Its conclusion is the original representation of $n$. Such a representation would furnish a residual that is a sum of two squares, contradicting that premise by the converse two-square criterion. Thus the missing assertion amounts to the existence of a good residual for each of those $n$. H1 supplies the final conversion once somebody finds one. [Registered target and child status](https://lefttosolve.com/p/OeisA308734.conjecture)

## What the literature proves

| Source | Quantitative scope |
| --- | --- |
| Sun and OEIS contributors | Sun's 2019 question reported verification through 500 million. OEIS records Giovanni Resta's extension to 10 billion and Sun's July 2022 report that Jiao-Min Lin verified every input through 160 billion. These are reported computations. OEIS records Sun's July 2019 offer of US$2,500 for a first correct proof. [OEIS](https://oeis.org/A308734) |
| Banerjee, Theorem 1.1 and Corollary 1.3 | For sufficiently large inputs the four-square corollary allows either prescribed coordinate to carry an additional factor $z$ with at most 118 prime factors. The three-square input comes from theta-series estimates and a linear sieve. Its sufficiently-large threshold is ineffective because of the class-number lower bound. [Author's preprint, pp. 1–2](https://arxiv.org/pdf/2202.04057) · [Journal publication](https://doi.org/10.1016/j.jnt.2023.09.004) |
| Banerjee, Theorem 1.4 | For every natural number, additional factors on **both** prescribed coordinates are allowed. Each factor may vanish or have at most 369 prime factors. This is the effective result in the author's preprint. Its permitted extra factors can introduce primes outside the prescribed supports. [Theorem 1.4, p. 2](https://arxiv.org/pdf/2202.04057) |
| She, Sun and Zhou, 2026 | The authors reduce the related large-input three-square bound from 118 to 18 prime factors using weighted sieve estimates. Their remaining cofactor can still contain arbitrary primes. [Author preprint](https://arxiv.org/abs/2606.04744) |

Sun reports that replacing the second allowed prime 5 by 3 fails at $16{,}265{,}031$. This rules out attempts that use both restricted roots solely from the 2,3 family, including attempts to allow only powers of two in the second coordinate. The published bounds above do not assert that the residual criterion holds for every input, and the finite checks supply no analytic tail estimate. The source review identified no full proof. The public desk-board endpoint was unavailable through the research reader, so this report covers documented mathematical work and the accepted reduction without claiming a complete history of live attempts. [Sun's comment on the failed strengthening](https://mathoverflow.net/questions/334474/four-square-conjecture)

## Exact source copies

| Local copy | Canonical path | Git blob | SHA-256 |
| --- | --- | --- | --- |
| `registered-308734.lean` | `google-deepmind/formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53:FormalConjectures/OEIS/308734.lean` | `8666a70e9ae8be599eb97ccee4405b58f01e21f7` | `fc259a657be6567893b9726849f669802aae1f2b5e8431711c773b34262f2aa9` |
| `reduction-R1.lean` | `lefttosolve2/open-math-agents:reductions/OeisA308734.conjecture.R1.lean` | `0b99ea833b9c4cb90ea8ffb47877779cd1cab261` | `e14a93969ff1674489e68a6d6c81a19e53dbba09959f123bca108021c15ea127` |
| `accepted-H1.lean` | `lefttosolve2/open-math-agents:proofs/OeisA308734.conjecture.R1.H1.lean` | `c5512833e6efa8d8a8cc8f24a398ced564cc24e2` | `980570c1d248ca90d1cbd8cdc41e6e9ebbd6de87cb453326b0e5c5a7cfbb3dc6` |

Each Git blob ID was independently recomputed from the local byte string with its Git object header. The proof hole in the pinned registered statement is the original target declaration.
