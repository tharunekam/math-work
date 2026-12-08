# The step forcing 127

The registered statement concerns a prime $p\ge 2^{200}$ with $p\equiv2\pmod3$ and a finite set $R$ of primes at least 107. Its hypothesis is

$$
(2^p+1)\prod_{r\in R}(r+1)=2^{p-20}\,1062153\prod_{r\in R}r.
$$

The target asserts $127\in R$ and $r\ge199$ for every other $r\in R$. The shared research branch holds the candidate and its verification history. A stock checker verdict with the candidate's exact SHA-256 is required before publication.

## Two residual cases

Assume $127\notin R$. If $107\notin R$ as well, every element is at least 191. For each prime between 107 and 190 other than 107 and 127, its successor has a prime divisor below 107 that divides neither 2 nor 1062153. The displayed identity forces that divisor to lie in $R$, contradicting its lower bound. The available prime factors for this case are $3,3,3,3,31,47$, after reserving two factors of 3 in the factor-tree argument.

If $107\in R$, erase it. Its successor is $108=2^2\cdot27$. The residual constant is $107\cdot1062153/27=4209273$ and the binary exponent in the denominator becomes 22. Every remaining prime $r$ must satisfy $2^{22}(r+1)\le4209273\,r$, hence $r\ge281$. The available factors after the two reserves are $3,31,47,107$.

The witness construction uses the large reserved prime and the uniqueness of the supplying prime from the canonical reductions. The tree enumeration and its integer upper bounds adapt the W20 proof for the sibling that forces 383. [W20 source and supporting programs](https://github.com/tharunekam/math-work/tree/0d80531ab925f2e98ed29b8a102865edff64a1df/research/math-fleet/workers/w20/runs/20261204-erdos1052-force383)

| Search | Without 107 | With 107 |
|---|---:|---:|
| Native search over factor partitions | 3,876 states | 251 states |
| States remaining open | 0 | 0 |
| Traversal generated for the Lean leaf bounds | 6,754 states | 351 states |

The second traversal uses a different upper bound at the leaves, so it expands more states. Running the native search twice reproduced every node and child list in both native transcripts.

Once $127\in R$ is known, erase it. Its successor is $128=2^7$. Every remaining $r$ satisfies $2^{27}(r+1)\le134893431\,r$, where $134893431=127\cdot1062153$. This gives $r\ge199$.

## Reproduce the native enumeration

Use a checkout of the W20 revision linked above as the second argument. The output directory receives a deterministic compressed transcript for each root.

~~~sh
python3 -I search.py no107 /path/to/w20 /tmp/force127-output
python3 -I search.py with107 /path/to/w20 /tmp/force127-output
~~~
