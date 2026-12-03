# Independent proof review for MathOverflow 20135

**Verdict.** The proof constructs a hereditary graph class with factorial upper speed and superfactorial local-closure speed at the requested inverse cutoff. The witness, edge universe, constants, and quantifiers agree with the reviewed statement. This resolves the author's specified counting question for the growth function $g(n)=n\log n$ in the labeled convention.

## Dependency and statement integrity

The proof imports `OMAStatements.S_mo_20135` plus Mathlib. The identifier `main` occurs in its solution declaration only, where `type_of%` specifies the result type. Its proof term builds the class, upper bound, radius constant, and lower bound from proved lemmas. The statement has a single deliberate placeholder for `main`. The proof introduces no local axiom, declaration placeholder, external implementation, or replacement of a definition imported from the statement. All helper declarations reopen the original namespace and use distinct names. The solution is declared in `OMA` after leaving the helper namespace.

## Assembly

1. The witness consists of labeled simple graphs in which a vertex set of size $s$ spans at most $2s$ edges. Restricting a graph along an embedding preserves sparsity. At order $n$, every such graph has at most $2n$ edges. The injection into subsets of the ambient edges yields the eventual upper bound $n^{6n}$.
2. For a positive density $d$, the counted configurations have exactly $dn$ edges in the complete simple graph on $n$ vertices. Passing from a good edge subset to its simple graph is injective because the ambient universe excludes loops. The local condition covers every vertex subset of size at most $k$.
3. A violating subset of size $s$ has strictly more than $2s$ edges. It is nonempty, its size is at most $dn/2$, and it contains a $2s$-edge witness. Counting all such witnesses can overcount bad graphs and gives a valid upper bound. Bounding each size layer by $4^{-s}$ times the full family gives a total bad proportion at most $1/3$. The proof uses the weaker consequence that twice the good count dominates the whole family.
4. The conclusion fixes the class and $c=1$ before introducing the requested exponent $t$. It selects a fixed $d=2(t+1)$ for that $t$. For all sufficiently large $n$, the number of fixed-size edge subsets is at least $2n^{tn}$. With $D=1024d^2$ and $k=\lfloor n/D\rfloor$, every source-eligible $m$ satisfies $m\le k$. Therefore each counted local graph meets the exact induced-subgraph requirement of the statement. The two factors of two cancel to give the desired lower bound for all sufficiently large $n$.
5. The ordinary argument and Lean proof have the same class and the same admissible cutoff. The Lean proof uses looser constants and a fixed-edge counting model. These changes preserve the conclusion. The earlier statement review explains the strict endpoint in the source definition and the labeled convention. The upper and superfactorial lower conclusions also transfer to unlabeled counts using the $n!$ bound on orbit sizes.

## Scope and attribution

The formal result supplies the affirmative hereditary $n\log n$ example explicitly sought in the post. The general bound for arbitrary graph classes in the introductory question and the implicit representation problem mentioned as motivation are outside this theorem. Krivelevich’s published local-sparsity proposition implies the mathematical conclusion with elementary concentration and counting. Credit the prior method when presenting the formal result. [MathOverflow question 20135](https://mathoverflow.net/questions/20135/counting-graphs-whose-vertex-induced-subgraphs-are-members-of-a-fixed-set) · [Michael Krivelevich, *Finding and using expanders in locally sparse graphs*, Proposition 1](https://www.math.tau.ac.il/~krivelev/finding_expanders.pdf)

## Exact reviewed source and check status

| Item | Value |
| --- | --- |
| Statement SHA-256 | `dedcf241dcbbe485a2bebc04f6212c8c3c085714d10823bcc1c9e47ff73be401` |
| Proof SHA-256 | `7f6c612a33176b61c4810fd38a45793bf5ca83ff38e5ad736b9fb1ca5438325a` |
| Private checker checkout | `ebea24dbf48917464afa43218bba1e78d5c9ae83` |
| Review result | Passed independent mathematical, statement-correspondence, and proof-source review |
| Integrated kernel and official checker result at review time | Pending in a separate run by the submitting agent |

The final integration uses the existing set-membership simplification lemma and derives the allowable number of edges from positivity of the binomial coefficient through `Nat.choose_eq_zero_of_lt`. Both are standard steps in the argument. This document records an independent source review. Official checker output, including the final axiom list and file hashes, belongs in a separate execution receipt.

