# Review of the MO 20135 counting statement

**Verdict.** The Lean statement faithfully asks for an affirmative answer to Travis Service’s specified case of a hereditary graph class and growth function \(g(x)=x\log x\). The finite counting argument in `MO20135-argument.md` provides such a witness in ordinary mathematics. The pinned compiler elaborated the statement and reported the single expected `sorry` in `main`. Verification of a complete Lean proof is a separate milestone.

## Correspondence to the question

The author first asks about bounding counts for given classes and cutoffs, then identifies the existence question and the particular growth function of interest. The Lean theorem supplies that existential example. It makes no universal assertion about choices of \(g\), nor does the original post ask for such a theorem as its particular case. The implicit representation conjecture appears as motivation. [Original MathOverflow post, April 2, 2010](https://mathoverflow.net/questions/20135/counting-graphs-whose-vertex-induced-subgraphs-are-members-of-a-fixed-set)

| Source concept | Lean representation and justification |
| --- | --- |
| Graphs and induced copies | `SimpleGraph (Fin n)` is an undirected loopless graph on a labeled vertex set. For an injection `f`, adjacency of a pair in `G.comap f` is adjacency of its image in `G`. Every induced vertex set admits an enumeration of this form. |
| Hereditary graph class | `Hereditary A` requires membership under every such injection. For `m = n` this includes every permutation, so membership is invariant under relabeling. Taking all enumerations in `localClosure` also makes membership there invariant under relabeling. |
| Number of graphs | `Nat.card (A n)` counts the finite subtype of graphs in the class on `Fin n`. The post leaves the labeling convention implicit. Even under the unlabeled interpretation the example works. Each isomorphism class has at most \(n!\le n^n\) labelings. Apply the labeled lower bound with exponent \(t+1\) before dividing by this factor. The labeled upper bound automatically bounds the unlabeled count. |
| Factorial upper bound | `∃ C : ℕ, ∀ᶠ n, speed A n ≤ n ^ (C*n)` expresses \(2^{O(n\log n)}\). For \(n\ge2\), taking base-two logarithms of the right side gives \(Cn\log_2 n\). Integer constants suffice by rounding up. |
| Superfactorial lower bound | `∀ t : ℕ, ∀ᶠ n, n ^ (t*n) ≤ speed ... n` expresses \(2^{\omega(n\log n)}\). The eventual threshold may depend on \(t\), while \(A,c\) are fixed for all \(t\). Taking \(t\) larger than any prescribed real threshold gives divergence of the logarithmic speed ratio, including the strict conclusion. |
| Strict order cutoff | For \(c>0,n>0\), put \(x=m/c\). The interval \([0,1]\) satisfies \(x\log x\le0<n\), with the continuous value zero at \(x=0\). On \([1,\infty)\), \(x\log x\) increases continuously and strictly from zero to infinity. Hence \(x\log x<n\) is equivalent to \(m<c\,g^{-1}(n)\). This covers the empty vertex set and requires no rounding of the real radius. The definition in the post uses strict inequality. Its final informal sentence includes equality at the endpoint. The formalization follows the displayed definition. Finite initial sizes do not affect either eventual bound. |

The source leaves the logarithm base unspecified. A fixed change of base rescales the factorial speed constants. For the proposed witness, every sublinear cutoff works, so the base also leaves the affirmative answer unchanged.

## Ordinary proof and attribution

The proposed class consists of graphs in which every vertex set \(S\) spans at most \(2|S|\) edges. It is hereditary, and a member on \(n\) vertices has at most \(2n\) edges. The padded-edge-list upper bound in the argument applies. In the lower bound, excluding graphs with a positive-sized local set spanning at least \(2|S|\) edges is sufficient. A failure of class membership inside an induced copy would give a still smaller violating original vertex set. The size-zero set cannot violate the edge bound. The cutoff is eventually below \(n/(128d^2)\) for each fixed density \(d\), as required. The calculation \(27/101<1/3\) gives more slack than the factor two used in the Lean growth component. Fixing \(c=1\) works for all \(t\), while \(d\) varies with \(t\).

Krivelevich’s Proposition 1 already gives local sparsity on every sufficiently small constant fraction of the vertices with probability tending to one in \(G(n,c_1/n)\), for fixed \(c_1>c_2>1\). The proof in section 3 reproduces an earlier union bound. With \(c_2=2\) and arbitrarily large fixed \(c_1\), standard edge-count concentration and elementary counting imply the affirmative answer above. This is an inference from the proposition, which states a random-graph result. The local proof uses the uniform fixed-edge model. A formalization should credit the earlier result and avoid a historical-priority claim. [Michael Krivelevich, *Finding and using expanders in locally sparse graphs*, Proposition 1 and section 3](https://www.math.tau.ac.il/~krivelev/finding_expanders.pdf)

## Checkpoint

The reviewed statement SHA-256 is `dedcf241dcbbe485a2bebc04f6212c8c3c085714d10823bcc1c9e47ff73be401`. Under Lean 4.33.1 and the pinned Mathlib checkout, the file exited 0 with one warning at line 38, `declaration uses sorry`. The receipt in `runtime/receipts/MO20135StatementReview.json` records the exact command and compiler output. This checkpoint establishes statement elaboration and the source comparison only.
