# The original eleven-by-eleven matching integral is zero-free on its full disk

Let $C$ be the minimum perfect matching cost in an eleven-by-eleven board of independent mean-one exponential entries. For **every complex $z$ with $|z|<11$**, the actual integral $\mathbb E e^{zC}$ is nonzero. [The final Lean theorem](lean/GhostSquarePhysical11.lean) has no recurrence or algebraic-certificate assumption. The boundary is not included in the probabilistic statement, since the first pole is at 11.

The [pinned physical check](https://github.com/tharunekam/math-work/actions/runs/47341255355/job/145069390955) compiled 11 modules and audited 100 declarations. Its input commit is `acd7b6919e4dc5320e1e5ca9ea37d40defbe127f`; the 13,042-byte raw checker receipt has SHA-256 `c61b47080ef0755155b37df5f884b6dc91c9624b169350c69ceb5149d6b233ba`. In particular `WastlundPhysicalSquare11.nonzero` uses only the standard three axioms approved by the checker. The earlier [recurrence-only replay](https://github.com/tharunekam/math-work/actions/runs/47339899695/job/145064738401) independently checked its 78 individual algebraic identities and the final elimination.

The argument has three parts:

1. The [physical H1 proof](h1-preflight/REPRODUCE_H1.md) constructs a triangular array and identifies its terminal entry with the registered integral on the catalog disk.
2. On the eleven-square board, there are 77 noninitial cells. An explicit integer polynomial adjoint checks their 77 defining equations and the initial value simultaneously. The [elimination theorem](lean/SquareClear11Result.lean) proves $D(u)L_{11,11}=w_{0,0}(u)$ **without dividing by any pivot**, and the [coefficient identities](lean/SquareClear11Adjoint.lean) identify the right side with a positive constant times the degree-55 matching numerator; here $u=z/11$.
3. The [integer Schur certificate](lean/SquareSchurRank11.lean) verifies nonvanishing of that numerator throughout $|u|\le1$. The [generic soundness proof](lean/IntegerSchurCertificate.lean) checks the strict separation and two exact integer identities at every descent step. The code computing a candidate gcd and quotient is untrusted; even a wrong candidate could only make the verified equalities fail.

The [integer all-rectangle certificate at rank eleven](finite-ranks/UNIT_CIRCLE_PROOF.md) is a separate result with broader dimension coverage. The pinned physical Lean theorem here is specifically the eleven-square case. Neither is a full solution to the registered all-rank problem.
