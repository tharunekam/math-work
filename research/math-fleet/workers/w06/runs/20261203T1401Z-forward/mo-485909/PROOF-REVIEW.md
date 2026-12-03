# MO 485909 whole-proof review

**Verdict.** The assembled argument gives a counterexample at \(p=2\) with common limit zero. This answers the original yes-or-no question for the proposed range \(p\ge 2\). The author asks about arbitrary semifinite von Neumann algebras with a normal semifinite faithful trace and imposes the same strict trace bound and compression directions that appear in the statement. [Original MathOverflow question](https://mathoverflow.net/questions/485909)

| Reviewed file | SHA-256 |
| --- | --- |
| `runtime/research/mo-485909-statement.lean` | `1892f3db049a26fce19a8ad73629a66e8f765e40f0faa23653a98b4b96e6d9cd` |
| `runtime/research/mo-485909-proof.lean` | `bd1919e844db344c72c4aa83a86deedcd66d4cee4c2c206b7392c433757a16eb` |

## Algebra, trace, and norm

`Algebra` consists of uniformly bounded sequences of complex matrices of sizes \(2^j\). The `Matrix.Norms.L2Operator` scope supplies their Euclidean operator norms. On the Hilbert direct sum of the coordinate Euclidean spaces, `blockAction` acts by these matrices. Compressing to individual coordinates gives a left inverse and recovers every operator commuting with the coordinate projections. Thus the image is precisely `operatorModel`, a Mathlib `VonNeumannAlgebra`. The certificate proves equality of norms and preservation of the unit, addition, complex scalars, multiplication, adjoints, and positivity. In particular, a general projection in the represented algebra corresponds to one of the `IsStarProjection` elements in the convergence predicates.

On positive elements the trace is the sum of the ordinary finite matrix traces with weights \(2^{-j}\). Applying `ENNReal.ofReal` to the real part preserves every positive block trace, including every summand used for \(x^*x\) and for \(1-e\) with \(e\) an orthogonal projection. The certificate proves positive additivity and homogeneity, traciality, and faithfulness. Its finite coordinate truncations lie between zero and the positive element, have finite trace, and recover its trace as a supremum. For normality, `trace_normal_operatorNet` handles directed increasing nets in operator order with a strong operator limit. Testing on coordinate basis vectors gives convergence of each block trace. Comparing all finite partial sums with the supremum of the traces proves the identity even at infinite trace. This is the usual strong-limit criterion for normality. Here the identity has infinite total trace, which the source allows.

## The three assertions about the same sequence

1. The term at each valid pair \((j,k)\) is the single matrix unit \(E_{0k}\) in block \(j\). Invalid pairs give zero. `energy_row` gives \(2^{-j}\) since \(E_{0k}^*E_{0k}=E_{kk}\). Each bounded set of stages contributes only finitely many nonzero terms. Finite energy is explicit for every term, so the real square root in `l2Norm` is exactly the usual \(L_2\) norm of this bounded trace-square-integrable element. It tends to zero.
2. `cutoff J` removes the first coordinate of every block at or beyond \(J\). Its complement has trace \(\sum_{j\ge J}2^{-j}\), tending to zero. Left multiplication by that cutoff kills every sufficiently late term. Bilateral compression therefore converges to zero for each required positive tolerance.
3. For an arbitrary eligible projection \(e\) of trace deficit less than \(1/2\), every block has average real diagonal entry greater than \(1/2\). Pick an entry attaining more than \(1/2\) in any chosen late block. That entry bounds the norm of the corresponding right compression from below. `Nat.left_le_pair` puts this row after any proposed convergence threshold, contradicting convergence. The argument allows all projections, including nondiagonal ones. Only the witness for bilateral convergence has a special diagonal form.

The standard identification used to read this concrete Lean counterexample in the author's terminology is that the bounded elements with finite \(\tau(x^*x)\) belong to noncommutative \(L_2\) with norm \(\sqrt{\tau(x^*x)}\). The statement and proof use exactly this formula on the stated finite domain. They do not construct the entire space of unbounded measurable operators or assert a classification by exponent.

## Assembly and verification status

`certified_counterexample` constructs both `modelCertificate` and all properties of the explicit `sequence`. `full_counterexample` takes the second projection, and `OMA.solution` supplies that theorem at the required type. All module fragments use `OMA.S_mo_485909`. The only project import is the target statement, with all remaining imports from Mathlib. The imported `main` occurs solely in the final `type_of%` signature. Its value supplies no proof step. The submitted proof text contains no `sorry`, `admit`, added axiom, `unsafe` declaration, or `native_decide`. The separate statement contains the single expected placeholder in `main`.

I authored the non-a.u. component. I reviewed the assembly, model, and convergence components written by the other contributors and rechecked my component's interface against the assembled statement. This is a source and mathematical review of the two hashes above. The exact assembled kernel result and axiom list require the separate checker receipt.
