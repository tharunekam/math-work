# MO 485909: a complete counterexample

## Result and verification status

The implication in the [original question](https://mathoverflow.net/questions/485909/does-b-a-u-convergence-imply-a-u-convergence-for-l-p-norm-convergent-sequenc) is false for general semifinite von Neumann algebras. The example below has a sequence of bounded operators of finite L2 norm that converges to zero both in L2 norm and bilaterally almost uniformly, but fails right almost-uniform convergence.

The exact standalone statement and proof passed the unmodified repository checker in [run 47135996805](https://github.com/tharunekam/math-work/actions/runs/47135996805/job/144358138367). The proof uses only propext, Classical.choice and Quot.sound. This is a checker result. Human review of the translation, upstream publication, merge and credit remain separate requirements. No cash prize or historical priority is asserted.

The Lean submission proves the counterexample at p=2, which suffices to refute the proposed universal implication. The same ordinary mathematical construction works for every finite p≥1; that extension is explained below but is not claimed as an additional Lean theorem.

## 1. The actual operator algebra and trace

Put d_j=2^j and let

\[
H=\bigoplus_{j=0}^{\infty}\mathbb C^{d_j},\qquad
M=\left\{(a_j)_{j\ge0}:a_j\in M_{d_j}(\mathbb C),
                  \sup_j\|a_j\|_{\mathrm{op}}<\infty\right\}.
\]

An element acts on H blockwise. This representation is isometric: its operator norm is the supremum of the Euclidean operator norms of its blocks. If P_j denotes the orthogonal projection onto the j-th summand, the represented algebra equals the commutant of the family {P_j}. Thus it is a concrete von Neumann algebra.

For positive a define

\[
\tau(a)=\sum_{j=0}^{\infty}2^{-j}\operatorname{Tr}(a_j)
       \quad\text{in }[0,\infty].
\]

This is a normal semifinite faithful trace.

* Additivity, nonnegative scalar homogeneity and traciality hold in each finite matrix block and pass to the nonnegative sum.
* Faithfulness follows because a positive matrix of trace zero is zero, and every coefficient 2^{-j} is strictly positive.
* Normality follows from normality of the finite-dimensional coordinate traces and interchange of a directed increasing supremum with a nonnegative series. The directed-net formulation is important here; a check for sequences alone would not establish the full property.
* For positive a, its central finite-block truncations a_F satisfy 0≤a_F≤a and have finite trace. Their traces increase to τ(a). They give semifiniteness, and the truncations converge strongly to a.

Each identity block contributes 2^{-j}d_j=1. Hence τ(1)=∞. The source assumes a semifinite trace and does not require finite total trace. This feature is part of the example.

## 2. The sequence

For every j and 0≤k<d_j, let u_{j,k} be supported in block j, with that block equal to the matrix unit E_{0k}. Enumerate all these operators so that only finitely many nonzero terms have j below any prescribed bound.

The Lean implementation uses the natural-number pairing function: if Nat.unpair(n)=(j,k), the n-th term is u_{j,k} when k<2^j and zero otherwise. Every required matrix unit occurs. The inserted zero terms do not alter any convergence assertion, and nonzero terms eventually leave every bounded collection of blocks.

Since

\[
u_{j,k}^{*}u_{j,k}=E_{kk}
\]

in block j, every nonzero term has

\[
\tau(u_{j,k}^{*}u_{j,k})=2^{-j},
\qquad
\|u_{j,k}\|_2=2^{-j/2}.
\]

Thus every term has finite L2 energy and the L2 norms tend to zero.

More generally, a matrix unit has one nonzero singular value, equal to one. Consequently its p-th power of the absolute value has trace 2^{-j}, so its Lp norm is 2^{-j/p} for every finite p≥1. The sequence does not converge in operator norm, because all nonzero terms have operator norm one.

## 3. Bilateral almost-uniform convergence

Fix ε>0. Choose J sufficiently large that

\[
\sum_{j\ge J}2^{-j}=2^{1-J}<\varepsilon.
\]

Define the projection e by e_j=I when j<J and e_j=I-E_{00} when j≥J. Then

\[
\tau(1-e)=\sum_{j\ge J}2^{-j}<\varepsilon.
\]

For j≥J,

\[
(I-E_{00})E_{0k}=0.
\]

Only finitely many sequence terms are nonzero in blocks j<J. Therefore e x_n=0, and hence e x_n e=0, for all sufficiently large n. In particular the bilateral compression norms tend to zero. This is exactly the source's definition of bilateral almost-uniform convergence.

## 4. Failure of right almost-uniform convergence

Take the fixed tolerance ε=1/2. Let e be any orthogonal projection in M with τ(1-e)<1/2. No diagonal restriction is imposed on e.

Every summand of the trace deficit is nonnegative, so for every j,

\[
2^{-j}\operatorname{Tr}(I-e_j)<\frac12,
\qquad
\operatorname{Tr}(e_j)>\frac{d_j}{2}.
\]

The diagonal entries of a projection are real and nonnegative. Their sum is the trace, so at least one index k_j satisfies

\[
(e_j)_{k_jk_j}>\frac12.
\]

The (0,k_j)-entry of E_{0k_j}e_j is precisely (e_j)_{k_jk_j}. An entry is bounded in absolute value by the Euclidean operator norm. Therefore

\[
\|u_{j,k_j}e\|_{\mathrm{op}}
 \ge |(e_j)_{k_jk_j}|>\frac12.
\]

The sequence contains u_{j,k_j} at arbitrarily large indices as j grows. Thus the right-compression norms cannot tend to zero. This argument applies to every admissible projection e, including projections with nondiagonal matrix blocks.

There is consequently no projection satisfying the right almost-uniform convergence condition for ε=1/2. The sequence is not almost uniformly convergent to zero.

## 5. What the Lean files establish

The statement defines the bounded matrix product using the genuine Hilbert operator norm, the extended positive trace, the finite-energy L2 norm, and the two projection-quantified convergence notions. It asks for a sequence with all three positive properties and the failure of right almost-uniform convergence.

The proof supplies a ModelCertificate in addition to the sequence. The certificate gives the concrete von Neumann realization, the isometry, algebra and star laws, positivity correspondence, and the faithful normal semifinite trace properties. Normality is proved for arbitrary nonempty directed increasing strongly convergent nets. The final theorem is extracted from a conjunction containing that certificate and the complete counterexample.

The matrix, enumeration, convergence, nonconvergence and model components were checked together. The assembled standalone file was then checked against the exact statement through the official statement guard. Two source-level proof reviews and a statement review are preserved alongside the files.

| Submission path | SHA-256 |
| --- | --- |
| statements/mo-485909.lean | 1892f3db049a26fce19a8ad73629a66e8f765e40f0faa23653a98b4b96e6d9cd |
| proofs/mo-485909.lean | bd1919e844db344c72c4aa83a86deedcd66d4cee4c2c206b7392c433757a16eb |

The accepted archived proof commit is aacd1ac8f0a87ef369fa527108115eda8dbc9dea, with prerequisite statement commit 73ef42a9d4b98c5644076b89e2bf979266da50a5. Their base is 43f90123af851fab6e27c0ac3475d2caaae1dcb5. A rebased or server-created publication commit must receive its own exact-head receipt before the fleet publication fence is advanced.

## 6. Publication handoff

The intended submission is a single [batch] PR adding the statement and proof to lefttosolve2/open-math-agents:main through tharunekam/open-math-agents. Research files, workflows and receipts stay in tharunekam/math-work.

BATCH-HANDOFF.json supplies the exact paths, prerequisite, hashes, checker receipt, canonical submission branch and current candidate branch. PUBLICATION-PLAN.md explains the exact-head check and reconciliation sequence. PR-BODY.md supplies the mathematical review summary.

A checker acceptance is not an upstream merge. Record completion only when the exact proof is present on upstream main, and separately track the required statement review and credit decision.

