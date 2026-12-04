# The pentagon-heavy Vega13 subproblem

The target is the registered child `Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2`. It is not the original Erdős 128 conjecture. Let x be the 13 nonnegative weights in the order p0,…,p4,t0,…,t7; their sum S is one. Write Q(x) for the sum of xᵢxⱼ over **ordered** adjacent pairs. Among the exact assumptions are that the pentagon has more than half the weight, every independent set has mass strictly below 2/5, and 25Q(x)>4. The desired conclusion is a vector s with 0≤s≤x, sum 1/2 and 25Q(s)≤1. The Lean bridge retains the other hypotheses (three symmetry inequalities and strict positivity at p4) verbatim.

## The finite cover

Consider the five adjacent pairs in the order (0,1), (0,4), (1,2), (2,3), (3,4). For each pair there is a certified induced graph template with an independent core and two independent wings. The crown lemma produces the desired half if both the accessible mass is at least 1/2 and the core has mass ≥109/500. Branch on whether the pair mass is ≥11/50, a slightly stronger threshold. On a true branch either the crown lemma already applies or the accessible mass is ≤1/2. On a false branch pair mass is ≤11/50. The five Boolean decisions give an explicit 32-cell cover; equality is routed to the true branch. Eight of these cells admit a common small crown construction with signed linear implications, already checked in Lean.

The remaining cells are cut along integer linear forms. Each cut uses the exhaustive alternatives L(x)≥0 and −L(x)>0. Base rows include the thirteen coordinate inequalities, all twenty-one maximal independent set bounds, three symmetry comparisons and the pentagon inequality. Additional rows express the actual outer decisions and cuts. Using a maximal independent set is sound here because it is itself independent. In the v3 compact family, 96 affine leaves and 929 positive policies cover the 24 non-crown cells. These counts are properties of this exact corpus, not lower bounds.

## What a single leaf proves

A policy consists of an integer matrix A and a positive integer D. For each row, two exact nonnegative rational combinations of the leaf's known linear forms certify
`0 ≤ (Ax)ᵢ ≤ D xᵢ`. For each column j, `2 Σᵢ Aᵢⱼ = D` holds exactly. Hence s=Ax/D is feasible and has mass S/2=1/2. All of these conditions are checked; there is no nonnegativity assumption on the individual coefficients of A.

For policy k put Mₖ(x)=Dₖ²S²−25Q(Aₖx). The certificate supplies strictly positive integer multipliers bₖ and a finite sum of nonnegative multiples of products Lᵢ(x)Lⱼ(x) and squares T(x)². Subtract this sum from Σₖ bₖ Mₖ(x). Each of the 91 coefficients of the resulting homogeneous polynomial, in the thirteen commuting variables, is nonnegative. Consequently Σₖ bₖ Mₖ(x)≥0 on the leaf. At least one Mₖ(x) is nonnegative; its feasible policy gives 25Q(s)≤1. All 91 coefficients are independently replayed over the integers/rationals. The argument does not infer a global half from numerical samples or from approximate optimizer output.

The Lean energy checker can avoid transmitting the expanded 13-by-13 pullback of every policy. It uses marks 0,7,8,17,21,36,47,63,69,81,101,104,106. All unordered pair sums are distinct. Substituting powers of a common integer base into the polynomial therefore assigns each of the 91 coefficients its own digit position. A separately proved coefficient bound prevents carries from changing signs. A single integer mask checks those signs, with a generic kernel theorem connecting that Boolean result back to the ordinary real polynomial and its graph energy.

## The proposed original-checker batch

One reduction and four positive child proofs make the result independently checkable within upstream's per-file limits. The parent splits on three actual pair comparisons; the four children cover cells 16–31, 0–7, 8–11 and 12–15, respectively. They imply the original target, without adding an assumption to it. The original checker has already accepted the parent reduction. The whole result is complete only when the original checker accepts all four precisely staged positive files. Their lint verdicts and the exact external cover are separate evidence, and must never be substituted for those kernel verdicts.

## Evidence to reproduce

- `search-checkpoints/vega13-exact-32-v3-20261204T100538Z.tar.gz` contains the exact inputs, standard-library checker, complete contexts and independent wire replay. Its SHA256 is `ced13fd6ac595d734dc775a1c4403edc19f0c4eb5348b6a1056d52f7b584d011`.
- `search-checkpoints/four-stratum-linted-v3.tar.xz` contains the exact five Lean files being checked (SHA256 `e7a43457eee3c8181ee57a2c13826adc8f8ec815ea22a4270f664aa07dd32a33`).
- `search-checkpoints/upstream-accepted-parent-reduction.tar.xz` contains the parent source, full stdout and original kernel verdict; the other verification receipts are tracked individually.
- The read-only independent runner is [Actions run 47313614056](https://github.com/tharunekam/math-work/actions/runs/47313614056). Its results are tied to the archived file digests, Lean 4.33.1, the precise Mathlib and Formal Conjectures commits, and the unmodified upstream checker.
