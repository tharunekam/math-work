# Independent review of Erdős 1052, R48.H1

I reviewed the full candidate independently of its construction. This review covers `Erdos1052.erdos_1052.R48.H1.lean`, SHA-256 `01583e0dd50356646c12256d7df72e5eae783c0bf3a3aa79b5490892d53d8e03`.

## Target and dependencies

The candidate declares `OMA.solution : OMA.R_Erdos1052_erdos_1052_R48.H1` at the root. I compared its statement with canonical R48, Git blob `16f6fbb6a83797e9600f36e24f0177cc35be3698`, and the Erdős 1052 definitions at Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. H1 quantifies over every natural $k,n$ and concludes $n<2^{2^{k+1}}$ from unitary perfection and at most $k$ distinct odd prime factors. I found no use of the parent finiteness conjecture, the upstream evenness assertion, R48.H2 or any proof placeholder in this source. The final invocation supplies the proved comparison lemma required by the intermediate arithmetic bound.

## Mathematical review

The full unitary divisors of positive $n$ correspond to subsets of the full prime powers in its factorization. Coprimality forces a selected prime to occur at its full exponent. Adding $n$ to the proper divisors gives total sum $2n$. The 13 declarations from `mem_udiv` through `prod_primeFactors_pow_self` have the same statements and proof bodies as @adammcarter’s canonical R1, blob `10c01c7ff558c9e08596993653aaa0a764ad4189`, which the candidate credits. For every prime divisor $p$, set $y=1+p^{v_p(n)}$. The exponent is positive, so equality of two such values implies equality of their supporting primes. Thus the product of the sorted denominators is $2n$, their predecessor product is $n$, and erasing 2 shows their count $r$ satisfies $r\le k+1$.

I checked both branches of the arithmetic induction. At a qualifying proper prefix, absorbing the prefix products into the two coefficients preserves the balance equation. The nonempty tail makes its predecessor product strictly smaller than its full product. This gives the strict coefficient inequality needed for induction. In the other branch, violating the desired bound forces prefix-product domination of the reference sequence $1+(a+1)^{2^i}$. The two telescoping identities and the ordered product comparison then give $aP+1\le aP$ for the full reference product $P$. The ordered comparison uses a positive common multiple of the $y_i-1$, nonincreasing integral weights and a proved discrete AM–GM inequality. Every cancellation uses a positive factor. Setting $a=1,b=2$ gives $2n<2^{2^r}$, implying the claimed strict bound. I found no mathematical gap. The header identifies Goto’s bound and Nielsen’s Lemmas 1.2 and 1.4 for the prefix comparison and denominator estimate.

## Verification

- I independently replayed the exact 315-line arithmetic block in Lean 4.33.1 under `import Std`. Its SHA-256 is `c7cc6d89de76ac225b2a38671602e06f9fd72821e66e037ec48e6e5903319f15`. Lean exited successfully and reported only `propext`, `Classical.choice` and `Quot.sound` for the combined bound. I checked that this block is byte-identical in the reviewed source.
- I ran the catalogue linter on the complete reviewed candidate. It passed and identified the expected theorem, target and R48 prerequisite.
- I inspected the archived checker verdict from run 47486960668, source SHA-256 `58d7b9bbb57989149a5a8ab929b60b4f2c696225cbfac165527f30a74ef398c1`. Among its errors, the old notation `∏ y ∈ s, y - 1` subtracted one from the whole product. The same incorrect notation was present in the intermediate source `383047472328ce687ec642706244a7fd32d24c432f4e1371aa44e1911f2e800e`, preventing its final application from typechecking. The corrected source writes `∏ y ∈ s, (y - 1)`, simplifies the individual successor-minus-one terms explicitly, and drops the unused helper with the same notation error.
- I checked the finite-set and ordering operations against the pinned Mathlib signatures. The last verification still outstanding at the time of this review is the catalogue checker's complete elaboration, root-target guard and axiom audit for `OMA.solution` on SHA-256 `01583e0dd50356646c12256d7df72e5eae783c0bf3a3aa79b5490892d53d8e03`.

## Reproducible arithmetic check

The checker input below was extracted from the previous revision. Its entire arithmetic block is byte-identical in the corrected source.

```json
{
  "target": "Erdos1052.erdos_1052.R48.H1",
  "scope": "Arithmetic lemma for sorted integer denominators, with its prefix-comparison hypothesis discharged.",
  "worker": "w111",
  "source_commit": "2a33636119e49099c10442aa5678e9acd95d423a",
  "source": "Erdos1052.erdos_1052.R48.H1.lean",
  "source_sha256": "383047472328ce687ec642706244a7fd32d24c432f4e1371aa44e1911f2e800e",
  "kernel_source_sha256": "9108122f112a6b5c3681cee33cfec287ae26488748e49d5581414e0b7846172b",
  "lean_version": "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)",
  "command": "lean VerifiedArithmetic.lean",
  "exit_code": 0,
  "output": "'checked_bound' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
  "axioms": [
    "propext",
    "Classical.choice",
    "Quot.sound"
  ],
  "relation_to_full_statement": "The complete source additionally uses the upstream definition of a unitary perfect number, factorization, and the bound on prime-factor count. The arithmetic replay does not certify those declarations.",
  "replay_python": "from pathlib import Path\nfrom hashlib import sha256\nimport sys\n\nsrc = Path(sys.argv[1]).read_bytes()\nassert sha256(src).hexdigest() == \"383047472328ce687ec642706244a7fd32d24c432f4e1371aa44e1911f2e800e\"\ncode = src.decode()\nfirst = code.index(\"namespace Goto\\n\")\nlast = code.index(\"namespace Goto\\n\\n-- The unitary divisor\",first)\naudit = \"\"\"theorem checked_bound (r a b : Nat) (y : Nat → Nat) (ha : 0 < a) (hab : a < b)\n    (hy : ∀ i < r, 1 < y i) (hmy : ∀ i j, i ≤ j → j < r → y i ≤ y j)\n    (hbal : b * Goto.rangeProduct (fun i => y i-1) r = a * Goto.rangeProduct y r) :\n    a * Goto.rangeProduct y r < (a+1)^(2^r) :=\n  Goto.nielsen_bound Goto.productComparison_nat r a b y ha hab hy hmy hbal\n#print axioms checked_bound\n\"\"\"\nPath(sys.argv[2]).write_text(\"import Std\\n\\n\" + code[first:last] + audit)\n",
  "reference": "Pace P. Nielsen, Odd perfect numbers, Diophantine equations, and upper bounds, Lemmas 1.2 and 1.4, doi:10.1090/S0025-5718-2015-02941-X.",
  "full_check_url": "https://github.com/tharunekam/math-work/actions/runs/47487761253",
  "same_arithmetic_in": {
    "commit": "3700edde381e9405433f18358ab514734c1f33bf",
    "source_sha256": "01583e0dd50356646c12256d7df72e5eae783c0bf3a3aa79b5490892d53d8e03"
  }
}
```
