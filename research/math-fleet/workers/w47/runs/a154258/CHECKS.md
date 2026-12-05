# What has been verified

The registered statement is the universal assertion in statements/oeis-a154258.lean. The official upstream submission would go in proofs/oeis-a154258.lean. The root is open.

## Mixed-prime counting and modular exclusions, December 5 at 08:41 UTC

All 25 and then all 26 Lean modules compiled at the pinned toolchain. The archived checker output includes the exact source hash of each module, the individual exits and the printed axioms. The runs had respectively three and six source linter warnings. A subsequent check includes the warning fixes, the proposed prefix through 10180, the exact stride-six classification and the group-escape lemma. [25 modules](verification/hosted-472e4d0b.log) · [26 modules](verification/hosted-8dd14867.log) · [Expanded run](https://github.com/tharunekam/math-work/actions/runs/47500086829)

The eight finite searches for the fourth-largest odd prime, the nested period restrictions, and the recursive primality checks are archived with the independent executable. The complete parity-correct scan has reached 107 billion. [Fourth-prime receipt](weighted-cover/third-largest/independent/fourth-89.json) · [Complete interval receipt](interval/correct-parity-through-107b.json)

## December 5 receipts

The 19-module run on commit 4b17d5ba07d44afc43fa3874634299db76c7b76c passed with Lean 4.33.1. Every source hash and every reported axiom dependency are in the [full checker output](verification/hosted-4b17d5ba.log). The last module counts collisions below a numerical cutoff and proves the logarithmic bound on distinct outputs having more than one witness triple. The statements in this run are helper theorems for the registered conjecture.

The two numerical searches through 2200 and the three-position searches through 251 are finite computational certificates. Their conclusions concern prime factors of the step of an entire progression of counterexamples. Commands, source and checks are included with the [2200 exclusion](weighted-cover/RANGE-2200.md) and the [three-position lifting certificate](weighted-cover/second-largest/triples/b251.json).

## Latest complete check

All 14 modules in check-modules.sh compiled at dd24c2031d66d318aa58674463e335d88197fbd1. All exits were zero and there were no compiler warnings. The 32 printed declaration reports list only propext, Classical.choice and Quot.sound or subsets. See verification/hosted-dd24c203.log and verification/hosted-dd24c203.json for the complete checker output, exact command, versions, source and upstream hashes. [Hosted Lean check](https://github.com/tharunekam/math-work/actions/runs/47443877469)

The latest run also checks the two-prime support result, its Dirichlet corollary and the prime-divisor covering criterion, including invariance under changing exponents while keeping the same prime support and target residues. The official root statement, checker and catalog/toolchain pin were identical on canonical main at 8d5bc413b1bf65162cad4d10ebc62acbe4c46d10 and the original base.

## Lean support theorems

Lean 4.33.1, toolchain commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

* At source commit befc374ed5042479bb581b4f97f176c74b98a7f8, the hosted runner rebuilt CoverBridge, PeriodicHoles, Positive, Counting, RankLift, Orientation, Classification and LocalCriterion in dependency order. All eight exited zero with clean compiler output, and the axiom reports contain only propext, Classical.choice and Quot.sound or subsets. The stdout and machine-readable receipt are in verification/hosted-befc374e.*. [GitHub Actions run](https://github.com/tharunekam/math-work/actions/runs/47441212300)
* finite-certificate/receipt.json records a local pinned kernel check of the finite proper-divisor certificate theorem and a separate successful application to the text of the registered statement with the certificate and its bounds as explicit hypotheses. The generator refuses represented or out-of-domain inputs.

## Computations and mathematical arguments

* odd-search/both-100b.json and aggregate.py cover exactly 99,999,999,996 integers. All n from 5 through 100 billion were represented in the deterministic C++ searches. Individual receipts retain the parity, endpoints, segment counts and fallback populations. The scalar SymPy checks independently test selected windows. The 100-billion bound is computational.
* even-search/ contains the two-orientation census through 10 billion and independent checks of the 44 one-orientation inputs. Each is represented in the original problem. Orientation.lean checks two particularly restrictive examples.
* cover-sat/ contains three unsatisfiable finite prime-cover instances. The independent even-case verifier consumed all bytes and returned cover=0, nodes=990669, leaves=802821. finite-cover/ and lifting/ hold separate necessary conditions for a periodic obstruction. crt-search/ and height-smt/ record bounded searches on specific actual inputs.
* analysis/ contains the first-moment proof, the fixed-class density argument using Lee's second moment, and the sparse-class asymptotic. These analytic deductions have been independently reviewed at the level of mathematical arguments. The Lean progression criterion is in criterion/LocalCriterion.lean.

## Additional local kernel receipts

* finite-prefix/FinitePrefix.lean proves the exact pointwise representation predicate throughout the interval stated in finite-prefix/receipt.json. Its reflection proof checks the table of Fibonacci shifts and the primality decision procedure inside the kernel. The formally verified range is 5 through 3,012 inclusive.
* density/SupportDensity.lean verifies the finite Cauchy–Schwarz step that turns first- and second-moment inequalities into a lower bound on the cardinality of the positive support. The analytic first and second moment hypotheses must still be supplied to apply it.

The 24-prime obstruction searches and independent small cases are in cover-strengthening/. The 48 explicitly represented inputs at or above 10⁵⁰ and independently replayable primality certificates are in large-candidates/.
