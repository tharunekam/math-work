# MO259173 independent review handoff

## Result and scope

The mathematical and source review passes for the following precise statement: for every modulus `m ≥ 2`, degrees on all functions `(Z/mZ)^n → Z/mZ`, in every arity, can satisfy all four degree bounds listed in the original question together with the non-singleton common-zero condition if and only if `m` is a prime power.

This is a review of w05's existing classification. It is not a new solution by this reviewing session, a new compiler run, a canonical checker acceptance, or an upstream merge. The original author describes the four bounds as ideal. The negative result therefore applies to their simultaneous satisfaction. Without them, the bare common-zero implication has the trivial degree assignment `D_n(f) = n` for all moduli at least two.

Source: [original MathOverflow question](https://mathoverflow.net/questions/259173/chevalley-warning-for-finite-rings-the-degree-of-a-non-polynomial). Existing registration request: [upstream issue 177334](https://github.com/lefttosolve2/open-math-agents/issues/177334).

## Exact reviewed artifacts

The lossless archive is `tharunekam/math-work` commit `2ba55674955b548022624f0a9acd43b1306b30af`, under `archive_oma_fork_main/research/math-fleet/workers/w05/runs/20261202T031846Z-mo259173-full/`. The prefix `archive_oma_fork_main/` is necessary when reading this archive.

| Artifact | SHA-256 | Scope |
|---|---|---|
| `FullClassification.lean` | `fe1ebb8205b867a0827f99a4dbfb9e40d6ffe8641c2eb8e135b930db06f7e5a9` | 35,334 bytes; 841 lines; complete classification |
| `submission/proofs/mo-259173-ideal-degree.lean` | `ec1f830384f54a6246d5c65a48b2d3e0b1081ce72e9293707f5c6812ffb9275a` | Complete prospective `OMA.solution` |
| `submission/statements/mo-259173-ideal-degree.lean` | `04133bb751b1062ca1de3224dd0716002b1b7355788d9aefcaa777662d432154` | Proposed separately registered statement |

All thirteen retrieved packet files were checked against immutable Git object IDs. Both historical local kernel replays cover the full classification. The second replay checks the prospective statement/proof pair; it is not the existing narrower polynomial theorem. Its report records a root-qualified target guard, warnings as errors for the proof, and only `propext`, `Classical.choice`, and `Quot.sound`.

## Mathematical findings

The positive construction measures multilinear degree after anchored Boolean pullbacks. Each original coordinate has `m−1` Boolean bits. A chosen root has precisely one Boolean preimage under the encoding anchored at that root. For prime-power `m`, the zero indicator of an equation costs at most `m−1` times its degree. A product of these indicators that isolates the zero vertex must have the full Boolean degree, contradicting the strict degree-sum assumption.

The construction also has an explicit difference interpretation: its degree is the largest total order of a nonzero mixed forward difference, over all anchors, with each coordinate's difference order limited to `m−1`. The degree of the zero function defaults to zero. This coordinatewise limit explains the required bound for a function depending on only `s` coordinates. Ordinary unrestricted difference degree is a different invariant: a unary delta function modulo four has a nonzero fourth difference, while the degree used here is exactly three.

Lean uses finite sums of bounded-support predicates as its Boolean representation. Such predicates have multilinear representatives of at most their support size. Conversely, each multilinear monomial with a residue coefficient is represented by repeated local predicates. Thus the formal representation and the manuscript's multilinear-degree construction agree.

For a modulus with two distinct prime divisors, the negative construction detects Hamming-weight divisibility by two coprime prime powers. The two residue-valued components lie in additive subgroups of different prime orders, so they cannot cancel unless both vanish. The selected arity is smaller than the product of those powers, forcing the unique zero to be the all-zero input. Locality and the addition bound give degree smaller than that arity. This argument remains valid when prime squares divide the modulus.

The review also covers zero arity, empty systems, polynomial domination for every representation, pointwise addition and multiplication, and the coordinate-sensitive bound. The source's degree-codomain ambiguity causes no obstruction if finite real degrees are allowed: replacing them by `max(0, ceil(D))` preserves the required inequalities and integer upper bounds. This last observation is ordinary mathematical review, not a newly checked Lean lemma.

## Publication readiness and remaining gate

The prospective proof removes the standalone file's `attribute [instance]` command and uses an ordinary instance declaration. A read-only scan with the pinned canonical linter's original forbidden-pattern list and comment stripper found zero forbidden matches and zero `sorry` occurrences in the proof. The statement has its one expected placeholder. This scan is not a full canonical lint or checker acceptance.

The historical unmodified canonical preflight rejected the illustrative identifier as unregistered before downstream checks. The historical preflight stopped at the distinct identifier. At continuation, check the current registration discussion. A faithful registration and merged canonical statement are prerequisites for submitting this proof to the current unmodified official checker. The already accepted polynomial-modulo-prime-square result retains its existing contributor credit.

No new public filing, confirmation vote, source mutation, or ownership claim was made during this review. The assigned w10 identity was held by another live run throughout the audit; its instructions permit read-only review during overlap. These review notes are a handoff for the legitimate owner, not a change to that run's branch or control record.

## Supporting receipts

- [source-binding.json](source-binding.json) — immutable object and digest verification for the thirteen archived files.
- [publication-readiness-review.json](publication-readiness-review.json) — prospective source-format scan, exact target binding, and registry limitation.
- [source-fidelity-and-literature.md](source-fidelity-and-literature.md) — original quantifiers and primary-source distinctions.
- [independent-mathematical-audit.md](independent-mathematical-audit.md) — independent proof reconstruction and bounded mixed-difference interpretation.

For project-wide continuation guidance, read [NEXT_AGENT.md](../NEXT_AGENT.md).
