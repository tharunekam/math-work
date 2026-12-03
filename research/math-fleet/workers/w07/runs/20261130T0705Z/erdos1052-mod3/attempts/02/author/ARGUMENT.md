# Exact modular-parity proof for Erdős 1052 H1

## Target and scope

The candidate proves only
`Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2.R3.H1`.
Its first and only import is the exact merged reduction module, and its only
theorem is `OMA.solution` with the exact named H1 type.

The immutable source pin is main
`8f25765fb90e6a449159638d3082a1cd62b03583`; the reduction's Git blob is
`eafb101422076057818db4259acd1a3785e6e857`.
Admission subsequently inspected main
`56874291a02b0ae0984d9e390993087dd65f5ea4` at 07:22:33 UTC. The complete
comparison added only `proofs/oeis-a303429.R1.H1.lean`, leaving these sources unchanged.

The exact H1 is

```lean
∀ p e : ℕ,
  (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
  ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) →
    ¬ 3 ∣ 1 + p ^ e)
```

This statement quantifies over every natural base and exponent. In particular,
it does not assume that the base is prime or that the exponent is positive.

## Argument

For a base congruent to two modulo three, its square has remainder one.
Consequently every even power has remainder one: for any natural k,

```
p^(2*k) = (p^2)^k ≡ 1^k ≡ 1 (mod 3).
```

For an odd exponent e = 2*k+1, multiplication by one more factor of p gives
remainder two. Thus 1 + p^e has remainder zero and is divisible by three.
The first branch of the Lean proof destructures the Odd witness, proves these
two power-remainder identities, rewrites the exponent, and applies
`Nat.dvd_of_mod_eq_zero`. The concluding `omega` invocation combines the
remainder-two identity with the added one.

The nondivisibility half assumes divisibility for contradiction and obtains
`(1 + p^e) % 3 = 0` from `Nat.mod_eq_zero_of_dvd`. There are two cases.

- If p has remainder one, `Nat.pow_mod` and `one_pow` show that p^e has
  remainder one for every e. Adding one has remainder two, contradicting zero.
- If p has remainder two and e is even, the Even witness yields e = k + k.
  Ordinary natural arithmetic converts this to e = 2*k. The even-power
  identity above gives remainder one again, producing the same contradiction.

The proof uses ordinary arithmetic tactics and library lemmas; it does not
invoke any imported conjecture, sibling solution declaration, or new assumption.
The hosted axiom audit will independently determine the actual compiled
dependency set.

## Boundary and quantifier review

The exponent zero is included in both nondivisibility alternatives:
p^0 = 1, so 1 + p^0 = 2. The even witness may have k = 0; no argument cancels
k, divides by it, or assumes its positivity. The odd alternative cannot hold at
e = 0.

The base may be zero. Its remainder is zero, so both relevant antecedents are
false. More generally the target makes no assertion for bases congruent to
zero modulo three. It is important to preserve that exact scope rather than
silently replace H1 with a claim requiring primality.

The natural modulo identities concern the nonnegative integer p^e as an
arithmetic atom for `omega`; no bounded enumeration of p or e occurs.

## Source credit and integrity

The odd-power calculation is adapted from the existing H2 proof credited to
@dogaozden, file
`proofs/Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2.R3.H2.lean`,
Git blob `ab8cabd9ac8480fdfa3430b654f4e2c8ba1a3811`, at the same immutable
main pin. That source uses `Nat.pow_mod`, `pow_mul`, `pow_succ`,
`Nat.mul_mod`, `one_pow`, and `Nat.dvd_of_mod_eq_zero`.
The new proof supplies the residue-one and even nondivisibility branches and
does not import the sibling proof. Exact copies of the target reduction and
credited sibling are preserved under `sources/`.

The candidate was authored only after the root controller supplied the fenced
lease receipt: CONTROL revision 375, commit
`2e718f184b020e99f7dae141a2acb70cf1299dca`, worker w07 generation 5,
target generation 1, run `w07-proof-continuation-20261130T0705Z`.

## Verification and remaining work

`check_source.py` verifies the frozen candidate bytes, both source Git blobs,
the exact import and theorem type, the four declared target-reduction
hypotheses, and the unchanged standard linter's hash. It then executes that
unmodified linter and saves its actual JSON result. The `proofs/` entry is a
local symlink to the frozen candidate so the standard submission-relative
filename is checked without maintaining a second candidate copy.

The standard linter passed. This is a static source result, not a Lean
compilation or kernel-acceptance claim. Independent review and the actual
hosted Lean statement guard and axiom audit remain separate gates.

The reduction has four hypotheses. H2 and H3 already have proof files, but H4
remains open. Completion of this H1 does not prove H4, close the immediate
parent, or settle Erdős 1052.

## Revision 2: correct tactic sequencing after the first hosted check

The first frozen candidate, SHA256
`e29e2a62669165159e29c5d45f6166f202debc48dece422af9b9290937bfd52b`,
was checked in hosted run `46373841169` at source commit
`5e3c875119443bd1e3ba217b15247c4d7b1c6185` and was rejected. After its imports
built, Lean reported `No goals to be solved` at candidate lines 16, 22, and 35:
the preceding `rw` tactic had already closed the equality, so a subsequent
standalone `norm_num` was an error. Its resulting axiom report included
`sorryAx`; that failed elaboration is not an accepted proof.

Revision 2 changes only the sequencing in the six small modular calculations:
each pair `rw [...]` followed by `norm_num` becomes `rw [...] <;> norm_num`.
This is the sequencing used in the credited sibling proof. It applies the
normalization step to any remaining goals and also permits the rewrite step
to finish the goal completely. The argument, hypotheses, named theorem,
import, and library-lemma calls are unchanged.

The first source and its then-current metadata/checker files are preserved in
`revisions/failed-e29e2a62/`, together with a separate failure record. The
revised candidate is frozen at SHA256
`07100abc275e388dbfdbc3a17aafdb67f7457f58efea046fde6c377abc30e7c7`.
The source checker retains the controller's portability changes: `--repo` is
required explicitly, and the submission-relative lint input is compared by
its exact SHA256 rather than by symlink identity. The unchanged linter and
source-integrity check pass for revision 2; a new hosted compilation and axiom
audit are still required.
