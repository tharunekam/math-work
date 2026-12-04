# Verified Fermat compositeness filter

The two Lean modules in this milestone provide a fast, kernel-checkable
compositeness filter and a proof that the filter never rejects a prime.
They support pruning in a certificate checker; they do not prove the claimed
exponent-7 target by themselves.

## Stable interface

All declarations use namespace `Row6.FermatComposite`.

| Declaration | Exact purpose |
| --- | --- |
| `fastModPow a b m` | Compute `a ^ b % m` by repeated squaring with exponent halving. |
| `fastModPow_eq a b m` | Prove this equality for every natural `a`, `b`, and `m`, including `m = 0`. |
| `fermatWitness a p` | Boolean `1 < a && a < p && fastModPow a (p - 1) p != 1`. The inequalities are converted to Booleans with `decide`. |
| `no_false_composite a p hp` | Given `hp : p.Prime`, prove `fermatWitness a p = false`. |
| `fermatWitness_sound h` | Given a true witness, prove `¬ p.Prime`. |
| `composite235 p` | Disjunction of the guarded witnesses at bases 2, 3, and 5. |
| `composite235_no_false_composite p hp` | Given `hp : p.Prime`, prove `composite235 p = false`. |
| `composite235_sound h` | Given `composite235 p = true`, prove `¬ p.Prime`. |

The executable definitions and their modular-arithmetic specification are in
`FermatCore.lean`. Certificate data and computational proof modules should
import this lightweight module. `FermatComposite.lean` imports the core and
Mathlib's finite-field theorem to prove the filter soundness; the mathematical
soundness bridge can import this second module.

## Proof and provenance

The recursion is built on the existing
[`Nat.binaryRec`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/BinaryRec.lean).
That primitive divides the exponent by two at each step and uses its bit
length as the termination measure. Thus the executable definition avoids
recursion whose accessibility proof is indexed by the enormous numeric
exponent. At each bit, the previous residue is squared; an odd bit adds one
multiplication by the reduced base. The result of every multiplication is
reduced modulo `m`. The specification is proved by binary induction and the
natural-number multiplication-modulo identities.

For a prime `p`, the bounds `1 < a < p` imply `a.Coprime p`.
Mathlib's
[`Nat.ModEq.pow_card_sub_one_eq_one`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/FieldTheory/Finite/Basic.lean)
then proves `a ^ (p - 1) % p = 1`; substituting `fastModPow_eq` makes the
witness false. If either bound fails, the Boolean guard is already false.
The three-base soundness theorem follows by applying this result to each base.
These are standard Fermat-test mathematics and original Mathlib primitives;
this milestone supplies their executable packaging and integration interface.

Both source files set `autoImplicit` to `false`, so the declarations cannot
silently acquire unintended implicit variables. No source uses `sorry`,
`admit`, custom axioms, `native_decide`, or unsafe declarations.

## Computations checked by the kernel

Five numeric results were proved with `decide +kernel`:

| Input | Certified result |
| --- | --- |
| Base 2, candidate 15 | Witness is true. |
| Base 2, candidate 2047 | Witness is false. |
| Base 3, candidate 2047 | Witness is true. |
| Bases 2, 3, 5, candidate 1729 | Combined filter is false. |
| Base 2, candidate 18,446,744,073,709,551,615 | Witness is true. |

The soundness module also proves `¬ Nat.Prime 2047` directly from its base-3
witness. The last computation uses a 64-bit exponent and therefore exercises
the intended halving implementation on more than a small decimal exponent.
The 1729 computation is an explicit boundary of this filter: a false result
is inconclusive. Any search must preserve such candidates or handle them with
another independently sound rule.

## Verification

Exact environment: Lean 4.33.1, Formal Conjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`.

| Module | Lean cap | Wall time | Peak RSS | Axiom audit |
| --- | ---: | ---: | ---: | --- |
| `FermatCore` | 2,048 MiB, one thread | 5.348326 s | 888,756 KiB | Eight declarations: `propext`, `Quot.sound` only. |
| `FermatComposite` | 4,096 MiB, one thread | 4.950337 s | 2,460,760 KiB | Five declarations: `propext`, `Classical.choice`, `Quot.sound` only. |

Both commands exited zero with empty stderr and warnings treated as errors.
Each subprocess had an independent fifty-second wall-time limit. These are
the standard foundational axioms already used by Mathlib; there are no
unapproved axioms. `FermatCore.receipt.json` records the first verified
milestone. `FermatComposite.receipt.json` records both exact commands, source
hashes, object hashes, and complete axiom output.

An initial combined module with the finite-field import exceeded the 2 GiB
Lean cap before useful proof diagnostics. Separating the computational module
preserves the lightweight import boundary; the soundness module was then
checked in an explicitly coordinated 4 GiB window. This is a compilation
resource distinction, not a weakened theorem or a change to the trusted kernel.

## Reproduce in this workspace

```bash
source /workspace/scratch/0cb2449a39b6/lean-env/environment.sh
cd /workspace/scratch/0cb2449a39b6/math-work/research/math-fleet/workers/w43/runs/20261204T2012Z-erdos1052-e7/proof_composition
export LEAN_PATH=/workspace/scratch/0cb2449a39b6/audit/fermat-composite-build:$LEAN_PATH
lean -j1 -M2048 -DwarningAsError=true -o /workspace/scratch/0cb2449a39b6/audit/fermat-composite-build/FermatCore.olean FermatCore.lean
lean -j1 -M4096 -DwarningAsError=true -o /workspace/scratch/0cb2449a39b6/audit/fermat-composite-build/FermatComposite.olean FermatComposite.lean
```

The output directory already exists in this workspace. On another machine,
create an output directory, use the pinned toolchain/packages, and substitute
that path in both `LEAN_PATH` and the `-o` arguments. The actual bounded-run
commands and full outputs are preserved in the receipts.
