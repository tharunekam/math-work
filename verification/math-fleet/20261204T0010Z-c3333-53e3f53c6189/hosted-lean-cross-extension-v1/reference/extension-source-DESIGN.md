# Constructive extension: reserved-binder repair V2

This is a bounded design and an **uncompiled nine-theorem helper source**. It
does not modify the sealed weighted-network packet. In particular, it does not
assume that the currently running weighted soundness job has passed.

## Minimal V2 repair

The actual weighted-network V1 run rejected the plain binder `variable` as a
reserved token. The same spelling occurred in this separate, uncompiled helper.
V2 renames each code occurrence of that binder and its uses to the fresh name
`idx`. Every comment and every other source byte is unchanged. All nine lemma
names and mathematical statements/proof bodies are preserved up to that
capture-free identifier rename. `REPAIR.json` and `source.diff` record the exact
occurrence count and affected lines. This is a syntax repair, not a Lean result.

## Generic local construction

`CrossExtension35Review.lean` imports only the already checked
`SignedGateAssembly35Review`. Its `writeFresh` function replaces the two next
allocator IDs, `bound + 1` and `bound + 2`, with specified sum/carry bits. It
retains the old assignment at every other variable.

The proposed lemmas prove the fresh output values, agreement at every ID at
most `bound`, preservation of signed-literal truth, and preservation of any
earlier CNF formula whose variables are all at most `bound`. The formula lemma
uses the cached pinned `CNF.eval_congr` API.

`freshHalf` writes XOR and conjunction. `freshFull` writes three-input parity
and majority. The corresponding extension lemmas use the checked signed-gate
equivalences to prove that the new gate holds while every earlier variable
keeps its value. The only input hypotheses are bounds on the input IDs.
Input variables may repeat, and either polarity is allowed independently.
There is no distinctness or injectivity premise for the inputs.

The ninth lemma characterizes the seven Boolean bits with weighted value 3.
Its proof enumerates the 128 Boolean cases with ordinary `decide`; it makes no
call to the weighted-network source and assumes no geometric fact.

## Actual allocator facts

The exact first network's gate ledger contains 66 consecutive gates. For
zero-based gate index `j`, define `b_j = 9150 + 2*j`.

| Item | Exact value |
|---|---|
| First allocator bound | 9150 |
| Number of gates | 66 |
| Gate `j` outputs | `b_j + 1`, `b_j + 2` |
| Gate `j` inputs | Their absolute IDs are at most `b_j` |
| Final allocator bound | 9282 |
| Fresh IDs written | Exactly 9151 through 9282 |
| Boundary input IDs | 1082 through 1150, all at most 9150 |
| Final low-to-high output bits | 9217, 9251, 9267, 9275, 9279, 9281, 9282 |

`allocation-check.json` records a fresh deterministic check against the pinned
ledger and the already selected concrete gate records. This is executable data
evidence, not a Lean proof of the 66-step construction.

## Concrete construction and invariant still to formalize

Start with any Boolean assignment `x` on natural-number IDs. Let `a_0 = x`.
For each actual ledger gate `j`, apply `freshHalf` or `freshFull` to `a_j`, using
the saved signed input literals and bound `b_j`. This deterministically defines
`a_(j+1)`. No choice of output bits is needed.

The required induction invariant after `j` steps has three parts:

1. `a_j` agrees with `x` at every ID at most 9150.
2. All preceding `j` instantiated gates hold under `a_j`.
3. Every variable in those preceding gate formulas is at most `b_j`.

For the successor step, the bounded input IDs permit the local extension lemma.
The new assignment satisfies the current gate. `writeFresh_formula` preserves
each earlier gate, because its variables are already allocated. The new gate
uses only its old inputs and the two current output IDs, so the support bound
advances to `b_(j+1) = b_j + 2`. Agreement with the original boundary assignment
is transitive through the local preservation theorem.

This still needs an actual Lean definition of the finite fold and a proof of
its invariant. It also needs the finite allocator/input-bound certificate and
the corresponding clause-support bound tied to the exact saved gate list.
Those obligations are not present in the generic helper and are not assumed
to have been discharged by the Python allocation check.

## From an input count of 3 to the seven saved units

After the 66-step invariant is proved, let `y = a_66`. Then all 66 gates hold
under `y`, and the 69 boundary values agree with `x`.

If the separately prepared weighted soundness module passes its actual Lean
check, its `cross_gates_conservation` theorem will give
`crossInput0 y = crossOutputValue y`. Boundary agreement gives
`crossInput0 y = crossInput0 x`. Therefore an input hypothesis
`crossInput0 x = 3` forces the weighted output under `y` to equal 3.

Apply `seven_bits_three_iff` to the seven actual output values. It forces
variables 9217 and 9251 to be true and the other five output variables to be
false. The separately prepared `cross_units_iff` theorem will then imply that
all seven saved units hold. Combining gate satisfaction with unit satisfaction
through `CNF.eval_append` and `cross_formula_eq` gives the exact 903-clause block.

The concrete target for that next proof is the following statement, which is
**not yet implemented or proved in this preparation**:

```text
For every boundary assignment x with crossInput0 x = 3,
construct y such that
  y agrees with x on every variable at most 9150, and
  crossFormula.eval y = true.
```

The existing soundness direction would then give the corresponding local
existence equivalence for this one block. Neither direction supplies the
physical interpretation of its 69 input variables.

## Dependencies and execution status

The generic source depends on the exact checked signed-gate source SHA-256
`476a78faecb4e67ba4836b6d0e5242750a40ddc5f885eaef35294283cf1e91db` and its
existing CounterGates/Encoding/Sinz/Geometry dependencies. Its nine new lemmas
have not run in Lean and have not received an independent source review yet.
No resource claim is made.

The later concrete composition will additionally require the exact reviewed
weighted source SHA-256
`cf4a0b0131c9ea901aa1dcdf904474d6ace0f697153ce33a966435bf0c1e7730`, its actual
successful hosted result if obtained, and the 66-step invariant above. The
earlier soundness run 47276293475 at commit
`f1880e92b3cf549c1e68fd2dd20cb25f9625646b` failed on the invalid binder.
The separate weighted V2 packet repairs that binder; no successful revised
result is presumed here.

No other counter network, full-CNF extension, geometric interpretation, kernel
refutation, full-target result, official acceptance, or lease change is claimed.
