# Universal arithmetic and constructive extension

This is a mathematical explanation of what the exact network ledger and
coefficient audit establish. It is not a Lean theorem or a kernel certificate.

## Boundary of the statement

Let `x` be any Boolean assignment to variables 1 through 9,150. These are the
variables that exist when the actual saved interface builder creates its one
`CounterCNF` instance. Every initial literal of every observed binary sum
network refers to this range, as checked by the audit.

Let `B(x,y)` be the conjunction of the actual base-CNF clauses 60,494 through
75,228, where `y` assigns the fresh variables 9,151 through 11,258. The exact
clause partition consists of 14,224 gate clauses, 103 exact-sum units and 408
area-residue blockers; there are no other clauses in `B`.

Define the arithmetic predicate `P(x)` as follows:

1. The 69 cross-hole variables sum to 3.
2. In each quadrant, the 64 interface-footprint coverage variables sum to a
   number congruent to 1 modulo 5.
3. For each quadrant and each of its four signed axes, the sum of covered-cell
   score coefficients plus the score-group variable coefficients equals 1.

The exact maps and coefficients in these predicates are recorded in
`networks.json`; the sixteen signed predicates are stored after their constant
target shifts. The argument below gives

```text
for every boundary assignment x,
  (there exists an auxiliary assignment y with B(x,y)) iff P(x).
```

This statement does not assert that any physical packing supplies `x`, that
the earlier 60,493 clauses are satisfied, or that such an `x` exists. If a
boundary assignment does satisfy the earlier prefix and `P`, the constructed
extension satisfies the entire exact base formula.

## 1. Signed substitution into primitive gates

For a signed literal `l`, use `value(l)=x_l` when `l>0` and
`value(l)=1-x_abs(l)` when `l<0`. Each value is a Boolean bit.

The recorded clause list for every gate is exactly the frozen half- or
full-adder schema with its input placeholders replaced by these signed
literals and its two output placeholders replaced by distinct fresh positive
variables. The audit compares the actual lists literally, so it includes
complemented and repeated inputs.

Substituting identical Boolean expressions for two input placeholders does not
invalidate a universally quantified gate equivalence. For example, a gate
receiving `[-v,-v,w]` is the full-adder schema evaluated at the three input bits
`(1-x_v,1-x_v,x_w)`. Its arithmetic relation remains

```text
(1-x_v) + (1-x_v) + x_w = x_sum + 2*x_carry.
```

The primitive schemas characterize parity as the sum bit and the two-input
conjunction or three-input majority as the carry bit. Consequently, satisfying
the instantiated gate clauses implies that gate's arithmetic relation. In the
other direction, assigning these particular parity/carry values satisfies the
schema for every tuple of input values. The six source proofs in
`CounterGates35Review` express these local facts but remain uncompiled.

## 2. Structural occurrence accounting gives the correct weights

At the start of a sum call, place every initial signed-literal occurrence at
level zero. Keep duplicates as separate occurrences. The audit replays the
recorded gates using this occurrence multiset.

A gate must consume only available inputs from one level `k`. It creates a
sum occurrence at `k` and a carry occurrence at `k+1`. Its arithmetic relation
is multiplied by `2^k`. This makes both output contributions have the same
weights they will have if used by subsequent gates:

```text
sum output weight = 2^k
carry output weight = 2 * 2^k = 2^(k+1).
```

The final multiset must be exactly the output-bit vector with position `i` at
level `i`. This is checked independently of evaluating the original reduction
loop's arithmetic result. It rules out dropped inputs, reused occurrences,
omitted carries and incorrect bit positions in the observed networks.

## 3. Exact integer-coefficient telescoping

Write each gate relation with zero on the right:

```text
R_g = sum(input literal values) - x_sum - 2*x_carry.
```

Expand negative literals as `1-x` and accumulate `2^level(g) * R_g` over all
gates. An intermediate variable appears negatively when produced and positively
when consumed at the same weight. All 1,977 such intermediate coefficients
cancel across the 21 networks.

The executable audit compares the full coefficient map, including its constant,
to the directly constructed expression

```text
sum(initial signed-literal occurrences)
  - sum_i (2^i * value(output_i)).
```

Their difference is identically zero, not merely zero on observed or sampled
assignments. This equality holds as an integer polynomial in all variables.

If a Boolean assignment satisfies the gate clauses, every `R_g` is zero.
Therefore each network's output integer is exactly its initial signed-literal
sum.

## 4. Soundness of the actual suffixes

The exact-sum units fix each output bit to the corresponding bit of the target.
Their literal signs and row order are checked directly. Thus the cross network
has input sum 3, and each signed network has input sum 25.

Every signed network has 24 negative input occurrences. Expanding them gives

```text
input sum = 24 + signed weighted score sum.
```

The recorded coefficient check verifies that the signed weighted score sum is
precisely the coverage/score-group expression in `P`, including repeated
variables for coefficients of magnitude greater than one. Hence input sum 25
is equivalent to signed weighted score sum 1.

Each area suffix contains exactly the clauses that forbid the seven-bit output
vectors representing residues other than 1 modulo 5. A clause for a forbidden
vector is false exactly at that vector. Satisfaction of all 102 blockers per
area network therefore forces its represented output integer, and hence its
input coverage sum, to have residue 1.

These conclusions give `B(x,y) -> P(x)`.

## 5. Constructive extension from a valid boundary assignment

Suppose `P(x)` holds. Traverse the actual gate ledger in its recorded order.
Every gate input already has a value: it refers either to a boundary variable
or to an earlier gate output. The audit checks this topological property and
checks that the two output IDs are fresh and distinct.

For each gate:

1. Evaluate its signed input literals as Boolean bits, retaining duplicates.
2. Let `t` be the ordinary integer sum of those two or three bits.
3. Set its fresh sum output to `t mod 2` and its carry output to `floor(t/2)`.

Both outputs are bits, and the primitive schema is satisfied by this choice.
Freshness means these assignments cannot overwrite a boundary value or an
earlier auxiliary value. All 2,108 auxiliary variables occur as exactly one
recorded gate output, so this procedure assigns the full auxiliary range.

The telescoping identities then show that the output vector of each network
represents its actual input sum. For the cross and signed networks, `P` fixes
that integer to the exact target. Uniqueness of a binary representation of
fixed width gives each required output bit, so all 103 units hold. Every
observed target is within the represented range, and no output position is
missing.

For an area network, `P` says the represented integer is 1 modulo 5. Its output
vector therefore differs from every forbidden vector, so each of its 102
exclusion clauses has a true literal.

The gate output ranges of all networks are disjoint, and all networks' boundary
inputs lie in the original 1–9,150 range. The constructions therefore combine
into one auxiliary assignment `y` satisfying every clause of `B`. This gives
`P(x) -> exists y, B(x,y)`.

## Formal status and remaining obligations

The exact executable audit establishes the source identities, gate
instantiations, occurrence accounting, coefficient cancellations, output units
and residue blocker lists used above. It does not turn this mathematical
argument into a Lean proof. The local gate sources and a future network
composition theorem still require real elaboration and kernel checking.

The packing-to-input interpretation is a separate proof layer: physical
coverage and holes, catalog selectors, score-group meanings, area congruences,
signed balances and hole budgets must supply the antecedent `P(x)` while
satisfying the earlier prefix. The larger strengthened C3333 formula and the
other budget orbits have additional obligations beyond this exact binary
suffix.
