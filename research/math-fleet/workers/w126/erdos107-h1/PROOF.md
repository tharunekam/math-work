# Two positive orientations in the 16-point Erdős–Szekeres reduction

Paulo Geyer’s reduction partitions orientations of triples of 16 ordered points. This proof addresses the branch in which the triples `(10,11,12)` and `(7,9,10)` both have positive sign. The parent already prescribes five other signs. The exact registered hypotheses include the four-point packet condition, the absence of a positive monochromatic five-set, the presence of a negative monochromatic five-set and the absence of a negative monochromatic six-set.

The conclusion asks for two increasing chains with common first and last vertices. The signs of consecutive triples must be negative along the first chain and positive along the second. The required sizes are either (4,4) or (5,3).

## Proof

Associate one Boolean variable with each increasing triple. For every increasing quadruple, require its four triple signs in lexicographic order to have at most one change. Equivalently, no three of those four signs alternate. These are precisely the packet clauses. Repeatedly applying the four-point condition shows that a chain of five consecutive positive turns gives a positive monochromatic five-set. The same argument on six vertices turns a chain of negative turns into a negative monochromatic six-set. Thus the respective chains are forbidden under the hypotheses.

For each pair of endpoints, introduce Boolean variables that record the existence of chains of the lengths and signs needed for the conclusion. Each explicit chain forces the corresponding endpoint variable. If the conclusion fails, the negative and positive endpoint variables for either prescribed pair of lengths cannot both hold. Together with the seven fixed orientations and the forbidden monochromatic chains, these implications give 35,751 clauses over 1,040 variables. Assigning the actual geometric meanings to the auxiliary variables would satisfy every clause if the conclusion were false. The implementation reuses the W40 geometric definitions and W93's verification of the encoding. The fixed orientations, search and replay data are specific to this branch.

The resulting formula is unsatisfiable. Each learned clause in the certificate is proved by assuming its negation and using earlier clauses to propagate unit literals until a clause has no remaining literal. The final learned clause is empty. The seed-19 certificate uses 6,708 geometric clauses and 6,508 learned clauses. Its checked trace has SHA-256 `305a2e67ea2b89150ee86edc2510e438a1236cf5a7fa2e4f6e59062d0331a7b2`. The H1 input formula has SHA-256 `6348bd141690d28532df0e78a9156add3f7bec634fd133fada1257ca56131613`.

The compact source reconstructs its unit propagation steps and checks them inside the proof. The 330,474-byte version stores the learned clauses and constructs occurrence bit sets to find unit clauses. An independent replay checked all 6,508 learned clauses. A second implementation uses a different elimination trace and stores small pools of antecedents. Both implement the same registered conclusion.

## Checks and scope

The deletion witnesses in `deletions/` assign truth values satisfying all geometric clauses that survive removal of each individual vertex. The bit sets and Python checker reproduce that calculation for all 16 choices. The second checker discards the auxiliary variables and tests the geometric conditions directly. Every 15-point orientation satisfies all 1,365 packet conditions and the surviving fixed signs. Each has a negative monochromatic five-set (56 to 145 such sets per witness), no positive monochromatic five-set, no negative monochromatic six-set and neither pair of joined chains. Thus every one-point deletion admits an abstract orientation counterexample to the correspondingly restricted statement.

The large explicit-hint source is a research checkpoint. The immutable static-check and numerical receipts for the two compact candidates are in `receipts/compact-preflight.json`. Consult the relevant official Lean verdict and the upstream proof path for kernel acceptance and landing status.

## Why both chain alternatives and both exclusions matter

The four orientations in `sharpness/orientations.json` encode the 560 increasing triples in lexicographic order, with the first triple at the least significant bit. The standard-library checker in `sharpness/check.py` enumerates all 1,820 four-point packets, all five- and six-element subsets, and all pairs of endpoint-sharing chains. It checks all seven fixed signs for each witness.

| Orientation | Positive five-sets | Negative five-sets | Negative six-sets | Endpoint pairs for (4,4) | Endpoint pairs for (5,3) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Only the (4,4) conclusion holds | 0 | 250 | 0 | 8 | 0 |
| Only the (5,3) conclusion holds | 0 | 14 | 0 | 0 | 4 |
| A positive five-set is permitted | 3,114 | 1 | 0 | 0 | 0 |
| A negative six-set is permitted | 0 | 3,799 | 6,165 | 0 | 0 |

The first two colorings meet every registered hypothesis, so neither disjunct alone follows. The last two colorings satisfy every hypothesis except the indicated exclusion and have neither joined configuration. Each exclusion is therefore necessary. The counts in the last two columns count endpoint pairs that admit a witness. Different chains on the same endpoints contribute once. Run `python3 sharpness/check.py sharpness/orientations.json` from this directory to reproduce all counts and one witness for each nonempty class.

[Registered H1 statement](https://www.lefttosolve.com/p/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H1) · [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/168678)
