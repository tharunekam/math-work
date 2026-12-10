# Independent review of the two registered E1052 candidates

Reviewer: `/root/index`, session `sess-20261209-2356-bee2`. This review used the four immutable sources in this directory and the canonical parent reductions at upstream `7ebe19fa7d2184871fe587921ecf02cd57f8a239`. The sources were recovered from the E1052 branch at `fcf4232665c0d6646e3cfbb0eda6b23a510952f6`.

**Result: no mathematical, signature, boundary or provenance defect found in the reviewed candidates.** This file is an independent source and arithmetic review. Fresh stock-check acceptance, allowed-axiom output, signed queue acceptance, and upstream publication require their own receipts; none is inferred here from older successful runs.

## Exact bytes and scope

The source paths and their SHA256/Git blob bindings are in `provenance.json`. Independently recomputing both hashes confirms all four original files, without source edits.

| Candidate | Role | UTF-8 bytes | Git blob |
|---|---|---:|---|
| R4.H2 catalogue | Reduction | 7,572 | `2374e0aebe6f58c8c4b070f5a76a8c3333ec7a8f` |
| R4.H2 catalogue | H1 proof | 6,536 | `da916c82f3654bd6841882d867524c71bfcde86f` |
| Level18 23-case sieve | Reduction | 2,613 | `3d8f0b7ed2372eaee944a85f790f7960df4c148c` |
| Level18 23-case sieve | H1 proof | 57,362 | `7cd943429ee2aade8c811824fd38e29bb981dcd6` |

The exact new reduction IDs are:

```
Erdos1052.erdos_1052.R2.H2.R1.H2.R4.H2.R1
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1
```

Each reduction is in `reductions/<ID>.lean`, and each proof is in `proofs/<ID>.H1.lean`. Both proof exports are exactly `OMA.solution : OMA.R_<ID with underscores>.H1`.

These are two registered reductions and two first-child proofs. Neither proves the original Erdős 1052 conjecture. Each leaves its newly stated H2 open.

## R4.H2 catalogue

The reduction has type

```lean
H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4.H2
```

Its H1 asserts the existence of an explicit finite recursive search, with its zero and successor equations, whose membership condition is exactly:

```lean
∀ slots B lower C : ℕ, ∀ ps : List ℕ, 0 < B → 3 ≤ lower →
  ((C, ps) ∈ search slots B lower ↔
    ps.length ≤ slots ∧ (∀ p ∈ ps, p.Prime ∧ lower ≤ p) ∧
    ps.Pairwise (· < ·) ∧
    C * (ps.map (fun p => 1 + p)).prod = B * ps.prod)
```

The proof uses standard `Nat.Prime`, strictly increasing supports, and ordinary natural-number products and division. Its argument is sound: for the least support prime p, every later prime q is at least p+2 because both are odd. Thus p+1 is coprime to every support prime, including p itself. The product balance forces p+1 to divide B. Positivity of B then gives p+1≤B, which justifies the finite search interval p<B. Cancelling p+1 gives the exact next coefficient `(B/(p+1))*p`, which is positive. Induction on the slot bound establishes both membership directions.

The empty support is handled explicitly: its only terminal coefficient is C=B, and it is included at every slot bound. The theorem deliberately assumes B>0; omitting that assumption would permit infinitely many balanced supports when B=C=0. The executable recurrence is still defined for all natural inputs, while its correctness statement has the appropriate positive-B domain. The lower bound can be even; primality and lower≥3 still ensure all selected primes are odd.

The reduction converts the original Finset support into its sorted list and back, proving exact product and cardinality identities. It preserves the original nonempty-support requirement with `x.2 ≠ []`. The original forbidden-prime, closure-set, divisibility, squarefreeness, valuation, multiplicative-order and rational-weight conditions remain intact. In particular, the common original hypotheses and exponent filters up to the support existential are byte-for-byte identical to the candidate's corresponding portion. The canonical parent Git blob is `f7e1afa1db209db34aa8dbc480226de513d3d223`.

The remaining H2 is a uniform finiteness assertion about the exponents for which the catalogue passes all original filters. Finite enumeration for each fixed slot bound and coefficient does not by itself settle that remaining H2.

## Level18 sieve

The reduction has type

```lean
H1 → H2 →
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1
```

The proved H1 assumes the canonical `Erdos1052.IsUnitaryPerfect n`, that 53 is the unique repeated odd prime, and `n.factorization 53 % 524288 = 262144`. It excludes the residues

```lean
n.factorization 53 % (2 * (262144 * d)) = 262144 * d
```

for every d in the exact list

```
9, 19, 37, 73, 107, 109, 113, 197, 281, 467, 827, 853,
1033, 1129, 1597, 1613, 1873, 2141, 2307, 2571, 3153, 3651, 3821
```

and for every d having a prime q with `q = 524288*d + 1`, `q % 53 = 2` and `9 ∣ q+1`. The listed d are integers, not all primes. The proof does not replace the unitary-perfect predicate or standard primality with a custom surrogate.

For the finite rows, a proved modular exponent identity transfers exact base-16 modular computations to divisibility by `53^(262144*d)+1`. The canonical unitary-factor lemma forces each prime seed into 2n. Successor paths then either force a square of an ordinary prime through one successor, or force that prime through two distinct simple-prime successors. The latter proof explicitly supplies the distinctness needed to multiply the two unitary factors. Either contradiction violates the premise that 53 is the only repeated odd prime.

The unbounded prime family is a separate mathematical proof. Since 53≡1 mod4 and 53≡5 mod8, quadratic reciprocity and q≡2 mod53 give `(53/q)=-1`. Euler's criterion therefore gives `q ∣ 53^(262144*d)+1`. The assumptions ensure q is different from 2 and 53. Its simple-prime successor supplies 9, making 3 repeated and giving the contradiction. The case d=0 cannot produce a prime q in the stated shape. The level18 residue premise is unused by the proof of the sieve itself; the proof is consequently stronger than the stated first child, without changing that child's interface.

After deleting only the added proved-sieve premise from the new H2, its text equals the original parent H1 verbatim. The original binary-exponent residue conditions, forced primes, and final least-prime bound are retained exactly. That canonical parent has Git blob `9fe347143a2c68bbd50233f7813a850b3d3ad1c0`. The remaining H2 still asks for a uniform bound on `(if 3 ∣ t then t/3 else t).minFac`, where `t = padicValNat 2 n / 2`, in the parent's residue class. It is not proved by this packet.

## Independent arithmetic replay

Run from the workspace root:

```sh
python run5/registered/review_candidates.py --out run5/registered/independent-review.json
```

The standard-library script independently checked all 66 full Lucas certificates using Python modular exponentiation. It recursively checked their prime factors and used exact trial division for all leaves, whose largest value is 937. It checked all 52 path vertices, all 23 exclusion rows, all 41 modular seeds, every successor edge, all terminal square supplies, and all distinctness conditions for two-path contradictions. No probable-prime oracle is used.

As an additional finite boundary comparator, direct prime-subset enumeration agrees with the catalogue for all B from 1 through 64, lower values 3, 4 and 7, and slot bounds 0 through 3: 768 comparisons and 1,317 cumulative accepted pairs. This independently exercises the empty support, both odd and even lower bounds, exact division and distinct-support handling. It is a finite comparator, not a substitute for the universal proof.

The arithmetic/source audit completed in approximately 0.04 seconds. No Lean builds or hosted jobs were launched by this reviewer. A source scan found no `sorry`, `admit`, new axiom, unsafe declaration, `native_decide`, custom syntax/macro, or option override in the four candidate files. The current stock axiom audit remains the authoritative check of elaborated proof dependencies.

## Provenance and publication boundary

The Level18 source retains credit to `@tharunekam` and `@rudyschnare-tech`, and explicitly credits W154's `Repeated53Levels` certificate arithmetic from blob `62df27658fd5c07e046fa9f7d20d6fa6e48c7708`. Session `sess-20261209-0342-53e6` repaired the module headers while preserving the credited proofs. Its original clean sequence is base `578b150be16eb022fc12e9d83cb7318afd74460c`, reduction commit `694b868ad567680c6ca7344474f34263ed060663`, proof commit `29ba855a1c0b0eb5a8d47fa0c0edf86d87c08cd1`.

The R4.H2 source retains the original stripped-equation and parent attribution to `@lettucrisp` and the other parent contributors, and identifies the preceding swarm five-factor cancellation argument. Its donor/stock handoff is session 5911, while the original registered enumeration scope was claimed by 5f75. The original candidate commit is `f01188aa490b25155ca27c9a4b63d0194e69f173`, with sole parent `34a8a29a5c113541a8c4a3c4e9ee1581d1376630`.

The audited ledger explicitly releases Level18 stock replay/publication at line 815, with no exclusive publication claim, and marks the R4.H2 catalogue pair OPEN for its two canonical verdicts at line 831. These are publication/verification scopes; the remaining H2 mathematical goals are separate. Newer current session ownership must be read from the live ledger before any remote action.

Historical run `48229237052` logs individual accepted verdicts for both Level18 files. Historical run `48229931239` completed a runner that asserts accepted verdicts and exact theorem/target/type for both R4.H2 files. Those runs bind the original candidate bytes and older canonical bases. They do not establish fresh current-check acceptance or an official signed queue receipt. Source recovery and this review made no remote changes.
