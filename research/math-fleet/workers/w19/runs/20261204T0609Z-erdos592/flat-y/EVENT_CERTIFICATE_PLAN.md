# Formal certificate boundary and constructor proof decomposition

## What the event certificate checks

`W19EventModel.Event` consists of a `W19ClockTraps.Move` and a natural gap.
The move contains the actual owner and two incident mask bits. `ClockLegal`
walks the exact list, checking `W19ClockTraps.Legal` at its current clock;
`runClocks` applies the original `advance`, including the original terminal
owner permissions. The terminal triple can have three different coordinates.
For a pair with first-profile length n+1 and second-profile length n, the
terminal clock is `2*n+3`, as in the executable finite model.

For an owner, `ownerTrace` filters the common word by owner without changing
order. The certificate must exhibit `ownerTrace = first :: rest`, with first
gap zero. The `rest` event gaps are exactly the physical gaps between
consecutive retained leaves; they must all lie in `[1,K]`.

For each mask bit, a `MarkedSubsequence` is an order embedding from the
required number of marks to the actual trace indices. Its range is exactly
the set of indices whose actual mask bit is true, in both directions.
`RealizesProfile` checks the maximum of the actual physical gap vector
between every two successive marked indices. Thus the witness cannot drop
an inconvenient mark or realize the two incident pairs on separate trees.

The soundness theorem obtains a path in the independently defined
`W19ClockTraps.Runs` relation and three canonical nested partition hierarchies,
one per actual owner trace. On each hierarchy, the two sets of marked gaps
first merge at exactly their required levels. The positive lower and finite
upper bounds give singleton bottom and common top blocks. Applying the
existing `W19GapTreeRealization` theorem also yields the joint eligible-gap
criterion for both actual marked subsequences.

## Proof obligations for S, U, and five phases

The event soundness interface does not declare these ordinary constructions
kernel-certified. Each constructor still has to produce a `Certificate`.

1. **Define the event blocks.** Represent a finite interval of consecutive
   pair indices by `List.ofFn`, with a directly specified owner/mask/gap at
   each index. Use append for phase boundaries. The first retained event
   of each owner must carry zero; physical gaps of later events must be
   positive. The definitions must retain unstarted and exhausted suffixes.
2. **Prove each block's clock transition.** Induct on the block length,
   using the actual `Ready`, `Cuttable`, `Legal`, and `advance` operations.
   Record its exact starting and ending clocks, including exceptional
   shared last cuts. Compose blocks with `runClocks_append` and
   `clockLegal_append`. The S/finish-tail formula must explicitly release C
   before the remaining AB suffix. U's two final A cuts are shared instead.
3. **Compute the three owner traces.** Distribute the owner filter across
   concatenation. Identify the first event and tail and prove the gap bounds.
   The union of the two mask selections is already checked by clock legality;
   no unmarked retained event is silently admitted.
4. **Enumerate each mask's marks.** Give the strictly increasing indices of
   its marked events and prove that their range is exactly the true mask
   set. Mathlib's `Finset.orderEmbOfFin` and `range_orderEmbOfFin` can turn
   a count proof for the filtered true-mask finset into the required order
   embedding. For symbolic constructors a direct piecewise index map may
   simplify the interval calculations. In either approach equality of masks
   must be proved on the actual filtered trace.
5. **Check all six profiles.** Non-host intervals have one direct prescribed
   gap, or flat gaps whose maximum is that height. For each host interval,
   split its physical gaps across the documented phases, show each gap is
   at most the target, and exhibit a gap attaining it. This matches the
   two clauses of `W19HeightConstraints.Realizes`; its `sup_eq` theorem
   yields the exact maximum. In five phases there are four A host identities
   and two B hosts, plus the C crossings if Y is nonconstant. Distinguish
   a seeded host from one whose attaining gap occurs at closure.
6. **Assemble and apply soundness.** The exact word, three clocks, and
   three owner certificates give `Certificate.sound`. For a full arbitrary-
   length result, prove the index-selection case split separately and apply
   the appropriate constructor theorem. A finite collection of sample words
   does not discharge any universal block or case-split obligation.

This decomposition is finite-model only. Translating the checked static
word into an adaptive interleaving strategy remains a separate mathematical
theorem, including causal header selection. No such implication is assumed.
