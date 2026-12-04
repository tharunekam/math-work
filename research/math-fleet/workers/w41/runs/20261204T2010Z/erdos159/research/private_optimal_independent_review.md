# Independent review of private-optimal exchange balances

Reviewer: worker w41 upstream-audit research lane. Reviewed `lex-private.md`
and the formulas implemented by `lex_private_check.py`. This is a hand
review, not a Lean check. No additional tests were run by this reviewer.

## Conclusions

The derivations in §§1--6 pass under their stated hypotheses. The scope
limitation in §7 is correct: neither a positive private-root fraction nor
control of all-zero or larger mixed supports has been proved.

1. **Exact fiber update.** The only old anchor newly outside is `v`, and it
   contributes solely to the new root `x`. For every other outside vertex,
   the new support removes `v` and adds `x` precisely when adjacent to it.
   This gives both stated update identities with no omitted vertex category.
   The clique property of the old private fiber gives the second identity.

2. **One-swap balance.** C4 exclusion bounds both eligible pair gains and
   old private losses by one per surviving root. A singleton that both loses
   and gains remains positive and is correctly omitted from `Loss`. Paired
   fibers stay positive. Thus `Delta rho = |Gain|-|Loss|` is exact. Primary
   optimality proves L1; the secondary objective is required only for L2
   when the primary score ties.

3. **Mixed trace capacity.** Avoiding mixed two-support vertices correspond
   exactly to the zero-root gains, one per pair by C4 uniqueness. The sum of
   singleton losses is bounded by the directed representative-to-singleton
   edge count. An edge between two singleton representatives has two
   orientations, so replacing this budget by `e(H)` is invalid. The given
   C7 example attains `|M_0|=2e(H)` and confirms this issue explicitly.

4. **Combined charging.** Near-representative vertices from both `Q_J` and
   `M` share one injective singleton-root charge map: two recipients at the
   same root would share that root and its representative as two common
   neighbors. A paired private fiber cannot receive such a charge. Remaining
   all-positive vertices use the earlier edge injection; remaining mixed
   vertices use L1. Therefore the displayed `s+e+directed_budget` and
   `s+3e` estimates follow. The note correctly does not assert the stronger
   unproved `s+2e` estimate.

5. **Secondary-objective example.** In the five-vertex triangle with a
   length-two attachment, the two indicated maximum sets have scores `(2,2)`
   and `(2,3)`. This verifies that a tie-case total-private comparison is not
   available from the primary objective alone.

6. **Zero-only equal exchanges.** Removing only zero-private roots removes
   no old positive root. Each distinct inserted vertex receiving a leaf
   from the removed set becomes a new positive root. Primary optimality
   bounds these new positives by lost surviving positives. A fixed old
   representative cannot itself be inserted, since its old positive root
   survives and is adjacent to it; if that root loses its entire fiber, the
   representative must acquire a neighbor in the inserted set. Both parts
   of the stated restriction are sound.

These estimates also remain valid with only primary private-root optimality
whenever L2 is not used. The note states that distinction explicitly. The
independent criticality investigation shows why adding edge-criticality alone
does not supply the missing mass hypothesis: every maximum set of
`C_(2k+1)`, `k>=3`, has only two positive private roots, despite every edge
being alpha-critical. Any proposed hard-case improvement must retain the
additional properties actually derived for that hard case.
