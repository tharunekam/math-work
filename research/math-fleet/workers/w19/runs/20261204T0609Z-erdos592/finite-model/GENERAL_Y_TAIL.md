# Finish-aware nesting with three arbitrary Y profiles

This extends the all-length flat-Y finish-tail construction developed by the sibling `lean_environment` worker. The extra C interval condition below is necessary for this particular construction when Y is not flat. The result concerns the synchronous finite event model; it does not claim an adaptive strategy simulation or a complete height-three classification.

Let a common nonempty X profile have length m, and let Y_AB, Y_AC, Y_BC each have length m-1. Thus all three pairs have m+1 first-owner cuts and m second-owner cuts. Assume m>=2. For indices 0<=q,p<m-1, suppose

1. `max X[:q] <= X[0]`;
2. `max X[1:] <= X[q]`;
3. `max Y_AB[:q] <= X[p]`;
4. `max X[p+1:] <= Y_AB[q]`;
5. `max Y_AC <= Y_BC[p]`.

Empty maxima are zero. The three Y profiles need not agree. Under these conditions a compatible schedule exists at every finite height and every finite length.

## Construction and turn permissions

A first makes a cut shared by AB and AC. Run BC through B's p-th cut and C's p-th cut. Mark C's p-th BC cut as its first AC cut too.

B starts its AB-Y sequence in the still-pending BC-X gap p, using an initial gap X[p]. Alternate AB until A's q-th AB cut. When q>0, that A cut is also its second AC cut. At B's q-th AB cut, also make B's BC cut p+1. Condition 3 keeps the initial AB-Y segment within the BC-X host gap.

Now AB permits A and BC permits C. Complete the AC interaction, holding AB inside its X gap q. At A's final AC cut, also make A's AB cut q+1. For q=0, this nests the whole AC copy; for q>0, the initial AB prefix already occupied AC's first gap. Conditions 1 and 2 verify these two A intervals exactly as in S(q).

AC is now exhausted, AB permits B, and BC permits C. C makes BC cut p+1 with gap Y_BC[p]. This closes a BC-Y interval which started at C's first AC mark and contains the whole AC-Y copy. Condition 5 ensures its prescribed maximum is exactly Y_BC[p]. The final gap is allowed after AC is exhausted even when Y_BC[p] is strictly larger than every AC-Y gap.

Alternate B and C through the remaining BC cuts while AB remains at B. B's entire remaining X suffix lies in the pending AB-Y gap q. Condition 4 allows this. When BC finishes, C can finish globally because AC is already exhausted. B then makes AB cut q+1 with gap Y_AB[q], giving that host interval its exact maximum. Finish AB by its ordinary alternating suffix.

## Complete height accounting

| Owner | Enclosing prescribed interval | Interior marks | Height condition |
| --- | --- | --- | --- |
| A | First AC-X gap | Initial AB-X prefix | Condition 1 |
| A | AB-X gap q | Remaining AC-X copy | Condition 2 |
| B | BC-X gap p | Initial AB-Y prefix | Condition 3, plus initial gap X[p] |
| C | BC-Y gap p | Entire AC-Y copy | Condition 5, plus final gap Y_BC[p] |
| B | AB-Y gap q | Remaining BC-X suffix | Condition 4, plus final gap Y_AB[q] |

Every other prescribed interval is read directly from its own profile. The displayed gaps make the enclosing maxima exact even in the strict-inequality cases. There are no implicit assumptions that the profiles have bounded length, that the Y values are constant, or that one game's future count choices can be frozen in another game.

## Consequences for a finite interface

For a uniform Y profile, condition 5 asks that Y[p] attain its global maximum. Conditions 3 and 4 couple the X value at p and the X suffix after p to an initial Y segment and the local Y value at q. Thus the construction uses genuine interval maxima, not only the heights immediately adjacent to the first and last maximum X gaps.

For example, X=(2,1,2,1,3,2,1,1), Y_A=(1,1,1,1,1,2,1), and Y_B=(1,2,1,1,1,1,1) have the same global Y maximum, endpoints, minimum, number of maxima, and Y gaps immediately before/after X's unique maximum. Yet the Y prefix before that maximum has height one for Y_A and two for Y_B. S(4)'s prefix bound therefore holds for Y_A and fails for Y_B. This is a distinction between the applicability of a particular valid construction, not a counterexample to every possible schedule.

The appropriate local observables for this finish-tail construction are the five displayed maxima/comparisons at already-defined selectors p and q. Whether one can choose the same causal selectors across incident adaptive games remains an additional problem.

## Verification

`general_y_tail.py` constructs the event word explicitly and uses the independent owner-subsequence verifier in `gluing.py`. It checked three specified nonuniform fixtures and one hundred further direct certificates with differing Y profiles and varied lengths. No target schedule search is used. The construction and interval proof above establish arbitrary-length scope; the executable checks validate the implementation.

No Lean kernel proof of this constructor is claimed.
