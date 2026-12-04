# Direct finish-prefix nesting with arbitrary Y profiles

This is the completion-sensitive dual of `GENERAL_Y_TAIL.md`. The proof constructs the owner events directly; it does not assume a time-reversal symmetry of inside games.

Let the positive common X profile have length m>=2, and let positive profiles Y_AB, Y_AC, Y_BC each have length m-1. Choose 1<=q,p<m. Suppose

1. `max X[q+1:] <= X[m-1]`;
2. `max X[:-1] <= X[q]`;
3. `max X[:p] <= Y_AB[q-1]`;
4. `max Y_AB[q:] <= X[p]`;
5. `max Y_AC <= Y_BC[p-1]`.

Empty maxima are zero. These conditions imply a compatible synchronous inside schedule for the three prescribed pairs, at every finite length.

## Construction

Run AB through B's cut q-1, then make A's AB cut q also its first AC cut. AB now permits B, AC permits C, and BC is still unstarted at B.

B makes its first BC cut with gap Y_AB[q-1] from its preceding AB cut. Alternate BC through B's cut p, making that B cut also its AB cut q. All the BC-X prefix lies inside the pending AB-Y gap q-1. The initial gap supplies its exact maximum; condition 3 bounds the intervening X gaps.

C has just made BC cut p-1. It now makes its first AC cut with gap Y_BC[p-1]. This starts the AC copy inside a still-open BC-Y gap. The complete AC-Y profile will fit inside that gap by condition 5, and the initial gap has already supplied the required maximum.

If q<m-1, run AC through its penultimate A cut, marking that A cut as AB cut q+1. C's last AC cut is also BC cut p. Now finish the remaining AB suffix while AC waits for its last A cut; make A's final AB and AC cuts simultaneous. Conditions 1 and 2 verify the two nested X intervals, exactly as in U(q).

If q=m-1, the final AB gap instead hosts the whole AC copy. Again C's final AC cut is also BC cut p, and A's two final cuts are shared. Condition 2 bounds the whole AC span because X[q] is the last X gap.

Finally run the remaining BC suffix. Its first new B event supplies gap X[p], closing the X interval that has contained the AB-Y suffix since B's cut p. Condition 4 bounds that suffix. All later BC gaps are read directly from X and Y_BC. At this stage AB and AC have already exhausted their cuts, so the remaining B/C alternation and final completion are permitted.

## Height and completion interfaces

The five conditions check, respectively, A's final AC host gap, A's AB host gap q, B's AB-Y host gap q-1, B's BC-X host gap p, and C's BC-Y host gap p-1. The first B and C events of their nested copies provide the potentially larger enclosing heights, so strict inequalities are covered.

No early finishing of C is needed: AB and AC reach their terminal clocks together at A's last event, and the BC suffix finishes afterward. The initial AB prefix is essential to make the later BC prefix causally available; merely reversing the suffix construction would not justify this turn order.

## Flat-height consequence used in the height-three proof

For Y_AB=Y_AC=Y_BC constantly h, conditions 3 and 4 reduce to a BC-X prefix bounded by h followed by an X host gap at least h (condition 4 is vacuous when q=m-1). Condition 5 is automatic.

For height-three X and h=2, if X has maximum three, choose p to be its first occurrence of three and q its last occurrence. The X prefix before p is at most two. If the U(q) conditions on A hold, this construction applies even when X[0]=1, the case where ordinary U's Y-suffix bound can fail.

Together with the finish-tail construction, failure of both relevant A nesting conditions at h=2 forces X to begin and end with one, with a two before its first three and a two after its last three. These are precisely the hypotheses of the generalized five-phase construction independently reviewed in `FLAT_PROFILE_REVIEW.md`.

## Executable validation

`general_y_prefix.py` writes the event sequence explicitly and independently verifies the three pair clocks and six owner profiles. Three specified fixtures and one hundred further nonuniform-profile certificates pass. The code uses no target schedule search. This is executable validation of the formula; the all-length argument is the construction above. No Lean kernel proof of this constructor or a full Erdős 592 theorem is claimed.
