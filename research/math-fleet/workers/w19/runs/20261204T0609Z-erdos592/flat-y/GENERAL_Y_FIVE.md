# Sufficient five-phase inequalities for a nonconstant second profile

This extends the explicit five-phase event word to positive, nonconstant Y.
The inequalities below are sufficient. They are not asserted to be necessary
or to cover every height-three profile.

Let X have length m and Y length m-1. Use indices

`1 ≤ a < q < s < m`, `0 ≤ p < t < m`.

Retain the four A maximum identities from `FLAT_THREE.md`:

`max X[:a]=X[0]`, `max X[1:q]=X[a]`,

`max X[a+1:s]=X[q]`, `max X[q+1:]=X[s]`.

For B require

1. `max Y[:a] ≤ X[p]`;
2. `max X[p+1:t] ≤ Y[a] = X[t]`;
3. `max Y[a+1:s] ≤ X[t]`;
4. if `s < m-1`, `max X[t+1:] ≤ Y[s]`.

For C require

1. `Y[p] = Y[q-1]`;
2. `max Y[:q-1] ≤ Y[p]`;
3. `max Y[p+1:t] ≤ Y[p]`;
4. if `t < m-1`, `max Y[q:] ≤ Y[t]`.

Empty maxima are zero. Then the common uniform profile `(X,Y)` has a
successful synchronous schedule. The owner/mask sequence is exactly the
generalized five-phase word; only physical gap heights change.

## B's intervals

Seed B's first BC host with gap X[p] before its first AB mark. Its subsequent
AB gaps through H1 are `Y[0],...,Y[a-1]`, so condition B1 preserves the host
maximum. During the BC middle, the B gaps are X[p+1:t], all bounded by the
pending AB height Y[a]. Close that AB gap with physical gap Y[a]. It lies
inside B's second BC host, which has exactly the same height X[t].

The following H3 AB gaps are Y[a+1:s], bounded by X[t], so B's second BC
host closes at its already attained height. After V4 finishes AC, the BC
suffix X[t+1:] lies inside the next pending AB interval Y[s]. Once BC has
ended, B closes that interval with gap Y[s] and finishes AB directly. If
there is no next AB interval, B's AB decoration is already exhausted and
the suffix imposes no such bound.

## C's crossing intervals

C's first AC mark is its BC mark p. Its next q-1 AC gaps are Y[:q-1], all
bounded by the pending BC height Y[p]. At the first BC return after V2, give
the event gap Y[p]. This closes that BC interval exactly and seeds C's
currently pending AC gap Y[q-1] with its exact height, using C1.

The remaining BC middle gaps Y[p+1:t] are bounded by that seeded AC height.
At C's shared AC/BC mark t, the AC interval therefore closes exactly.
The remaining AC gaps Y[q:] lie inside C's next BC gap Y[t], when that gap
exists. The first later BC event supplies Y[t] after AC is exhausted,
closing it exactly. When t is already C's final BC mark, the AC suffix has
no further BC height constraint.

A's four identities and the owner/mask word are unchanged. Thus the previous
turn analysis remains valid, including its actual finish handoff.

## A nonconstant example

Take

`X=(1,2,3,2,1,1,1)` and `Y=(1,1,1,3,2,1)`.

The parameters `(a,q,s,p,t)=(1,2,3,5,6)` satisfy the conditions. The late
heights 3 and 2 are allowed after the relevant synchronized intervals and
do not require global constancy of Y. The resulting 36-event certificate
is reconstructed by the independent profile verifier.

`general_y_five.py` implements the formula, checks positivity and every
listed inequality, and independently verifies its output. This is a direct
constructor. It does not search for a schedule or claim that every input
admits suitable parameters. No Lean kernel certification of this complete
event constructor, adaptive realization, or ordinal Ramsey conclusion is
asserted.
