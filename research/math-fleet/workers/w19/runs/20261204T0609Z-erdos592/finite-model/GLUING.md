# Length-independent gluing lemmas for the synchronous event model

These statements concern the finite common-owner event model specified in `MILESTONE.md`. They do not assert completeness for asynchronous or adaptive game realizations, and they do not solve the uniform height-three problem. The constructions below are formulas for arbitrary finite lengths; their proofs do not rely on bounded enumeration. `gluing.py` implements the formulas and independently reconstructs the resulting cut profiles.

## 1. Endpoint containment in every successful inside triangle

Write `a_AB(i)` for A's i-th AB cut and `a_AC(j)` for its j-th AC cut, ordered by the positions of actual common-owner leaf events. The two cuts may occur at the same event. Assume both pairs have at least two first-owner cuts. Every successful synchronous inside schedule satisfies

`a_AB(first) <= a_AC(first) <= a_AC(last) <= a_AB(last)`.

**First endpoints.** Until A makes its first AB cut, B cannot make any event, because the AB game permits A. Consequently BC remains unstarted and permits B, so C cannot make an event either. If A makes its first AC cut while leaving AB unstarted, the three games then permit A in AB, C in AC, and B in BC. No owner is permitted in both incident games. The resulting state is deadlocked and cannot be part of a successful schedule. Thus the first AC cut occurs at or after the first AB cut.

**Last endpoints.** Once A makes its final AB cut, AB permits B to finish. In the event model, A cannot make another event: B can finish globally only after C, and C can finish only after AC and BC have exhausted their cuts. If AC still needs its final A cut, these completion prerequisites cannot be met. Equivalently, the model keeps AB's owner equal to B at its terminal clock; A is thereafter ineligible, so a later AC first-owner cut is impossible. Therefore AC's final A cut occurs at or before AB's final A cut.

For any ordered height-K tree, the LCA height between two retained leaves equals the maximum of adjacent retained-leaf gap heights between them. Consequently, if X_AB and X_AC are the two nonempty first-owner adjacent-height profiles, every successful schedule obeys

`max(X_AC) <= max(X_AB)`.

This necessary condition uses neither uniform profiles nor flatness. It applies before any attempt at finite-history prediction. Endpoint containment is strictly more informative than the numerical maximum inequality, because the two marked spans must be nested in the actual owner order.

## 2. Exact adapter theorem when all other roles are flat

Let X and Z be arbitrary nonempty finite sequences of positive heights, with a=len(X)+1 and c=len(Z)+1. Let b>=2 and let h be any positive height. Prescribe the pair profiles

| Pair | First-owner heights | Second-owner heights |
| --- | --- | --- |
| AB | X | h repeated a-2 times |
| AC | Z | h repeated c-2 times |
| BC | h repeated b-1 times | h repeated b-2 times |

Thus B's two decorations and C's two decorations are each flat at height h; their cut counts may differ. A has the arbitrary profiles X and Z. There is a compatible synchronous schedule **if and only if** max(Z)<=max(X).

Necessity is Section 1. Here is an explicit construction proving sufficiency for every finite length.

Choose p with X[p]=M=max(X). Indices below start at zero.

1. Alternate A and B in AB through A's cut p and B's cut p-1. AC and BC remain unstarted. Thus the last event of this prefix is A's AB cut p.
2. B simultaneously performs AB cut p and its first BC cut. AB now permits A, AC permits A, and BC permits C.
3. A makes its first AC cut alone. Give the gap from A's preceding AB cut p to this event height M. This is legal because AC has not yet prescribed a preceding gap, while AB is inside its host gap X[p]=M.
4. Alternate C's AC cuts and A's AC cuts through the entire profile Z, without making a BC cut of C. At A's final AC cut, also make A's AB cut p+1. Every gap inside Z is at most M, and the initial gap M ensures the maximum over the entire host interval is exactly M. Thus the AB host gap closes with precisely its prescribed height.
5. AC has exhausted its cuts and AB permits B. Starting with C's first BC cut, alternate C and B until BC exhausts its cuts. Give all B and C gaps height h. Their profiles are flat, so every relevant subsequence has exactly its required adjacent heights, regardless of its length.
6. C can now finish. Complete the remaining AB cuts by alternating B and A. Give A the remaining gaps of X and give B gaps h.

The turn checks are local. Before the host gap, only the AB pair alternates. During the AC loop, AB remains at A and BC at C, so A and C can alternate. During the final BC loop, AB remains at B and AC at C, so B and C can alternate. Once C finishes, AB completes with the other two games plain.

For the height profiles, A's AC subsequence reads exactly Z, its AB prefix/suffix read exactly X, and its one host interval has maximum M. Every B/C event after its first has gap h, so any two consecutive selected events in either decoration have LCA height h. This proves all height constraints independently of all cut counts.

The implementation is `flat_auxiliary_adapter`. It does not search for a schedule. The constructor also handles max(Z)<max(X), because the separate height-M gap occurs immediately before the first AC mark, outside Z's own prescribed adjacent gaps.

### Why this does not yet prove the uniform theorem

Uniform static data require BC's first-owner profile to be the same arbitrary X used in AB and AC. The adapter replaces that profile by a flat sequence. Its flatness is what permits B's AB cuts before and after the BC loop to remain in one h-block. A general X may force B through higher ancestors while its AB interval remains open. Restoring the nonflat BC profile is exactly a gluing problem; the adapter does not silently grant that compatibility.

## 3. A top-height separator gluing theorem

Suppose uniform inside patterns (X_L,Y_L) and (X_R,Y_R) have compatible schedules using gap heights at most H. Then the uniform pattern

`X = X_L ++ [H] ++ X_R`

`Y = Y_L ++ [H,H] ++ Y_R`

also has a compatible schedule. Here H>=1, and `++` denotes concatenation. This is an explicit closure rule with no length bound.

**Construction.** Run the left schedule. At the first point where its AC and BC clocks are both terminal, replace the modeled finishing of C by a new C leaf marked in both AC and BC, of gap H. This advances the two terminal odd clocks to even clocks, so A and B have exactly the permissions they had after C's original finish. Continue the remaining AB part of the left schedule.

When AB also reaches its left terminal clock, insert a B leaf marked in AB alone, of gap H. All three clocks are now even and synchronized, so the right schedule can begin. Run the right schedule, changing the first new event of each owner from gap zero to gap H. All other right event gaps are unchanged.

**Height check.** Each first-owner subsequence has its left profile, a single intervening gap of maximum H, and its right profile. Each second-owner subsequence has an additional bridge cut, so it has its left profile, two gaps of maximum H, and its right profile. Any gap spanning residual left or early right events is at most H, while the inserted height-H event ensures equality. For B, its AB bridge may lie inside the gap between the two BC first-owner pieces; the same maximum-H calculation handles it. For C, the shared bridge is exactly the extra second-owner cut in each incident pair.

**Turn check.** The C bridge substitutes for C's old finish, leaving both incident pairs at their first owners. The subsequent B bridge resets AB too. The three right games then start with the same turn orientation as independent fresh games, and their eventual finish permissions agree with the original right schedule.

The implementation is `top_separator_glue`. It verifies both input certificates and constructs the output without target search.

The separator rule is compatible with ordinary root-level decomposition, but it does not cover the remaining height-three frontier where Y has no aligned top-height separator. Its utility is a rigorously justified composition operation, not a claim that all profiles decompose this way.

## 4. Finite local interfaces: what does and does not compose

For a fixed cut of the six marked-subsequence streams, the following information is sufficient to concatenate event fragments:

- The turn/finish phase of each of the three pair games.
- For each of the six owner-role streams: unstarted, exhausted, or active; in the active case, the next required closing height q and the accumulated interval maximum m, where 0<=m<=q<=K.

At most `2 + K(K+3)/2` possibilities occur per role, hence eleven at height three. A coarse bound of four phases per pair gives at most `4^3 * 11^6` local interfaces at height three. The actual compatible subset is much smaller. This numerical bound concerns local data only.

**Concatenation lemma.** If two event fragments meet at the same three pair cursors and agree on the displayed boundary data, their concatenation satisfies the cut-height and permission constraints if each fragment satisfies them relative to that boundary. Every interval crossing the boundary has final maximum `max(m_left, m_right)`; associativity of maximum makes the result independent of where the fragment was divided. All noncrossing intervals are already checked inside one fragment. The turn/finish phase determines whether the next common-owner event is permitted. This proves the gluing assertion by induction over the events in the second fragment.

This is a finite-state relation **over prescribed stream slices**. It is not a finite-state decision procedure for the universal uniform theorem: three pair cursors can have unbounded skew, and their six streams are repeated copies of the same two input words X and Y. The positions of those copies and equality of their consumed slices are external constraints, not encoded by the eleven-valued role state. Forgetting the cursors would permit spurious gluing and can accept the incompatible pair-specific profiles in `MILESTONE.md`.

A productive induction would establish a normal form with bounded or canonically aligned cursor skew at each chosen ancestor boundary, while retaining the finite maximum/closing-height interface. Such a normal form has not been proved here.

## 5. Where the adaptive issue remains

A bounded pivot index gives finite ancestor positions and prefix counts. That can identify a cut and its current tree location without determining the next cut's closing LCA height in each of its two incident games. The interface above needs both required closing heights, and it needs compatible pair-cursor slices. A causal finite bound on both selected indices is one sufficient way to place their relative ancestor data in a finite prediction table. It is not necessary for predicting their LCA height alone: an already-defined selector from one completed residual history may choose unbounded indices, and its LCA output still has only K possible values. What is not justified is allowing the selector itself to depend on unrestricted later choices in another game after the prediction is committed. Predicting one cut's ancestry alone does not justify either gluing theorem.

The single Architect strategy can make different later prescriptions in two incident games because their opponent histories differ. For instance, even if C stays in one superblock in both games, AC can prescribe three bottom blocks while BC prescribes one; the verified binary-target obstruction exhibits that incompatibility. A construction must either force equal relevant finite interface data by legitimate thinning, or build a schedule valid for every possible compatible continuation. Neither a common root count nor separate one-pair realizability supplies this step.

## Verification scope

`python3 gluing.py` independently reconstructs 340 adapter outputs, including long profiles with unequal lengths, and 16 separator outputs. The target schedules are produced by the formulas above, with no target search. A search solver supplies only the four already-positive input certificates for the separator implementation checks. These checks validate the implementation; the arguments in Sections 1–4 are the length-independent mathematical proofs. No Lean kernel certification of these new lemmas is claimed yet.
