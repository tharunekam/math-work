# Finite-signature coherence for all flat height-three target profiles

## Theorem and scope

Let X_AB, X_AC, X_BC be nonempty finite words over {1,2,3}. Their lengths m_AB, m_AC, m_BC may differ without any common bound. Fix h in {1,2,3}, and for each pair P prescribe Y_P to be constant h with length m_P-1. Pair P has m_P+1 first-owner cuts, m_P second-owner cuts, and its own terminal clock `2*m_P+1`.

Assume the three X words have the same signature Sigma from `COHERENT_FLAT_ONE.md`:

`(maximum, first height, last height, maximum before the first maximum,
  maximum after the last maximum, at least two occurrences of the maximum)`.

Then the three pair profiles have a compatible synchronous event schedule.

There are at most 42 possible X signatures and three possible h values, hence at most 126 combined values. The hypothesis fixes no cut count, index, or complete profile. This is a completed-profile scheduling theorem in the finite synchronous model, not a causal Architect strategy or a Ramsey theorem.

The proof combines the unequal-length flat-one theorem with unequal-length forms of Middle-Nest, finish-tail nesting, finish-prefix nesting, and the generalized five phases. The finite-signature extension was independently identified by the two research workers before implementation.

## Initial cases

If m_AB=1, its signature has equal first/last height M and exactly one maximum. Every other X with that signature must also have length one: a longer word beginning and ending at M would have two distinct maximum positions. All Y profiles are then empty, and the basic S(0) schedule applies independently of h.

Suppose the common maximum M is at most h. Use a maximum AB gap to host the entire AC-X copy, whose maximum is M. A neighboring AB-Y gap of height h hosts the entire BC-X copy, whose maximum is at most h. C glues the two flat Y sequences at an endpoint. If the maximum AB gap is its final gap, use the dual construction with the preceding Y gap. Different pair lengths cause no difficulty because each hosted copy is run to its own end.

The remaining h=1 case is exactly `COHERENT_FLAT_ONE.md`.

## Height two targets, with maximum X height three

Only h=2 and M=3 remain. Denote the common first/last heights by u,v and the common first-max-prefix and last-max-suffix maxima by P,Q.

### First-max prefix fits: P<=u

Choose q as the first three in X_AB and p as the last three in X_BC. Use the unequal-length finish-tail construction.

A's initial AB prefix fits AC's first gap because the first heights agree and P<=u. If q>0, AC's tail still contains a three, so its maximum is exactly the AB host X_AB[q]=3; q=0 hosts the full AC copy instead.

B's host gap X_BC[p]=3 contains the initial flat-two AB-Y segment. Every X_BC gap after p is at most two. Thus after AC completes, the remaining BC suffix can run inside B's pending AB-Y gap of height two, after which C finishes and AB resumes. If no AB-Y gap remains, that suffix is simply unconstrained by AB's completed marks. If p is the final BC gap, no BC suffix is needed.

All C gaps can be set to two, so its unequal-length Y copies remain compatible throughout.

### Last-max suffix fits: P>u and Q<=v

Choose q as the last three in X_AB and p as the first three in X_BC. Since P>u, the common signature forces u=1 and P=2; therefore p,q are positive.

The BC-X prefix before p has maximum at most two, so it fits in B's pending AB-Y gap before its q-th AB cut. The following BC-X gap has height three and later contains the remaining flat-two AB-Y suffix. A's two nesting intervals are valid by Q<=v and the common last height/maximum, as in the direct finish-prefix U construction. C's Y copies are flat two and can have different lengths. AB and AC end together; BC then completes its own remaining suffix.

This is the explicit direct construction, not a time reversal of finish permissions.

### Both endpoint tests fail

Then u=v=1 and P=Q=2. Choose a in X_AB, q in X_AC, and s in X_AB exactly as in the flat-one finite-signature proof. The four A interval maxima are respectively one, two, three, and the maximum of the AC suffix after its first three. The common multiple-maximum flag ensures the third interval contains a three when s is itself chosen to be AB's last three.

For B, choose p as the last three in X_BC and t as the last two in X_BC. The common suffix statistic Q=2 guarantees a two after the last three, while the common last height is one. Hence

`p<t<m_BC`, `X_BC[p]=3>=2`, `X_BC[t]=2`,
and every gap of X_BC after p is at most two.

Run the generalized five phases with these independent A and B indices. The BC middle loop is inserted while AB waits for B and AC waits for C. Its B gaps fit a pending AB-Y interval of height two. H3 closes the B host X_BC[t]=2. After V4 exhausts AC, the remaining BC suffix also fits a pending AB-Y interval of height two. C then finishes, and AB completes its remaining tail.

The indices of different X profiles are never equated. In particular, a_AB can exceed q_AC. Every C gap equals two, so the two constant target sequences need no length alignment.

These cases exhaust all h and all common signatures.

## Executable realization

`coherent_flat_three.py` writes each owner event explicitly and verifies the three different terminal clocks and all six marked-subsequence profiles using `verify_profiles`. It produces no target search calls. The implementation checks 84 directly constructed certificates across every branch, including unequal lengths, both hard multiple-maximum cases, and incomparable A indices.

The arbitrary-length proof is the case construction above. These executable checks validate the implementation, and no Lean kernel certification of the whole scheduling theorem is asserted.

## Boundary with the unresolved problem

The theorem concerns flat Y profiles. Equality of global Y maxima does not imply flatness, and the verified unequal-Y obstructions show why internal intervals cannot be discarded. Furthermore, a finite-valued completed-history signature can be predicted without freezing the whole word, but using selected completed profiles to choose a schedule does not establish that an adaptive Architect will produce those profiles under that schedule. Shared-header causality and the full ordinal three-summand theorem remain separate obligations.
