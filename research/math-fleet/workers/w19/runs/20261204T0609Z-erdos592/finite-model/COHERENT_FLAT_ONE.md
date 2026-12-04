# A finite-signature theorem for unequal height-three profiles with flat Y

## Statement

For each pair P in {AB,AC,BC}, let X_P be a nonempty finite word over {1,2,3}, with length m_P, and let Y_P be the constant-one word of length m_P-1. Pair P therefore has m_P+1 first-owner cuts, m_P second-owner cuts, and terminal clock

`E_P = 2*m_P + 1`.

The three numbers m_AB, m_AC, m_BC may be different and arbitrarily large. No common complete profile or common cut count is assumed.

For a nonempty X, define M=max(X), f=its first maximum position, and l=its last maximum position. Define the finite signature

`Sigma(X) = (M, X[0], X[last], max X[:f], max X[l+1:], f != l)`.

Empty maxima are zero. **If the three X profiles have the same signature, the three inside pair profiles have a compatible synchronous event schedule.**

This is an arbitrary-length theorem in the finite model. It is not an online Architect-Builder strategy theorem or a partition-relation statement. In particular, compatibility of completed profiles does not by itself make the selected future cuts causally available during an adaptive construction.

## Finiteness of the signature

The signature contains only bounded heights and one Boolean. It contains no count, cut index, or word length. There are at most 42 possible signatures: for M=1 there is one endpoint/prefix configuration per side; for M=2 there are two; for M=3 there are four. Taking the pair of endpoint configurations and the multiple-maximum Boolean gives `2*(1^2+2^2+4^2)=42` possibilities.

For M=3, the four possible start configurations are `(X[0], max before first maximum)=(3,0),(2,2),(1,1),(1,2)`, and the end configurations are the reversed counterparts. The same description with fewer levels gives the counts for M=1 and M=2.

## Case 1: the first-max prefix fits

Suppose the common prefix statistic is at most the common first height. Choose q to be the first maximum position of X_AB and apply the unequal-length version of S(q).

A starts with a shared AB/AC first cut. BC runs to its final C cut, which also becomes C's first AC cut. The initial AB segment is placed inside AC's first gap. B's q-th AB cut is its last BC cut. The remaining AC copy is placed inside AB gap q. Once AC ends, C finishes, and AB completes.

If q=0, the host gap of AB has height M and contains the whole AC copy, whose maximum is also M. If q>0, the AB prefix through q has maximum equal to the common first height, which is exactly AC's first gap. Since this first height is below M, the AC tail after its first gap still contains M; its maximum equals the AB host height X_AB[q]=M. B's initial AB-Y segment is constant one and fits its last BC-X gap, which is positive. C glues two potentially different-length constant-one profiles at one endpoint.

The AB and AC indices need not match, and BC's final cut can have an entirely different numerical index.

## Case 2: the last-max suffix fits

Otherwise, suppose the common suffix statistic is at most the common last height. Choose p to be the last maximum position of X_AB and use the unequal-length U(p) construction.

If p is AB's last gap, that maximum gap contains the full AC copy. Otherwise AB gap p contains the AC copy through its penultimate A cut, and AC's final gap contains the AB suffix. The common last height makes the latter interval exact; the common maximum makes the former exact. B's AB-Y suffix is constant one and fits its first BC-X gap. C glues its last AC-Y mark to its first BC-Y mark. AB and AC end together, then BC completes its remaining suffix.

Again the pair lengths are unrestricted, and every relevant first-X or last-X gap is positive.

## Case 3: both endpoint nesting tests fail

Failure of the two tests, with heights at most three, forces the common signature to have

`M=3, first=last=1, prefix statistic=suffix statistic=2`.

Thus every X profile has a two before its first three and a two after its last three.

Choose a as the first position of two in X_AB, and q as the first position of three in X_AC. Put

`r = max X_AC[q+1:]`.

The AC suffix is nonempty and contains a two, so r is two or three. If r=3, the multiple-maximum flag is true; it is therefore also true for AB. Choose s as AB's last position of three. If r=2, choose s as AB's last position of two after its last three. These choices give

1. `max X_AB[:a] = X_AC[0] = 1`;
2. `max X_AC[1:q] = X_AB[a] = 2`;
3. `max X_AB[a+1:s] = X_AC[q] = 3`;
4. `max X_AC[q+1:] = X_AB[s] = r`.

For equality 3 in the r=3 case, the common multiple-maximum flag ensures that AB has an earlier three strictly before its selected last three s. In the r=2 case, AB's last two after its last three has a preceding three in the required interval.

The index bounds are internal to their own profiles: `1<=a`, `a+1<s<m_AB`, and `2<=q<m_AC`. There is no assumption that a<q or that s and q are comparable as cut positions in a common word.

### Five-phase chronology

A's two marked streams pass through the following shared endpoints, written as `(AB index, AC index)`:

`(0,0), (a,1), (a+1,q), (s,q+1), (s+1,m_AC)`.

Between these endpoints A alternates between an AB-only phase and an AC-only phase. After the last endpoint, it completes the remaining AB suffix. The four equalities above are exactly the required maxima for the four enclosing intervals of A.

Use B's own penultimate and final BC-X gaps for the two B handoffs. BC runs to B's cut m_BC-2 and C's cut m_BC-2 before the AB-Y span starts; the latter C cut is also its first AC-Y cut. Seed the penultimate B gap with its actual positive height before B's first AB-Y mark. The initial AB-Y segment, whose gaps are all one, then fits inside that gap.

At the end of A's first phase, B closes its penultimate BC gap. At the end of A's second phase, C shares its last BC cut with AC cut q. At the end of A's third phase, B closes its last BC gap, whose height is one by the common signature. All B events inside that last gap have height one, so the required maximum is exact.

During A's fourth phase, AC completes. BC is already terminal, so C can finish. AB then completes its genuine remaining suffix. Every C gap is one, and both of its marked subsequences are constant one, regardless of their different lengths.

This proves all turn, finish, count, and height requirements of the synchronous model.

## Implementation and independent checks

`coherent_flat_one.py` constructs each word directly and calls `verify_profiles` from `gluing.py`, which independently reconstructs the three terminal clocks and all six owner subsequences. Five specified fixtures and 66 further unequal-length triples pass, including a fixture with a>q, which would be invalid under an accidental common-index assumption. No target schedule search is used.

The ordinary case proof above establishes arbitrary-length scope. The executable checks validate the written constructor. No Lean kernel proof of the full scheduling theorem is claimed yet.

## Exact limit of the result

The theorem replaces whole-profile equality by a genuinely finite signature for the static flat-one case. It leaves open three additional issues: arbitrary nonconstant Y profiles; causal selection and shared-header compatibility under an adaptive Architect strategy; and the full transfinite three-summand ordinal theorem. None of those steps follows merely from the existence of these completed-profile schedules.
