# Translation extrema and one smaller Schreier graph

Fix the exact symmetric S,T word metric of MO 515077. Write G = SL₂(ℤ/n) and, for n > 2, Q = G/{±I}. Let h_d be the number of elements at distance d from the identity in either group, as indicated. This argument applies directly to G as well as to Q.

## An identity for all moduli

Partition the group into orbits of right translation by T. Read the distances around each cycle in the positive T direction. Consecutive heights differ by at most one. Let A_d count steps from height d to d+1 over all the cycles and let P_d count directed T steps with both endpoints at d. There are equally many steps from d+1 to d since each cycle enters and exits the sublevel set equally often. With A_{−1}=0, counting the steps leaving vertices of height d gives

    h_d = A_{d−1} + A_d + P_d.

When a cycle has more than one distinct height, contract maximal constant runs to plateaus. Let E_d be the number of its minimum plateaus of height d minus the number of its maximum plateaus of that height, summed over all cycles. A cycle on which the height is constant contributes only to P. The outgoing upward step at height d starts either at a minimum plateau or at a plateau traversed in the increasing direction. Likewise an upward step arriving at d ends either at a maximum plateau or at an increasing plateau. Subtracting cancels the traversing plateaus. In particular

    A_d − A_{d−1} = E_d,
    h_{d+1} − h_d = E_d + E_{d+1} + P_{d+1} − P_d.

This is an aggregate identity without any restriction on the ranks or signs of individual distance-tail components. It identifies the precise horizontal correction for odd n.

## Even levels

Reduction modulo two followed by permutation sign takes S and T to odd permutations on the three nonzero vectors of F₂². It descends to Q because −I reduces to I. Hence heights flip parity across every generator edge, P_d=0, and each extremum is an individual group element. The displayed identities express the complete histogram of translation minima minus maxima using only the archived sphere counts. They apply unchanged to n=2 in G, taking the two directed translation steps of each 2-cycle separately.

There is a sufficient arithmetic target: prove that the net counts E_d are initially nonnegative and subsequently nonpositive. Under this assumption A_d is unimodal. The convolution h_d=A_{d−1}+A_d then has a peak at a peak k of A or at k+1, since h_{d+1}−h_d=A_{d+1}−A_{d−1}. Only the crossing at k can choose between these two values. The pointwise sign condition is stronger than the registered theorem; for example the artificial nonnegative crossing counts A=(1,3,2,4,1) have a drop followed by an increase, but their convolution is (1,4,5,6,5,1), which is unimodal. This example is a sequence illustration and makes no assertion about a Cayley graph.

## Geometric meaning of the crossing counts downstairs

For even n>2, the left-action isometry g ↦ sg pairs the elements of Q without fixed points. The two distances |g| and |sg| differ by one: the word-length difference is at most one and their parities differ. The minimum is the distance to the root left coset in the Schreier graph ⟨s⟩\Q for the original right generators. Indeed a path from the root coset labeled w ends at ⟨s⟩w, so minimizes over its two representatives. If B_d counts these cosets of minimum distance d, the two members give h_d=B_{d−1}+B_d. With B_{−1}=0 this triangular recurrence is the same one that determines A_d. Thus A_d=B_d at every radius, and H_Q(X)=(1+X)ΣB_d X^d. No right multiplication by s is being assumed to act by graph automorphisms.

Consequently a sufficient intermediate result is unimodality of the rooted Schreier spheres in this specific congruence family. In the original G the same T-extremum formulation already gives a direct sufficient condition, with no special treatment of delayed negative translations.

There is also a two-element orbit model directly for G. Conjugation by D=diag(1,−1) is an automorphism φ of G with φ(S)=S⁻¹ and φ(T)=T⁻¹, so it preserves the word metric. The map g ↦ Sφ(g) is an involutive graph isometry which exchanges the adjacent vertices I,S. For even n it reverses the mod-two parity and has no fixed vertices. In each orbit its two members therefore have distances to I differing by one. The distance to the root orbit in the quotient by this isometry is the lesser of the two distances. Any quotient walk lifts edge by edge by applying the isometry as needed, and conversely every original path projects. This gives the same half-sized histogram A_d for G with no central-sign exception. Replacing S by T gives another such involution. The equality of the layer counts on the two sides of an edge in a vertex-transitive graph is also the classical strong distance-balance property [Kutnar, Malnič, Marušič and Miklavič](https://arxiv.org/abs/math/0510381).

## Finite verification and remaining proof

The accompanying computation reads the two original W03 JSONL histograms at immutable commit 277cef904c4ba684cc930a297acf6683f4d8746f. These contain every modulus from 3 to 256 and six larger levels. Among them are 129 even moduli, all the even integers from 4 to 256 and levels 512 and 1024. In all 258 tested profiles (one for Q and one for G at each modulus), E_d never becomes positive after its first negative value. Only moduli 4 and 80 have an internal zero. For instance at n=40 the quotient nets at radii 16,17,18 are 149,−17,−100. The difference h₁₈−h₁₇=−117 agrees with the earlier example in which the largest individual tail component grows by 97. The geometric identity accounts for that example without requiring componentwise monotonicity.

These calculations do not give a uniform bound on E_d for arbitrary n. Odd-level plateaus still require control and the even-level sign pattern remains a conjectural sufficient condition. No complete proof or counterexample is claimed here.
