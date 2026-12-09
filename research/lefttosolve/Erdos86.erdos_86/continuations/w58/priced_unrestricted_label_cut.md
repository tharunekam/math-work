# Exact unrestricted deletion-label maximum cut

Written theorem with exact integer replay, not kernel-certified. Not the unrestricted Erdős 86 bound. Use the row T, conflict set D=L[T], active vulnerable faces and layer labels of priced_horizontal_deletion.md. Unlike priced_component_deletion.md, allow **every** deletion label on D, without requiring opposite projected edges to have opposite labels.

## Cancellation of the apparent cubic term

If a horizontal face with three originally retained edges is active, all three projected edges have both copies in the original graph and belong to D. The other horizontal layer must contain exactly those three edges: the fourth would violate square-freeness. Thus the active triples occur in identical projected pairs in opposite layers. Each such pair contributes exactly one new vacancy if all three labels agree and zero otherwise. This is the key cancellation: there is no genuinely cubic term in the exact deletion objective.

Write sigma_l=+1 for deletion in layer 0 and -1 for deletion in layer 1. For each active singleton in layer b let a=(-1)^b, and contribute 2 to C and 2a to h_l. For each active two-edge face in layer b contribute 1 to C, a to each endpoint field h_l,h_m, and 1 to the pair weight W_lm. For each paired active triple (count it once) contribute 1 to C and 1 to each of its three pair weights, with no fields. W has nonnegative integer entries, even for opposite pairs. Then the exact number H of newly empty horizontal faces satisfies

    4 H = C + sum_l h_l sigma_l + sum_{l<m} W_lm sigma_l sigma_m.

Indeed the singleton and pair terms expand respectively 2(1+a sigma_l) and (1+a sigma_l)(1+a sigma_m). The paired-triple term is 1+sigma_l sigma_m+sigma_l sigma_k+sigma_m sigma_k: it is four precisely for three equal signs and zero otherwise. Originally empty horizontal faces remain empty. All mixed faces still have exactly the old z(T) vacancy count specified by T, and every repaired graph is square-free, by the literal repair lemma.

## Exact ordinary weighted cut

Add two terminals t+,t- constrained to opposite sides. Give pair edges weight W_lm. For h_l>0 connect l to t+ with weight h_l; for h_l<0 connect l to t- with weight -h_l. Let M=sum W+sum |h|. With terminal signs +1,-1, the cut weight B satisfies 4H=C+M-2B. Consequently minimizing the **unrestricted** label cost is exactly weighted MaxCut with the two terminals separated. It is equivalent to ordinary nonnegative weighted MaxCut by adding a terminal edge of weight M+1: any cut not separating the terminals weighs at most M and a separated cut weighs at least M+1. Subtract that terminal edge from the optimal weight before evaluating H. This reduction makes no tractability claim. The component-phase optimum of the prior note is exactly the same cut restricted to cut all opposite-pair constraint edges; that constraint need not be imposed to preserve square-freeness.

For a globally priced optimum at raw price mu, every T therefore obeys the necessary inequality

    |C0|+mu*z(T0) <= |complement T|+|D|+mu*z(T)+mu*(C+M-2Bmax)/4.

This is an exact row-repair condition for the allowed single-deletion-per-conflict operation. It does not prove a vacancy-price bound: the weighted cut itself depends on T, and no cofinal estimate on its optimum is established here.

## Exact replay

All Q2/Q3 square-free masks, sampled Q4/Q5 graphs, all crossing masks through Q4 and sampled Q5 crossing masks are tested, skipping D with more than twelve edges. Enumerate every unrestricted label and check the actual cube square-freeness, vacancy count, triple pairing, signed quadratic and weighted cut identities. Compare with the previous component-phase constraint and the raw-price-one optimum over tested crossing masks. The result is {"schema":1,"graphs":{"2":15,"3":2902,"4":12,"5":12},"masks":153684,"assignments":245400,"literal_checks":245400,"paired_triples":511,"cut_identities":245400,"strict_phase_improvements":0,"strict_price_improvements":0,"first":null}. Q4/Q5 are not exhaustive; no new Lean certificate or root proof follows.
