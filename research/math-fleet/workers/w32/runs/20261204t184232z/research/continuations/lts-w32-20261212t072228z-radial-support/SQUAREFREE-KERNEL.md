# Squarefree kernel theorem and exact exceptional radial coupling

Research only. This extends RADIAL-SUPPORT.md; it supersedes its restricted full-angle obstruction for uniform angular masks. No mathematical claim of a root proof.

## Exact same-layer factorization

For z_u,z_v as in the first note, D={i:u_i!=v_i}, P_D=product_{i in D}p_i. Write z_u=c w, z_v=c conjugate(w), where c is the common Gaussian product outside D, and w is the signed Gaussian product inside D. Hence

    N(s_T z_u+s_T z_v) = 4 (Q/P_D) (s_T Re(w))^2.

The real part is a nonzero integer: if it vanished then w would be purely imaginary, and its norm P_D would be a square, impossible for nonempty D; for D empty w=1. In addition gcd(Re(w),P_D)=1: if p|Re(w) and p|P_D then p|Im(w), contradicting squarefreeness. Therefore the exact squarefree kernel of every same-layer distance label is Q/P_D, and a label of this kind uniquely determines D, even across distinct radial masks. This uses actual integer squared distances, not only selected modular norm patterns.

**Common pin-angle theorem.** Let the radial scalar s_T be distinct positive numbers (for the squarefree-kernel argument take positive integers) and the B angular masks arbitrary. Suppose a fixed word u_0 belongs to A on every radial layer T. Select the actual mixed edges from the pin -s_T z_{u_0} to every B target on its own layer T. For fixed u_0 the mismatch set D identifies the target word v. For equal labels D is equal by the squarefree kernel and v is equal, so Re(w) is fixed and nonzero. Equality then forces the same s_T and hence T. Consequently K>=|B|=n. In particular every nonempty uniform common angular mask, however sparse, is excluded, including all three sparse masks in the first experiment which had zero complement eligibility.

For arbitrary tag-dependent A masks, each angle u has a weighted occupancy sum over T containing u, weighted by |B_T|. The same proof gives K>=maximum weighted occupancy. The reverse bound follows by swapping colors. Root-scale constructions must make these maxima o(n/sqrt(log n)) in both directions.

**Necessary and sufficient collision criterion within same-radius layers.** Two selected same-layer labels (T,D,w) and (T',D',w') agree iff D=D' and s_T |Re(w)|=s_T' |Re(w')|. For squarefree scalar masks, this implies T intersect D=T' intersect D. Also products of primes in T minus T' and T' minus T divide |Re(w')| and |Re(w)| respectively, hence their product is at most P_D. Thus large weighted symmetric-difference radial codes rule out cross-layer scalar collisions even with fully tag-dependent angular masks, whenever P_D is below the code's minimum separation product. No assertion is made about arbitrary mixed radial layers having equal kernels.

## Exact exceptional coupling

For D={5,241}, take pi_5=1+2i, pi_241=4+15i. The two real parts are -26 and 34. Since 17*26=13*34=442, the radial layers with scalars 17 and 13 have an actual equal squared-distance label. Use angular words 00,11 on the D coordinates at scalar 17 and 01,10 at scalar 13, with arbitrary identical exterior angular word on the paired edges. Additional common radial scalar factors R transport the same identity, with squared distance 4(Q/1205)(442R)^2, and distinct R give distinct labels. Both color sets are opposite-unit copies and disjoint. The control uses 00,11 at both layers, leaving all radial scalars and angular quotas unchanged; it has exactly the same endpoint radii, but no designated cross-layer equality. All mixed pairs, not only these witnesses, are enumerated.

This is a genuine exact cross-radial overlap on balanced coordinates, unlike an overlap of valuation envelopes. Whether this helps the complete palette is tested, not assumed. The number of common radial masks remains finite in the experiments. The identity alone does not supply a root-scale construction: at least half of B lies in layers with a single common angle, so K>=n/2 in this two-type family. Additional common radial factors and arbitrarily separated split-prime buffers preserve this obstruction.

## Review and verification

Separate coordinate-dot-product replay of the first 14 cases compares all recorded fields of the summary and verifies the exact squarefree factorization on every same-layer edge, including the control scalars. The exact initial failed valuation assertion was corrected: for unequal squarefree scalar valuations and opposite orientations one Gaussian exponent ties; 93,668 actual higher-valuation instances occur in the first construction suite. The corrected statement is independently checked. This is same-worker arithmetic replay and mathematical review, not an external review. Local Lean unavailable. New Lean interfaces are algebra only, uncompiled; no official root acceptance, site filing or submission. Previous asymmetric runs 47454568642, 47457039329 and 799-declaration run 48934679079 have completed successful jobs; no new kernel receipt is claimed.
