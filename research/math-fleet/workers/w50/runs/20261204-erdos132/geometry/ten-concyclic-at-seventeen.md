# Ten concyclic sites at order seventeen

**Theorem.** If at least seventeen planar sites determine at most eight positive distances and ten of the sites are concyclic, then all sites lie on that circle and its center. The proof combines an exact finite calculation with the ordinary reductions below. Each nonradius chord has degree at most two on the circle and hence multiplicity at most n. With at least seventeen sites there are at least two such lengths.

## Circular difference sets

Identify the ten sites B with points on the unit circle, and put U=B/B. Chord lengths pair a quotient with its inverse, so |U|≤17. Kneser's theorem gives |U|≥(2k−1)h where H is the stabilizer of U, h=|H| and k is the number of H-cosets meeting B. Also kh≥10. If k=1 all ten sites lie in a regular host with 10≤h≤17 (U is H). If k≥2 these inequalities force h=5 and k=2: eliminating k gives h≥20−17=3; h=3 or 4 needs k≥4 or 3 respectively and violates the bound; h≥6 and k≥2 gives |U|≥18. Thus B consists of two whole pentagon cosets. The regular-host case was settled at 5117690b30f8e4014392ee7f20a6e88ff1b64821.

Let σ be a primitive complex fifth root of unity and write the two pentagons as H and z²H for H=⟨σ⟩ and |z|=1. The case z²⁰=1 is a regular pentagon or decagon and is covered already. Otherwise the chord squares in B consist of the two values 2−Tr(σ^j), j=1,2, and the five 2−Tr(z²σ^j), 0≤j<5. Here Tr(u)=u+u⁻¹. The sets of ratios H,z²H,z⁻²H are disjoint, so exactly seven positive lengths occur.

## All possible sites outside the pentagons

Consider a site other than the origin or a host point. Some of its ten spoke lengths must repeat, placing it on the perpendicular bisector of two pins, a line through the origin. Rotation by H and the reflection x↦z²·conjugate(x) preserve B. Up to these symmetries it has the form t or tz for some real t≠0. The first case is an axis of one of the pentagons; the second swaps the two. A host point on a first-type axis has t=1 after rotation. No host lies on a second-type axis when z²⁰≠1.

For axis 0 the eight distinct projection traces are Tr(1), Tr(σ), Tr(σ²) and Tr(z²σ^j), 0≤j<5. For axis 1 the five distinct projections are Tr(zσ^j), 0≤j<5, each coming from a pair of pins. Distinctness again follows from u+u⁻¹=v+v⁻¹ implying u=v or u=v⁻¹ and excluding z²⁰=1. Each distinct projection T yields a distinct squared distance 1+t²−tT. At most one such value may be outside the seven old chord squares. This leaves at least two old spokes among the first three projections.

The verifier works in K[z] for K=ℚ(σ). Multiply every trace and every old chord square by S=z² to obtain polynomials P_i and O_v. Choose two of the first three projections a,b and distinct old labels v,w to match them. These are exactly 3·7·6=126 seeds for each axis type. Set N=O_w−O_v and D=P_a−P_b. Subtraction of the two spoke equations gives t=N/D. A match between projection i and old label l now requires the polynomial

    S(D²+N²) − ND P_i − D² O_l = 0.

All coefficients are computed exactly in the integral basis 1,σ,σ²,σ³ using σ⁴=−1−σ−σ²−σ³. The initial polynomial is the match at a. Discard its factors shared with z(z²⁰−1)ND and, for the first axis, N−D: none can vanish at a nonhost configuration under consideration. For each possible omitted projection outside the two anchors, intersect the zero sets required for all other projections. For a required projection the allowed zero set is a union over the remaining five old labels. A polynomial gcd computes an intersection, continuing down the alternatives computes the union. An identically zero constraint contributes the whole line. This finite test even allows reuse of an old label across distinct additional projections, which can only enlarge the survivor set. The restrictions at the two anchors already imply the second match after the first is imposed. No permutations of the other labels need be assumed.

The verifier uses integer coefficients throughout. It multiplies leading coefficients by their other three Galois conjugates to clear them into rational integers before pseudo-division and removes integer content. These operations preserve zero sets and polynomial greatest common divisors up to units in K. Each exact quotient used for removing forbidden factors checks that its remainder vanishes.

No first-type nonhost point survives. The second-type survivors all satisfy one of the five equations

    z⁴ + σ^j z² + σ^(2j) = 0,    j=0,1,2,3,4.

There is no identically zero residual. The five equations imply (z²/σ^j)³=1 and z²/σ^j≠1. In particular z² is a fifteenth root of unity. All ten original vertices therefore lie in a regular 15-gon, already settled by the split prime 31 in the regular-host computation. If there is no noncentral nonhost point, at most eleven sites occur. This proves the theorem.

## Reproduction and scope

Run `node verify_ten_pentagons.js` and `python3 verify_ten_regular.py` in this directory. Both programs use exact arithmetic and no third-party packages. The polynomial case split has been executed in the foreground; independent hosted replay and a full Lean translation remain separate steps. This result licenses a ten-site circle cutoff in the order-seventeen diameter-graph census. The unrestricted Erdős 132 finite statement remains open.
