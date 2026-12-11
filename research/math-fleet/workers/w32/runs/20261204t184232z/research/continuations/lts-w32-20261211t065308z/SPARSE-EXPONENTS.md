# Sparse exponent masks and the signed-angle obstruction

Research-only review and extension of ROTATION-LADDER.md. The statements below are ordinary proofs. They concern actual complete attained norm sets, not merely residue counts.

## 1. Arbitrary quotas in a fixed one-prime ladder cannot amplify the root-scale improvement by more than two

Allow arbitrary index sets I,J contained in [0,k] and arbitrary nonempty q-unit base masks A_i,B_j in the occupied layers. Assume the two assembled colors are disjoint and balanced, total n each. No common base template is required. In each fixed i, the full mixed palette against layer j is an actual palette of size K_ij; after similarity by the common norm scale it is the palette of a disjoint pair of sizes a_i,b_j. The q-valuation classes separate different absolute differences |i-j|, except that d=0 belongs to its own class of valuations >=k. Each absolute difference has at most two opposite indices. Thus
    sum_j K_ij <= 2 K.
Choose a largest layer over BOTH colors and call its color A (swap names if needed). For every opposite j, a_i>=b_j, so choose any b_j points in A_i. This gives a genuine disjoint balanced subpair of size b_j with palette <=K_ij (after any similarity). Therefore
    K >= (1/2) sum_j F(b_j).
In fact define L(m)=sqrt(log(2m)) to include m=1. Weighted averaging gives an actual balanced subpair of size m=b_j with
    K_sub L(m)/m <= 2 K L(n)/n.
This follows because each K_ij L(b_j)/b_j >2K L(n)/n would imply sum_j K_ij>2K, using b_j<=n and sum b_j=n. Thus a root-scale sequence in this arbitrary-quota one-prime model necessarily contains smaller actual pairs with root-scale improvement (and m->infinity). There is no claim that this supplies all sizes. With uniform equal quotas and equal number of occupied layers, the factor two can be omitted: take the smallest index across the two colors, all opposite differences then distinct. This works for arbitrary sparse one-prime masks, not only intervals.

For r auxiliary primes with each common total exponent fixed, the same argument uses the vector of absolute differences and yields factor 2^r. More precisely it is 2^s for the chosen largest layer, where s counts coordinates in which both signs of differences can occur against the opposite masks. This does not exclude r growing. It identifies the genuine possible escape from the full-box theorem: many sign erasures must occur in every useful largest layer, not just many primes in the modulus.

## 2. Signed angular profiles remain visible in the actual palette at fixed radial data

Fix distinct odd split primes q_i with factors pi_i, and nonnegative common total exponents k_i. Let G_e=prod pi_i^(e_i) conj(pi_i)^(k_i-e_i), so N(G_e)=D=prod q_i^k_i. Let I,J be any nonempty sets of exponent vectors, and let A0,B0 be nonzero base masks with every point a unit at all the auxiliary primes. Uniform lifts use every base point in every occupied layer. Put V=I-J, the set of signed difference vectors. For fixed base edge a,b, all mixed lifted labels have the form
    D(N(a)+N(b)) - 2 Re(H_v a conj(b)),
    H_v=prod pi_i^(k_i+v_i) conj(pi_i)^(k_i-v_i), v in V.
The complex values H_v a conj(b) have the same squared norm D^2 N(a)N(b). Their Gaussian valuations at (pi_i,conj(pi_i)) are precisely (k_i+v_i,k_i-v_i). In particular they are distinct for distinct v. A real part on a fixed nonzero circle in the complex plane has at most two preimages, which are complex conjugates. Thus the ACTUAL label count for this fixed edge is at least ceil(|V|/2). More precisely equality between labels of v and v' implies v=v' or v'=-v and a conj(b) is real: in the conjugate case Gaussian valuations give v'=-v, then H_v=conj(H_v') and cancellation gives a conj(b)=conj(a)b. If a and b are not collinear with the origin, this fixed edge has EXACTLY |V| distinct attained labels. This argument is valid for general exponent masks, even where the absolute-difference valuation fingerprint is constant.

There is a stronger radial-pair version. Fix base squared radii r,s, and let C_rs be the set of actual products a conj(b) over A0 points of radius r and B0 points of radius s. For each v the H_v C_rs are injective translates by multiplication. Across distinct v they are disjoint by the Gaussian valuations. All their elements have the same nonzero norm, and the squared-distance formula has fixed additive term D(r+s), so
    K >= ceil(|V| |C_rs| / 2).
Since fixing one nonzero base point gives injectivity in the other, |C_rs|>=max(|A0_r|,|B0_s|). If the base colors each have N points and have alpha,beta occupied radii, then
    K >= |V| N/(2 min(alpha,beta)).
These are attained label lower bounds. No assertion of disjointness between different radial pairs is made.

## 3. Exact constant-valuation irregular ternary masks

Use 2b auxiliary split primes outside the target Q, with common total exponent 2. Let A layers vary e_i in {0,2} on the first b coordinates and equal 1 on the second b; B layers do the reverse. There are M=2^b layers of each color. Every absolute difference vector is exactly (1,...,1), so every mixed label has auxiliary prime valuation EXACTLY 1 at all 2b primes. The shared Gaussian divisors actually depend on both endpoints, but the scalar auxiliary fingerprint is a SINGLE profile; the target Q exact support still has only two classes. By contrast the signed differences are all distinct: each pair of layer words independently fixes each of the 2b signs. Hence |V|=M^2.

For uniform base masks of size N, the full balanced size is n=NM. Section 2 gives K>=M^2/2, or K>=M^2 if any one base edge is noncollinear with the origin. It also gives K>=n M/(2 min(alpha,beta)), so successful root compression would require
    min(alpha,beta)/(M sqrt(log n)) -> infinity.
In the full square-oriented base masks of ROTATION-LADDER.md, the A radial diversity is at most the quota J because all orientation factors have norm Q^2. Thus even allowing arbitrary many A orientations, J/(M sqrt(log n))->infinity is necessary. In particular bounded base quotas cannot be rescued by collapsing the entire auxiliary valuation fingerprint. This goes beyond the prior support-projection condition but does not exclude growing radial diversity or irregular nonuniform bases.

For the positive finite construction, use two saved square-oriented base masks (N=32,128), select 2b smallest eligible auxiliary split primes outside Q and coprime to every base norm, b=1,2,3. Multiply each base set by the exact Gaussian factors described above. The raw radius factor is P=prod q_i; since auxiliary primes are outside Q, target support and square orientation survive. All actual labels divide by QP. All six full palettes after this division are primitive, all raw radii strictly below Q^2, and every A pin is injective. All six are WORSE than same-raw-radius controls using a common varying block on both colors; the controls have a different common divisor (their normalized radii need not match). At n=1024 the constant-fingerprint configuration has exactly two actual support/valuation classes but K=292864 versus K=123552 for the common-block control (416 actual auxiliary-valuation/support classes including valuations above the common total exponent). The fixed base edge alone gives all 64 distinct signed-profile labels, not one. Across both seed families and all b, K=M^2 K_base exactly in the experiments; this is an observation, not an asserted general formula.

The attached separate exact arithmetic replay uses dot-product expansion, actual Gaussian quotient cosets and fixed-edge complex-product projection. It checks all mixed pairs of every construction AND every control. It verifies the new radial product bound in the finite cases. This is same-worker reproducibility, not independent external review. There is no asymptotic root solution or publication candidate.
