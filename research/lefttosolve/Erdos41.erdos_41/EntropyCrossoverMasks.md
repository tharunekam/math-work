# Entropy of a hidden crossover mask: almost full exponential CRT penalty

Written mathematical advance over CRTMaskCodeConcentration.md, not a kernel theorem. The earlier universal mask factor was 2^floor(k/16)/16; obtaining the full 2^k/16 by that proof required each coordinate alphabet to have at least 2^(4k) entries. Here a different entropy argument gives a substantially stronger unconditional exponential factor, approaching 2^k even when the side sizes grow arbitrarily slowly with k. It does not assume independent coordinates, modular B3, or uniformity inside a selected rectangle.

## Weighted box theorem

Let X,Y,Z be three independent copies of an arbitrary probability distribution p on a finite Cartesian box of side sizes r_i >= 2, i=1,...,k. Define R=product r_i and

    U = Pr[for every i, Z_i equals X_i or Y_i],
    B = R U,
    Delta = log R - H(p).

Logs in the proof are natural. Set

    kappa(r) = max(1, r*(r log r-r+1)/(r-1)^2),
    K = min_i kappa(r_i),
    G = 2^[(k-sum_i 1/r_i)/(1+2 log(2)/K)].

Then

    B >= G.                                                      (1)

The empty box case k=0 has B=G=1. For every nonempty box G >= 2^[k/(2+4 log(2))] > 2^(k/5). If min r_i tends to infinity, G=2^[(1-o(1))k], with no growth condition relating the side sizes to k. For the uniform product law the exact value of B is product_i(2-1/r_i), so the exponential rate in the large-alphabet limit is optimal. This is not a claim of sharpness for fixed small r_i.

### A new probability law supported on the crossover event

For a random subset S of the coordinates, each of the 2^k masks equally likely, first sample Z from p. Given Z and S, sample X from p conditioned on X_S=Z_S, and independently sample Y from p conditioned on Y_{S^c}=Z_{S^c}. These conditional laws are defined almost surely even for p with zero atoms. Write Q for the resulting law of (X,Y,Z) after forgetting S, and P=p tensor p tensor p for the original independent law. Every outcome of Q is in the crossover event. Put

    f = E_S H(Z_S),
    d = log R - 2 f >= 0.

For a fixed S the likelihood ratio of the generated triple to P, on its support, is 1/[p_S(Z_S) p_{S^c}(Z_{S^c})]. Thus the joint relative entropy of the generated (S,X,Y,Z) to the independent law Uniform(S) tensor P is exactly 2f. The chain rule for relative entropy gives

    D(Q || P) = 2f - I(S;X,Y,Z).

If a(x,y,z) counts coordinates where x_i=y_i=z_i, the number of compatible masks of that triple is exactly 2^a: each coordinate with only one agreement forces the mask bit and the others are free. Consequently

    I(S;X,Y,Z) >= (k-E_Q a) log(2).

The information cost of any law supported on an event of P-probability U is at least -log U (condition P on that event and use nonnegative relative entropy). Combining the last three displays yields the distribution-sensitive inequality

    log B >= d + (k-E_Q a) log(2).                               (2)

Also P(Z=X)=sum_z p(z)^2 <= U and H(p) >= -log sum_z p(z)^2, so

    Delta <= log B.                                               (3)

This step is valid for arbitrary dependence and uneven or missing atoms.

### Control the number of ambiguous mask bits via conditional entropy

For coordinate i let T be a uniform subset of the other k-1 coordinates. Define

    d_i = E_T [log r_i-H(Z_i | Z_T)],
    C_i = E_{T,Z_T} sum_v Pr(Z_i=v | Z_T)^2.

In the generated law, whichever of X,Y is forced to match Z at i does so with probability one, and the other is a fresh conditional draw given Z_T, with T uniform as above. Therefore E_Q a = sum_i C_i.

For fixed S, conditional subadditivity gives

    sum_{i notin S} H(Z_i | Z_S) >= H(Z_{S^c} | Z_S)
                                = H(p)-H(Z_S).

Averaging over S, each i is outside S with probability 1/2 and the remaining mask is uniform on the other coordinates. Rearranging yields

    sum_i d_i <= log R - 2 H(p) + 2 f = 2 Delta - d.             (4)

The following elementary collision/entropy inequality, for every probability vector q of length r, strengthens the naive Pinsker bound when r is large:

    log r-H(q) >= kappa(r) [sum q_j^2 - 1/r].                     (5)

For coefficient 1: Pinsker gives D(q||u) >= ||q-u||_1^2/2, which is >= ||q-u||_2^2 because q-u sums to zero (the positive and negative parts each have l1 mass ||q-u||_1/2). For completeness the Pinsker step follows by the log-sum inequality on the positive and negative parts and the binary relative entropy second derivative >=4. For the other coefficient put t=r q_j. The function

    g(t)=(t log t-t+1)/(t-1)^2

is nonincreasing on [0,infinity), with continuous values at 0 and 1. Its derivative has sign given by [2(t-1)-(t+1)log t]/(t-1)^3, which is nonpositive: log t-2(t-1)/(t+1) is increasing from its zero at t=1, since its derivative is (t-1)^2/[t(t+1)^2]. As 0<=t<=r, multiply g(t)>=g(r) by (t-1)^2/r and sum over j. The numerator sums to D(q||u), and the square factor sums to r(sum q_j^2-1/r). This proves (5) including zero coordinates by continuity.

Applying (5) to the conditional laws gives C_i <= 1/r_i+d_i/kappa(r_i). Thus (2) and (4) imply

    log B >= d + log(2)*(k-sum_i 1/r_i-(2 Delta-d)/K).

Since d>=0 and Delta<=log B by (3),

    (1+2 log(2)/K) log B >= log(2)*(k-sum_i 1/r_i),

as asserted. One can keep d and individual d_i/kappa(r_i) in the stronger distribution-sensitive version instead of using the common K. Since K>=1 and each r_i>=2 the universal exponent exceeds k/5. Moreover kappa(r) is asymptotic to log r-1, so as the smallest side tends to infinity the exponent divided by k tends to one. No estimates involving the size of a separated mask code are needed.

## Exact application to an ordinary B3 set and partial residue mass

Let P0 be a finite ordinary integer B3 set in [0,N] of size m>0. Fix pairwise coprime moduli q_i with Q0=product q_i, and allowed subsets of residues of cardinalities r_i (omit singleton coordinates from the mask calculation, not from Q0). Let R=product r_i, and let delta be the fraction of P0 in the CRT rectangle. Conditional on all three samples being in that rectangle, apply (1) to their possibly dependent residue vectors. The exact integer signed sum X+Y-Z has a residue in the rectangle whenever the mask event occurs, so its independent probability is at least delta^3 G/R.

For ordered triples of P0, at most 2m^2 are improper (negative vertex equals a positive vertex). Every proper signed integer has at most two ordered representations: equality of two signed triples and the ordinary B3 condition force the negative vertices to agree and the positive unordered pairs to agree. All the signed integers are in [-N,2N], with at most floor(3N/Q0)+1 possible integers per residue. Consequently

    delta^3 G <= 2 R^2 (floor(3N/Q0)+1)/m^3 + 2R/m.             (6)

Along any sequence of prefixes with m>=c N^(1/3) and a limiting law of fixed residues, taking the limit yields

    delta^3 <= 6 c^(-3) R^2/(Q0 G).                              (7)

Unlike the previous mask-code estimate this controls even boxes whose sides are only moderately large. For example choose a fixed eta>0, eta<1, and a fixed r0 sufficiently large that every rectangle with r_i>=r0 has G>=2^[(1-eta/2)k]. Whenever r_i^2/q_i <= 2^(1-eta) on every nontrivial coordinate (and at most 1 for singleton factors), (7) gives delta <= (6/c^3)^(1/3) 2^(-eta k/6). This is a genuine partial-concentration statement, not just a support lower bound: it allows arbitrary outliers and dependency. Families with r_i near sqrt(q_i) no longer require side sizes exponential in k to obtain an almost full exponential penalty.

For scattered digit projections use the same Euclidean carry argument as CRTMaskCodeConcentration.md: each allowed side S_i is enlarged to S_i^+=S_i+{-1,0,1}, with product of enlarged cardinalities R^+. For a base-b prefix in [0,M) with M=b^d and selected digit-block alphabet product Q0, exactly 3M/Q0 signed integers in [-M,2M) realize each projected vector. In place of (6) we obtain

    delta^3 G <= 6 M R R^+/(Q0 m^3)+2R/m.                       (8)

The G factor depends on the original sides, not their carry enlargements. In particular long digit-block sides with r_i^2 close to alphabet size and bounded relative carry enlargements can be treated jointly, provided the improper term is negligible compared with G. This remains an exact integer counting inequality, not a modular uniqueness assumption.

## Reproduction, audit, and limitations

verify_entropy_crossover.js (commit ff5034b7d9ccf728d04660d558caa8e84260b9f2) independently enumerates 120 weighted laws on 12 box shapes, including zero atoms, diagonal support, parity, uniform, skew and pseudorandom weights. It checks 938870 integer triple choices and 15340500 exact mask-membership conditions, including the exact posterior mask-support count. It also checks 6796 conditional KL comparisons, 310 mean conditional collision inequalities, 360 entropy identities (mass, all-equal expectation, relative-entropy chain rule), and 600 final inequalities numerically. Floating logarithm checks are sanity tests, not certified analytic inequalities. No Lean kernel certificate is claimed; the proof above supplies the analytic reasoning.

Read the latest worker STATE, compared all 29 intervening commits since the preceding STATE update, and read PrefixTransplantation, MarkedShellRecurrence, GapOracleReconstruction, ScatteredDigitInformation, SidonSignedEscape, CRTMaskCodeConcentration and the current physical-count module. The official desk brief still lists the exact root open and zero active agents. The new entropy argument is distinct from the inspected separated-mask argument and the earlier digit projection/collision-entropy notes; this is not an exhaustive priority claim over the entire literature or branch history.

Re-audited all four original range receipts, frozen opening checkpoint, and successful hosted run 47496292885. The counts 33608892 + 1420726015 + 1520066998 + 952479364 + 1508493540 = 5435374809 exactly cover all 38690 seeds; source and binary pins match. The independent strict receipt and kernel witness receipt were read again. No completed search was repeated. The positive witness is kernel-verified; the exact global lower bound is not promoted from the computational result.

The new constraint only applies when a hypothetical critical sequence has enough concentration in sparse rectangles. Nothing here proves that such a concentration must occur for an unrestricted B3 sequence. The finite-prefix divergence obligation remains open; no exact root submission or reassignment is claimed.
