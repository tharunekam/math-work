# Robust cross-coordinate concentration bound via separated masks

Written necessary condition for the exact open B3 root. It recovers the previous run's uncommitted CRT crossover argument and strengthens it: the rectangle may hold only part of the probability mass, its individual sides need not be large, and the same method works for separated digit blocks with exact carries. It uses neither a modular B3 assumption nor independence of residue coordinates.

## Abstract weighted box lemma

Let S=product_i S_i be a finite Cartesian box, with r_i=|S_i|>=2, R=product_i r_i, and k coordinates. Singleton coordinates may be omitted. Let X,Y,Z be independent with the same arbitrary distribution p on S (the coordinates inside each sample can be arbitrarily dependent). Let U be the probability that each Z_i equals at least one of X_i,Y_i. Write B=RU and L=2^floor(k/16). Then

    U >= L/(16R).                                               (1)

More generally one may replace L by any size of a binary mask family F such that, for distinct masks s,t, product_{i in s symmetric_difference t} r_i >= L^4. For example all 2^k masks are available if min r_i >= 2^(4k).

Proof. For a mask s let E_s be the event Z agrees with X on s and with Y on its complement. For any law h on the box,

    Pr_h(E_s) = E_h[h_s(Z_s) h_complement(Z_complement)] >= 1/R.

Indeed Jensen for the logarithm bounds the log of the expectation below by -H(h_s)-H(h_complement), which is >= -log R. This applies also to laws with zero atoms: the displayed marginals are positive at sampled Z. The diagonal event Z=X gives sum p(z)^2<=U=B/R and B>=1. Discard all atoms of mass >2B/R. Their total mass is <=1/2 by the squared-mass estimate. Renormalize the retained atoms to h; max h<=4B/R. If s!=t, membership in both events forces X_i=Y_i=Z_i on the symmetric difference. On agreeing coordinates X_i,Y_i are free and Z_i is prescribed. There are precisely R^2/product_{i in s symmetric_difference t}r_i ordered choices of the three box points. Hence

    Pr_h(E_s intersect E_t) <= 64 B^3/(R product_{i in s symmetric_difference t} r_i).

Suppose B<L/16. For the stipulated family, the sum of pair intersections is <= (L choose 2)*64 B^3/(R L^4) < L/(2R). Bonferroni therefore gives Pr_h(union E_s)>=L/(2R). Since the retained p-mass is at least 1/2, U>=Pr_p(union E_s)>=L/(16R), contradicting B<L/16.

For the unconditional family, greedily select masks at Hamming distance at least floor(k/4)+1. Each chosen mask excludes at most V=sum_{i<=floor(k/4)} binom(k,i). The binomial estimate V<=3^(k/4)*(4/3)^k < 2^(15k/16) (k>0) shows that at least L masks can be chosen. Their symmetric-difference product is >=2^(floor(k/4)+1)>=L^4. The case k=0 is immediate. This proves (1).

## Exact B3 finite prefix and robust residue obstruction

Let P be an ordinary integer B3 set contained in [0,N], m=|P|>0. For pairwise coprime moduli q_i let Q=product q_i; choose any nonempty residue sets S_i, with R=product r_i and k the number of r_i>=2. Let delta be the fraction of P whose residue vector lies in the corresponding CRT rectangle. If delta>0, condition the uniform law of a P-element on this event. Equation (1) applies to its residue vector. Three independent conditional samples satisfying the mask event have X+Y-Z in the rectangle, because each output coordinate equals the remaining member. Thus the unconditioned probability of a signed sum in that rectangle is >=delta^3 L/(16R).

Conversely there are at most 2m^2 ordered improper records (negative element equal to a positive element). Every other signed integer label has at most two ordered representations: B3 fixes its negative entry and its unordered positive pair, by adding the opposite negative entry and cancelling. The signed label belongs to [-N,2N], in which each residue class modulo Q has at most floor(3N/Q)+1 representatives. Consequently

    delta^3 L/16 <= 2 R^2 (floor(3N/Q)+1)/m^3 + 2R/m.          (2)

This is a finite bound, with no assumption about distribution inside the selected residue rectangle.

For an infinite ordinary B3 set with upper cubic density at least c>0 along some N tending to infinity, take any limiting CRT law on those prefixes with m>=c N^(1/3). For every fixed rectangle the limit of (2) gives

    delta^3 <= 96 c^(-3) R^2/(Q L).                           (3)

Thus sparse modular projections with a joint positive mass are quantitatively constrained. In particular if r_i^2/q_i<=2^(1/32) on all coordinates and k grows with all sides nontrivial, the limiting mass is O_c(2^(-k/96)), up to the harmless floor in L. The same applies to marginal approximate supports with summably small omitted masses: their intersection has mass at least one minus the sum of the omissions. It is not necessary that the whole set have any particular residue support. If the sizes permit the full mask family, replace L by 2^k for a stronger bound.

When each individual support is at most sqrt(q_i)+1, the earlier single-modulus result already excludes such exact supports at arbitrarily large moduli. Equations (2)-(3) add a joint, partial-mass bound, not a claim that the older single-modulus consequence is new.

## Separated digit blocks

For P subset [0,M), M=b^d, select disjoint blocks of digit positions, each of length ell_i and starting at h_i. The coordinate alphabet is Z/(b^ell_i) via floor(x/b^h_i) mod b^ell_i; put Q=product b^ell_i. Let S_i be any nonempty allowed subsets and S_i^+=S_i+{-1,0,1} within that cyclic alphabet; write R^+=product |S_i^+|. For three samples satisfying a mask, floor division of the lower residues of X+Y-Z produces carry -1,0,1 at every block. The projected signed label is therefore in product S_i^+, regardless of dependence between carries. Every projected vector has exactly 3M/Q integer preimages in [-M,2M). The same B3 signed uniqueness bound gives

    delta^3 L/16 <= 6 M R R^+/(Q m^3)+2R/m.                   (4)

In particular, at critical size m>=c M^(1/3), a partial-mass box with R R^+/Q growing more slowly than L is impossible if also R/m=o(L). Unlike the earlier single-block occupancy and arbitrary scattered-block entropy estimates, (4) counts simultaneous coordinate-swapping masks and gives an exponential penalty in the number of nontrivial sides. It does not require independent digit coordinates or exact no-carry arithmetic.

## Audit and gap

Independent integer tests (see verify_crt_mask_code.py) check 720 weighted mask lower bounds, 84 diagonal and 84 truncation inequalities, 3768 weighted intersections and 256 exact coding-volume inequalities. These checks do not replace the written proof, and it has not been kernel checked.

The worker STATE and 490 intervening commits were inspected; the compare response is capped, so branch-wide novelty is not certified. In particular the published ScatteredDigitInformation and SharpModularOldGapCapacity notes address different necessary conditions. The official desk remains open and reports zero active desk agents. The finite-prefix reduction and prefix graft receipt were consulted, as was MarkedShellRecurrence. All four final depth15-hosted-{0,1,2,3}.json receipts and opening checkpoint were freshly retrieved. Their visited counts sum exactly to 5,435,374,809, covering 38,690 seeds; the source and binary pins agree and all five jobs of 47496292885 succeeded. The independent strict workflow 47499924933 and positive witness 47510630714 succeeded as well. The latter receipt proves the witness, not the global numerical lower bound. No finite search was repeated. The current source audit does not establish a specific new composed numerical certificate.

The open gap is that general critical B3 prefixes need not concentrate in sparse Cartesian boxes. Neither (3) nor (4) proves that such a box exists. No root proof or disproof, official submission, or reassignment is claimed.
