# Variance-sensitive deletion and a wider exact cross-scale window

Written restricted theorem, not a proof of the root. This strengthens SparseFlatClouds.md by replacing its pointwise deletion loss with a variance estimate over the original cloud. It works with no modular B3 assumption on the cloud; only the ambient integer set must be B3.

## 1. Fourier estimates

Let B be a q-element subset of G=Z/MZ, M=q^3-1, with |F_B(k)| <= C sqrt(q) for k != 0, where F_X(k)=sum_{x in X} exp(2 pi i k x/M). For a consecutive cyclic interval I of h residues, put L=1+log M. The geometric series bound gives sum_{k!=0}|F_I(k)|/M <= L, and Parseval gives sum_k |F_I(k)|^2=Mh. Both apply to translated intervals, including -I.

Define N_I(b)=|B intersect (b+I)| and mu=qh/M. Fourier inversion writes N_I(b)-mu as a sum over k != 0 with coefficients of absolute value |F_B(k) F_I(k)|/M. Expanding the square and summing over b in B, the diagonal k=l terms have a factor q, while every off-diagonal term has a factor F_B(k-l) of magnitude at most C sqrt(q). Thus
    V_I := sum_{b in B} |N_I(b)-mu|^2
         <= C^2 q^2 h/M + C^3 q^(3/2) L^2.                 (1)
In particular, for any deletion set D subset B of size t, Cauchy-Schwarz gives
    sum_{b in D} N_I(b) <= t mu + sqrt(t V_I).             (2)
The same holds for -I. This is independent of the deletion set, which may be chosen adversarially.

For any consecutive cyclic interval J, let B_J=B intersect J. Multiplication by 1_J and Fourier convolution give, at every k,
    F_{B_J}(k) = (q/M) F_J(k) + R(k),
    |R(k)| <= C sqrt(q) (1+L).
Indeed the k-th coefficient of the product is M^(-1) sum_l F_B(l) F_J(k-l); separate l=0 and use the full L1 bound (the zero coefficient of F_J contributes at most M). The interval discrepancy at k=0 is also <= C sqrt(q)L by the direct inversion argument.

The ordered pair count P(J,I)=sum_{b in B_J} N_I(b) has main term |B_J|mu. Bounding the nonzero Fourier terms via the preceding decomposition and |F_I(k)|<=h yields
    |P(J,I)-|B_J|mu|
      <= C q^(3/2) h L/M + C^2 q (1+L)L.                 (3)
For the first term use sum_{k!=0}|F_J(k)F_I(k)| <= h M L, and for the second use sum_{k!=0}|F_I(k)|<=ML.

## 2. Exact pairs after deletion

Take ordinary representatives of B in [0,M), J=[3M/8,5M/8] intersect Z, and I=[x-H,x+H] intersect Z, where 2H<x<=M/16 and H<=M/32. These are ordinary intervals with no wrap. Every pair counted by P(J,I) has its ordinary difference d-b in [x-H,x+H]: b is central, the possible integer d lies in [M/4,3M/4], and the residue has a unique representative there. In particular b<d.

For q sufficiently large, |B_J|>=q/5 from interval discrepancy. Remove any t<=q/100 vertices. A pair lost through its first endpoint contributes to sum_{b in D} N_I(b), and a pair lost through its second endpoint contributes to sum_{d in D} N_{-I}(d); bounding via the full cloud only increases the counts. Therefore, writing h=2H+1 and V_* for the right side of (1), the surviving exact pairs satisfy
    P_survive >= (q/5-2t) qh/M
       - C q^(3/2) h L/M - C^2 q (1+L)L - 2 sqrt(t V_*).  (4)

This is an explicit quantitative improvement over the pointwise deletion estimate in SparseFlatClouds.md. In particular suppose t<=q/100 and t<=q^beta for 0<=beta<=1 (for beta=1 retain the 1% cap). For fixed C,beta, if
    H / [ q^2 (1+L)^2 + q^(7/4+beta/2) (1+L) ] -> infinity,
then P_survive >= H/(4q) for all sufficiently large q, uniformly in x and in D. To verify this, compare each error in (4) to q^2 h/M, which is comparable to H/q. The first ratio is O_C(L/sqrt(q)); the second is O_C(q^2(1+L)^2/H). Use sqrt(u+v)<=sqrt(u)+sqrt(v) in the deletion error. Its diagonal ratio is O_C(sqrt(t q / H)), bounded by O_C(sqrt(q^2/H)), and the off-diagonal ratio is O_C(q^(7/4+beta/2)L/H). All tend to zero under the displayed condition. The main coefficient is at least 9/50 and h>=2H; hence the claimed constant 1/4 is valid.

For 1% deletion (beta=1), it now suffices to have H >> q^(9/4) (1+L)^2, instead of q^(5/2)L. For t<=q^(1/2), including zero deletion, H >> q^2(1+L)^2 suffices. Here >> is used only in the asymptotic sense that the ratio tends to infinity, not as an unspecified fixed constant.

## 3. Wider power bands and exact signed capacity

Retain the ambient hypotheses of SparseFlatClouds.md: A is an integer B3 set with |A intersect [0,Y]|>=c Y^(1/3) eventually, translated clouds in [T,T+M) satisfy 0<=T<=KM and the spectral bound above, and A contains all but at most t cloud vertices.

Set s=max(2,7/4+beta/2). For any fixed epsilon>0 with 1+epsilon<3/s-epsilon, use a common integer H and the range
    H^(1+epsilon) <= M <= H^(3/s-epsilon).
The lower bound ensures H/M -> 0. The upper bound gives q^s (1+log M)^2=o(H) uniformly, so (4) supplies >=H/(4q) surviving exact pairs for every x in A intersect (2H,M/16]. Positive triple packing gives |A intersect [0,Y]|=O((Y+1)^(1/3)); therefore the anchor set has >=c1 q points for a constant c1>0 depending only on c, uniformly in the band.

Each anchor and surviving pair supply the exact integer x+(T+b)-(T+d) in [-H,H], with x<T+b<T+d. Uncancelled signed triple injectivity makes these values distinct across all such choices, including across occurrences whose central bands are disjoint, since the negative vertex T+d identifies its band. Each occurrence consumes >=c1 H/4 integers in a common window of size 2H+1. Hence there are O_c(1) such mutually disjoint occurrences in the entire power band. The signed injectivity step is already kernel verified in SignedPacking.lean; no congruence has been substituted for an exact integer equation.

Consequently, for any fixed 1<r<3/s, each sufficiently large interval of moduli [X,X^r] admits at most O_c(1) geometrically separated occurrences (successive moduli at least 4(K+1) apart). Indeed choose epsilon small so r<(3/s-epsilon)/(1+epsilon), and take H=floor(X^(1/(1+epsilon))); the band contains [X,X^r] for large X. In particular:
* with deletion of up to 1% of vertices, every r<4/3 is allowed;
* with deletion at most sqrt(q), every r<3/2 is allowed.

The previous argument in SparseFlatClouds.md used the specific ratio exponent 23/21. Even optimizing its pointwise estimates could only reach r<6/5. This wider range is a consequence of the genuine variance estimate (1), not just a change in constants. The overall O(log log X) count for a geometrically separated family remains the same.

## Boundary

The desk's concentration theorem concerns typical scales and continuum limits, while this argument controls exact integer differences in a common mesoscopic window and allows a quantitative deletion budget. It does not imply that arbitrary B3 shells are Fourier-flat, nor that positive critical density forces these cloud occurrences. It permits arbitrarily lacunary occurrences and does not establish the cubic deadline unboundedness. The Fourier estimates and asymptotic theorem are written proofs, not end-to-end Lean declarations. Inputs are elementary finite Fourier inversion, Parseval, Cauchy-Schwarz, and previously verified signed-triple injectivity. The Bose-Chowla example inherits Katz's character bound as in the previous note. No official root submission is justified.
