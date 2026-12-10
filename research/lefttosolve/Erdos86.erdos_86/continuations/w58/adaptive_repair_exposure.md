# Adaptive repair packing with signed interaction exposure

Written mathematics, not an unrestricted solution or a kernel certificate. This strengthens adaptive_repair_packing.md: arbitrary deletions are allowed at every vacancy price if the additions form independent row patterns; arbitrary bounded repairs, including adjacent opposite additions, are controlled by a weighted exposure parameter.

## Exact pair interaction and a square-free correction

Let G be square-free in Q_n, n>=2, let Z count geometric empty squares, beta=4 lambda/(n-1), and Phi=e-beta Z for lambda>=0. Let Delta be the global raw score deficit. A repair R is an actual square-free G_R with changed physical edges A_R (additions) and D_R (deletions), endpoint support V_R, and gain g_R=Phi(G_R)-Phi(G)>=0.

For repairs R,S with disjoint vertex supports, any square changed by both has exactly two changed edges, opposite sides of the same row, one from each repair. A third changed edge would meet both and violate vertex disjointness. Define four counts:
* C_RS: both are additions and both unchanged perpendicular sides were present in G;
* P_RS: both are additions and the original square was empty;
* D_RS: both are deletions and the original square had exactly these two opposite edges;
* M_RS: one is an addition, one a deletion, and both perpendicular sides were absent.

For any vertex-disjoint family T, perform all changes temporarily, obtaining H (not necessarily square-free). Every newly full square must use changes from at least two repairs, since each individual repair is square-free. Thus its two changes are opposite additions, and the exact full-square count is sum_{R<S in T} C_RS. Inspecting the four original occupancy patterns gives the exact identity

    Z(H) - Z(G) = sum_{R in T} (Z(G_R)-Z(G))
                   + sum_{R<S in T} (P_RS+D_RS-M_RS).

In the mixed-sign case the deletion alone creates a vacancy and the simultaneous addition prevents it; hence the negative sign. If at least one unchanged side was present, the vacancy interaction is zero. All other squares are unchanged or changed by just one repair. Edge gain is additive.

Undo one added edge per full square, or use any vertex cover in the graph of offending opposite added edges. These edges belong to the addition union. Removing them destroys all full squares and cannot introduce one. At most sum C_RS edges are undone, and each undo costs at most 1+beta(n-1)=1+4lambda in raw score, because one edge is incident to n-1 geometric squares. The resulting actual square-free graph therefore has gain at least

    sum_R g_R - sum_{R<S} L_RS,
    L_RS = (1+4lambda) C_RS + beta(P_RS+D_RS).

This is valid for arbitrary repairs, including internal opposite additions or deletions. The negative mixed interaction may improve the estimate but is not used.

## Fractional exposure theorem

Take any finite family of nonnegative-gain repairs with nonempty |V_R|<=B and weights w_R>=0 satisfying sum_{R:v in V_R} w_R<=1 at every vertex. Define L_RS as above for disjoint supports and zero otherwise; define the weighted exposure q_R=sum_S w_S L_RS. Put t_R=1 when q_R=0 and otherwise t_R=min(1,B*g_R/q_R). Then

    sum_R w_R g_R t_R <= 8 B Delta.                         (1)

Proof: independently sample R with probability p_R=w_R t_R/(2B), and keep a sampled R only when no other sampled repair intersects its support. The total weight of repairs intersecting V_R is at most |V_R|<=B. Hence by the union bound the survival probability is at least p_R/2. Kept repairs have disjoint supports; any pair survives with probability at most p_R p_S. Apply the correction lemma and take expectation. Since gains are nonnegative,

    Delta >= (1/(4B)) sum_R w_R t_R g_R
             - (1/(4B^2)) sum_{R<S} w_R w_S t_R t_S L_RS
          >= (1/(4B)) sum_R w_R t_R g_R
             - (1/(8B^2)) sum_R w_R t_R^2 q_R
          >= (1/(8B)) sum_R w_R t_R g_R.

The middle step is 2 t_R t_S <= t_R^2+t_S^2. The last follows from t_R q_R<=B g_R (including q_R=0). No independence of survival events was assumed. A deterministic upper bound on q_R may replace q_R in the choice of t_R. Zero-gain or zero-weight repairs may be discarded.

For a missing edge e let F_G(e) count the incident squares having both perpendicular sides present and the opposite side missing. Let V_G(e) count incident empty squares; for a retained e let D_G(e) count incident squares consisting exactly of its two opposite edges. By the vertex-load constraint the total weight of other repairs changing any specified physical edge is at most one. Hence

    q_R <= (1+4lambda) sum_{e in A_R} F_G(e)
           + beta [sum_{e in A_R} V_G(e) + sum_{e in D_R} D_G(e)]
        <= (1+4lambda) sum_{e in A_R} F_G(e) + 4lambda |A_R union D_R|.

In particular, for bounded repairs with uniformly bounded total full-square exposure sum F_G(e), all repairs of gain at least epsilon have total fractional weight O_{B,k,lambda,epsilon,F}(Delta). The same is true without a pointwise bound if the weighted cross exposure q_R is uniformly bounded. This handles some internally adjacent opposite additions. It does not bound F_G(e) from square-freeness or global extremality alone.

## No deletion masks needed at positive price

Assume only that additions of each repair are independent in their own transverse row site cube (no two opposite additions within one repair), and that |A_R|<=k, |D_R|<=k, |V_R|<=B. Use the universal independent addition masks of adaptive_repair_packing.md, with common survival probability at least c_k>0, but no deletion masks. For each realized mask retain compatible repairs with their original weights. They still satisfy the fractional vertex-load constraint. Now C_RS=P_RS=0 for every disjoint compatible pair, and q_R<=beta(n-1)|D_R|=4lambda |D_R|. Indeed each deleted edge has at most n-1 possible opposite deletion partners, with total weight at most one per partner. Use (1) with deterministic t_R=1 if lambda|D_R|=0 and otherwise min(1,B*g_R/(4lambda |D_R|)), and average over the masks:

    sum_R w_R g_R min(1,B*g_R/(4lambda |D_R|))
       <= 8 B Delta / c_k,                              (2)

with the stated zero-denominator convention. Thus arbitrary deletion patterns, including many opposite pairs within a repair, are permitted. The loss of linear gain in the small-gain regime is quadratic, which is enough for any fixed positive gain threshold. In particular on the cofinal absolute-near-optimal facets (Delta/2^(n-1) -> 0), every bounded fractional packing of such repairs with g_R>=epsilon has total weight o(2^(n-1)), uniformly over adaptive supports. At lambda=0 the previous linear stationarity bound is sharper.

The obstruction remaining is constructive: nonzero vacancy has not been shown to imply a positive fractional packing of positive-gain bounded repairs. Arbitrary opposite additions can have large cross exposure, and (1) does not imply stationarity for them without control of that exposure. No global density bound, root proof, 683-edge witness, or publication is claimed.

## Exact finite replay

The companion JS independently scans full and vacant faces in actual graphs and checks the signed cross formula, the literal correction and integer-scaled priced score, pair thinning and Young bounds, and arbitrary three-repair subset recombinations. All Q2 and Q3 square-free graphs are included; Q4 uses 24 deterministic greedy samples. Repairs have at most three changes in Q2/Q3, two in Q4; triple families are sampled. The fractional selection inequality and the cofinal limit are written proofs, not finite extrapolations.

Exact connector-side output:
{"schema":1,"graphs":{"2":15,"3":2902,"4":24},"repair_checks":687372,"disjoint_pairs":2934930,"face_interactions":2564427,"full_faces":147442,"positive_add_vacancy":219260,"positive_delete_vacancy":224989,"negative_mixed_vacancy":438630,"correction_checks":2934930,"priced_bounds":11739720,"thinning_checks":3789232,"independent_add_pairs":2110561,"independent_add_deletion_bound":2110561,"triple_families":296,"triple_subset_checks":2368}
