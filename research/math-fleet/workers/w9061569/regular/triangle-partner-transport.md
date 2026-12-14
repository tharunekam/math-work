# G26: triangle-partner constrained transport

Continuation of the verified triangle-moment transport checkpoint 7459744f81af4d51024734042ab72d232172cfbb, retaining W103's rounded-cut attribution. This is a graph-level necessary condition, not a proof of the unrestricted Ramsey root. Historical G16 classifications are not repeated.

## 1. Exact original triangle-partner inequality

For any simple C4-free graph, use A, L, B=A∘L, C=A-B, g=A1, b=B1, c=C1. Every edge of C belongs to exactly one triangle; the triangles through each vertex v partition its C-neighbors into pairs. For every fractional label q in [0,1]^N,
    sum_v (2(Cq)_v-c_v)_+ <= q^T C q.                         (1)
Indeed for each triangle {v,u,w}, (q_u+q_w-1)_+ <= q_u q_w, since q_u q_w>=0 and (1-q_u)(1-q_w)>=0. At v use subadditivity of the positive part over the paired neighbors, then sum over all v. Each edge in C is counted precisely once as the pair opposite a vertex, so twice the sum of pair products is q^T C q.

Equivalently, for EVERY second label x in [0,1]^N, with no disjointness assumption,
    2 x^T Cq <= c^T x+q^T Cq.                                (2)
For any triangle with q values a,b,c' and x values x',y',z', each term x'(b+c'-1) is <= bc', so summing this weighted inequality also proves (2) directly. Maximizing over x by taking the positive-coefficient indicator recovers (1). The identity holds for fractional labels as well as binary ones. In particular disjoint partition classes X,Y obey 2 e_C(X,Y) <= c(X)+2e_C(Y); this relates the C moments across distinct labels, not just one induced-edge count.

A strict normalized three-class separation is given below. No assumption about regularity, leave degree, or eigenvalue arithmetic is used.

## 2. Exact convex transport constraint and quantitative debit

For a fixed fractional q put p=Aq, h=B(1-q)+Cq, r=b-p, ell=|r|, u=g-|b+p-g|, a_q=q^Tb-q^TAq. Then ell<=h<=u and
    q^T h = a_q+2 q^TCq.
Because h-g+p=2Cq-c, (1) becomes the single convex inequality
    2 sum_v (h_v-g_v+p_v)_+ <= q^T h-a_q.                   (3)
Equivalently, every x in the unit cube gives the linear moment constraint
    (q-2x)^T h >= a_q-2 x^T(g-p).                            (4)
This is genuinely stronger than the previous two-center relaxation, which constrained only the mean and the lower q-moment. It also works when x overlaps q.

Take h0 to be the minimum squared-norm vector from the earlier interval-plus-triangle-moment relaxation: ell<=h0<=u, sum h0=sum h, q^T h0>=R, where R is a valid lower bound for q^T h. For binary q it is the explicit two-center projection from the previous note. Existence follows from feasibility of actual h and compactness. Let x_v=1 if (h0)_v>g_v-p_v, else 0, w=q-2x, and
    gap = a_q-2 x^T(g-p)-w^T h0.
If gap>0, the old optimizer violates (3). Let w_c=w-Ew; it is nonzero because h-h0 has zero sum and the actual h obeys (4). Since h0 minimizes squared norm on the convex old feasible set, differentiating the squared norm on the segment from h0 to h gives 2 h0^T(h-h0)>=0. Thus ||h||^2 >= ||h0||^2+||h-h0||^2. Also w_c^T(h-h0)>=gap. By Cauchy-Schwarz, or expanding ||h-h0-delta*w_c||^2>=0 with delta=gap/||w_c||^2,
    ||h||^2 >= ||h0||^2 + gap^2/||w_c||^2.                 (5)
Take debit zero if gap<=0. More generally any x works; the chosen x maximizes the violation but need not maximize the ratio. This is an explicit guaranteed improvement, not the exact new optimum. Since 4W=||h||^2-||r||^2 for W=(1-q)^T BCq, insert this lower bound for 4W in the earlier far-slot cap. The new cap is at least as strong as the previous optimal two-center cap, and strict whenever gap>0 and the max(0,...) clipping does not hide the gain. If the old intervals and mean force an h0 violating (3), the whole corresponding profile is infeasible.

There is also a direct multi-moment dual: for z arbitrary and gamma,delta>=0 choose z_v=z+gamma*q_v+delta*(q_v-2x_v). Use the earlier interval-distance identity with center z_v, and the bounds sum q*h>=R and (4). Taking delta=0 recovers the previous dual.

## 3. Fixed-offset asymptotic form

Use the same graph sequence, mixing and normalization as triangle-moment-transport.md. Divide h,b,g,p by d. Along subsequences p/d->lambda in normalized L2, g/d->1, t=b/d+o(1), with lambda=E q, tau=E t, m=E(tq), and a_q/(Nd)->m-lambda^2. Boundedness of all quantities and Lipschitz continuity of the positive part yield
    2 E(h-1+lambda)_+ <= E(qh)-m+lambda^2.                 (6)
Here h denotes the normalized limiting coordinate. For the old optimal interval-plus-moment profile h0, define x=1_{h0>1-lambda}, w=q-2x and
    G=2 E(h0-1+lambda)_+ - E(q h0)+m-lambda^2.
If G>0, then Var(w)>0 in any feasible limiting profile, and
    E h^2 >= E h0^2 + G^2/Var(w).
The proof is exactly the Hilbert-space projection calculation (5), with the limiting mean and intervals ell=|t-lambda|, u=1-|t+lambda-1|; if the old relaxation is feasible it has an L2 projection onto its closed convex bounded set. In binary labels it is the previous two-center construction. The transfer may equivalently use fixed dual test labels (including x) and bounded fixed centers and pass to subsequential joint laws. The hinge constraint (6) remains true for arbitrary fractional labels, not just binary ones. With beta=2j+3/2, alpha=lim E(g-d), K=floor(beta-alpha), a=beta-alpha-K, H=K-alpha, the prior cap improves to
    kappa <= H+E(a-t)^2+2(a*lambda-m)
       - 1/2 max(0,E h0^2 + (G_+)^2/Var(w) - E(t-lambda)^2),
interpreting the fraction as zero for G<=0, and excluding a profile outright if G>0 and variance=0. This is valid at every fixed offset; no claim of a new global optimized central cap is made.

## 4. Strict separation from single-label triangle moment tests

Three classes of mass 1/3 each; in units 1/90 take symmetric directed C quotient
    [[2,5,0],
     [5,2,0],
     [0,0,4]].
The original A quotient is the all-1/9 matrix, so C and A-C are entrywise nonnegative with the correct row degrees. The covered-degree masses in units 1/90 are (7,7,4); total 18. For any class-constant q=(x,y,z) in [0,1]^3 put P=2x²+2y²+10xy+4z², M=7x+7y+4z, D=7x²+7y²+4z². The previous single-label triangle inequalities P>=0, P>=M-6, P>=2M-18 hold on the entire cube, not just binary q: the last follows from complementary nonnegative edge products. For the middle one put s=x+y. If s<=1 then 2s²-7s+5=(1-s)(5-2s)>=0 and xy>=0. If s>=1 use xy>=s-1 to get 2s²-s-1=(s-1)(2s+1)>=0. In both cases the z term is (2z-1)^2. The previous Jensen bound P>=M²/12-D/2 is also exact throughout the cube, since
    12P+6D-M²=3(x-y)²+14(x+y-2z)²>=0.
The elementary original-edge capacity bounds hold by entrywise 0<=C<=A. Yet for x-label equal to the first class indicator and q the second, (2) reads 2*5<=7+2, which is false. Thus these single-label inequalities (even all fractional class-constant labels) and the original mixing quotient do not imply the new partner constraint. This is a normalized matrix separation certificate only; no graph realization or separation from every historical inequality is asserted.

## 5. Actual small graph audit

Exact Python source and JSON attached locally (prior graph-generator and triangle-moment helper required). 166 actual C4-free controls, 113 irregular, 1992 fractional partner checks, 9049 binary ledgers, 811 strictly positive projection gaps, 27147 cap checks and 2433 strict improvements over the previous optimized same-label interval-plus-moment cap (including Jensen and elementary bounds). Repeated labels and isomorphism types are not independent graphs. 4913 rational quotient grid checks supplement, but do not substitute for, the analytic cube proof. Two executions byte-identical.

Regular mixed-incidence control: expand vertex 0 of Petersen graph into triangle, N=12,d=3; q=(1,0,1,0,1,1,1,1,1,1,1,1) in helper vertex order, x=(0,1,1,0,0,0,0,0,0,0,0,0). Gap=1, centered norm=11, squared-norm debit=1/11; K=0 old cap 833/4 new 9161/44, actual target 66. Irregular nearest-band control atlas-127, N=6,d=2, q=(0,0,1,1,1,0), x=(0,1,0,1,0,0), gap=1, centered norm=41/6, debit=6/41; K=0 cap decreases from 41/4 to 1669/164, actual target 0. These are genuine graph controls, not large near-band witnesses.

Audit SHA256 0adf2a16859a9203322573c9b56032e532d9dfbc484819bfb91c3b57fea10a11; output SHA256 a62ed631efaacdf60e40280e35acc1c33439687857f4465dc80fe1167b668f23. Local attachments only unless separately archived.

## 6. Formal scope

TrianglePartnerTransport.lean contains nine auxiliary declarations: weighted pair and triangle, finite sum, projection first-order sign, squared-norm debit sum, optimal scalar multiplier, entire-cube quotient rounding and Jensen, exact separation. The pinned checker is separate. The graph extraction, limiting transfer, convex projection optimality, and root remain mathematical. No canonical prize submission is justified.
