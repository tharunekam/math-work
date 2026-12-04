# Independent audit of the 1/40 deleted five-cycle collar

## Result

The stronger collar argument is mathematically sound under the exact stated hypotheses. This is an independent mathematical and exact rational audit, not a fresh Lean kernel verdict. The new generic helper was still under hosted verification at the time of this review.

Reviewed source: C5Fortieth.lean Git blob74540110db570336a5c3154e859fe85b4a8654c1 at parent commit4ab680c572dbd19d1f4b6b55797f032f3296d6b8. Reviewed note: notes/20261204-fortieth-collar.md blob170bc3a4879b7c885eaf8140c82898244e67fb7c. Review completed 2026-12-04 20:06:29 UTC.

## Fraction bounds and complementary masks

The five nonadjacent good-class pair inequalities and sum(y)=1-e imply 1/5-e<=y_i<=1/5+e. Reassigned bad mass z is nonnegative and sums to e. For any full independent pair S=X_i+X_(i+2) and its distinct pivot k, 3S+X_k<=3*(2/5)+(1/5+e)+3e=7/5+4e<=3/2. Each X_k>=1/5-e>=7/40>0. Division therefore gives lambda=(1/2-S)/X_k>=1/3.

For a fixed pivot, the two full pairs are disjoint and cover the other four classes. Their residual numerators sum to X_k because total X mass is1. Hence the two fractions sum to1. Applying the lower bound to the partner gives lambda<=2/3. The proof's modular pair indexing agrees with this partition exactly: lambda(i,false)+lambda(i+4,true)=1.

## Averaged edge coefficients

Every class occurs fully in four of the ten masks and as pivot in two complementary masks. Its diagonal coefficient is therefore (4+lambda^2+(1-lambda)^2)/10. Convexity on [1/3,2/3] puts its maximum at an endpoint, yielding41/90<7/15. The proof deliberately uses the slightly weaker bound7/15, obtained from lambda^2<=(2/3)*lambda and the complementary sum.

For distinct classes, each summand is constant or linear in one pivot fraction; no mask has two distinct partial classes. Thus every off-diagonal coefficient is affine in the five independent complementary-fraction variables. Exact enumeration of all32 cube vertices and all25 ordered class pairs confirms legal coefficients are at least1/15, while off-diagonal illegal coefficients are at most1/3. The stored replay labels cube-vertex minima explicitly: a diagonal's true interval minimum is9/20 at lambda=1/2, so its cube-vertex minimum41/90 is not asserted as a global lower bound.

## Illegal-edge charging

Every actual illegal edge has two bad endpoints because every edge incident to a good vertex is cycle-legal. Any two nonadjacent C5 labels, including equal labels, have a common neighboring class. Triangle-freeness means the endpoints cannot both meet the same good vertex in that class, so their combined good-neighbor deficit is at least c=7/40.

The existing finite weighted charging identity gives c*I<=2eL. Symmetry and nonnegativity give2L<=D, where D is the full ordered legal missing mass. Since e<=1/40 and L>=0, c*I<=L/20<=D/40, hence I<=D/7. This handles ordered mass consistently; no factor-of-two change was introduced.

The averaged comparison is template_mean - D/15 + (7/15)I. Substituting I<=D/7 cancels the two defect terms exactly. The previously established template mean is at most1/25. Consequently one of the ten feasible fractional half-masks has ordered energy at most1/25, and the existing fractional-rounding bridge gives the target full-pair/pivot witness.

## Integration boundary

The103 finite coloring records depend only on graph adjacency and labels, so the increased deleted-mass threshold changes no finite witness. The actual catalog-to-half theorem must invoke exists_half_of_deleted_c5_fortieth (or its coloring variant), with deleted mass<=1/40, after the new helper is accepted. A previous endpoint whose premise is<=1/50 does not itself justify the enlarged region. This audit does not claim the final Erdos128 H1 theorem or any solver residual is closed.

## Other concrete correction in this checkpoint

The exact Disk8/Disk32 rational data draft was corrected to mark p, q and scale as noncomputable definitions. Real division otherwise triggers Lean code-generation errors. Numeric values, normalized facets and theorem signatures are unchanged. Current appendix b492bbf3bcaad7f2c3654f49a1eea6ee7d291281; standalone1859eb091f9757c46fb9d813a75b74000bc86d3c. Kernel status remains pending.
