# Simultaneous partition consistency: orthogonal row and template debits

Follow-up to cycle-template-transport.md. Let the vertex partition have k
classes, q^j their indicators, h^j=B(1-q^j)+Cq^j, and H0 the matrix
whose columns are the independent old interval+moment+partner optimal
vectors h0^j. Write the actual matrix Hmat=(h^j), difference D=Hmat-H0,
and let X have columns x^j, the union of template-neighbor classes.

An additional exact original-graph constraint, not in the previous
independent fixed-label minimizations, is

    sum_j h^j = (k-1)b+c = g+(k-2)b.

Define the row defect e=g+(k-2)b-H0 1_k. Each old column has the same
sum as the corresponding actual column. Thus sum_v e_v=0, D has
column sums zero and row sums e. Orthogonally decompose

    D=e 1_k^T/k+Z,

where Z has both row sums and column sums zero. Exactly
||D||_F²=||e||²/k+||Z||_F². Projection optimality of each old column
gives ||Hmat||_F² >= ||H0||_F²+||D||_F².

As in the previous note let R_H=4T/3+sum_j (x^j)^T(b-Aq^j),
gap=<X,H0>-R_H, and let Xdc be X with both row and column means
subtracted and grand mean added back. Actual triangle allocation
requires <X,Hmat><=R_H, hence

    <Xdc,Z>=<X,Z> <= -gap-<X,e1_k^T/k>.

Put G=(gap+<X,e1_k^T/k>)_+ and V=||Xdc||_F². If V=0, feasibility
forces G=0; otherwise Cauchy-Schwarz gives the strengthened debit

    ||Hmat||_F² >= ||H0||_F² + ||e||²/k + G²/V.

This is the exact minimum squared difference in the relaxation
consisting only of the prescribed column sums, row sums and one
template halfspace: choose the doubly-centered residual -G Xdc/V.
This does not assert that the vector lies in the old convex sets or
is realizable as a graph. It never weakens the preceding
column-centered halfspace debit: the new affine constraints define
a subset of the previous feasible residuals.

For a regular triangle-free class template, including every odd
cycle, the row sums of X are its constant degree, hence
<X,e1_k^T/k>=0 and double-centering equals column-centering. The
row-sum debit and template debit are then **additive**:

    ||Hmat||_F² >= ||H0||_F² + ||e||²/k
                           + gap_+² / ||X-columnmeans||_F².

These are genuine additional joint constraints; no assumption of
regularity of the original graph. The symmetric odd-cycle quotient
separation in cycle-template-transport.md also satisfies all linear
row/column consistency and symmetry identities (h is formed from
that single symmetric C matrix), so template incidence is not
implied by them. The separation is of quotient relaxations only.

Exact audit: 131 genuine C4-free graph executions (113 irregular),
2442 partitions with all independent earlier optima partner-feasible,
1070 positive row defects. 2442 cycle and 2442 path template ledgers,
1070 strict improvements over template-only debit in each collection,
12 cycle and 5 path ledgers with both row and template contributions
positive. Two byte-identical executions. Counts overlap earlier
controls; partitions not independent graphs.

Regular expanded Petersen N=14,d=3 (same partition in earlier note):
old squared norm 3511/12; template gap 1/6, centered norm 115/7,
template-only debit 7/4140, row-sum debit 31/60, combined debit 1073/2070,
actual squared norm 306. Hence summed K=1 far-slot cap further drops
by 31/120 from the template-only cap 8597569/4140.
Another regular control has path gap -1/6 (no prior template debit),
cross term 7/30, corrected gap 1/15, double-centered norm 491/35,
row cost 9/20 and combined debit 39799/88380. This demonstrates
that row consistency can activate an otherwise inactive template cut.

Local SHA256:
erdos552_partition_consistency_audit.py
6489bb2da4b8824acd32f496988a464a01b5170c3decddf5cbd630c10ba8a130
erdos552_partition_consistency_audit.json
61829241eb814016be5016f575874cdb36bc7694260fbf92ec1842df443d71df
Local attachments require earlier cycle-template, graph and projection
helpers. No complete remote audit bytes claimed.

At every fixed Ramsey offset the same normalized row identity gives
sum_j h_normalized^j = 1+(k-2)t+o(1) in L² (bounded surplus).
It strengthens the previous summed limiting cap by the normalized
row and template debits. Full graph extraction and asymptotic
arguments mathematical. Root remains open; no universal forbidden
orders, no canonical submission.
