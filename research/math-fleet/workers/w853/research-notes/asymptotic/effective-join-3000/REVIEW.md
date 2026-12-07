# Effective join at every order from 3000

The fifth-child comparison of the actual path-distance permanents extends across
both published finite endpoints. In normalized units q=L/n², the cutoffs at
3000 and 10000 use the same exact cofactor identities as the unbounded 425000
case. The 400–2999 Wick comparisons are separate inputs to a lower onset.

| Orders | Range to which cofactor comparison is applied | Upper bound on adverse term divided by q | Capacity gain divided by q |
|---|---|---:|---:|
| 3000–10000 | 0<q≤.24 | 1.0598506 | 1.058² |
| 10000–425000 | 0<q≤.24 | .964733 | 1.06² |
| ≥425000 | 0<q<6 | .0403 | 3/64 |

In each row the surplus exceeds 1/256. For the first two rows, q≥.24
follows from the finite capacity cascade in capacity-displacement-024.md:
1.29 bounds the normalized natural permanent, and scale floors .567, .984,
1.045 over q≤6, .81, .27 close successively down to .81, .27, .24.
The global rearrangement and the natural bound cover q≥6. In the last row
1.28 suffices for q≥6 since log(1.28)<6(11/256). The natural input uses the
positive semidefinite centered natural kernel. It may also be supplied by
the independent positive polynomial bound from the natural squared-trace
cap .36 (packet e6919c45f47b2e1bc52f66fe9d24eeb1209f65e1). The permuted
matrices in this entire proof use positive real minors and row sums.

## Signs, holes, and termination

Fix equally sized deleted row and column sets in S=diag(u) A(t) diag(u).
A normalized minor is its remaining permanent divided by the full permanent.
Fix r−1 deleted rows I and r deleted columns C. Compare deleting the
additional row a with deleting b. Let d_k=S_bk−S_ak, E=Cᶜ, and let M_k
be the common (r+1)-minor for the deletion I∪{a,b}, C∪{k}. The difference
of the r-minors equals Σ_E d_k M_k. The difference of the two incident sums
on the deleted columns equals Σ_E d_k because the entire rows sum to one.
Consequently the difference of the centered-by-incidence quantities is
Σ_E d_k(M_k−1). Subtracting Σ_{i∈I∪{a,b}} S_ik inside the child and adding
its contribution back gives one difference of row squares and r−1 ordinary
cross-row differences. Completing these to whole rows costs at most r²s²/n²
when max S≤s/n. For each of the r removed columns the difference of two
squares is ≤s²/n² in absolute value, and each of the other r−1 products
is ≤s²/n². These are bounds for absolute values of the signed differences.

For the first cofactor Q_ij, applying the column version gives the residual
Z_ij=Q_ij−1−S_ij+t_j−S_ij² with t_j=Σ_k S_kj². The recovered terms in
Q−1 are S+S²−t_j. In the band sum, the two nonsmooth corrections from S
and S² have signs t δ_d² and t δ_d²(2d+tδ_d), both nonnegative. Reindex
the remaining t_j band by j, so its neighbor difference only changes the
other scale plus a single endpoint. In the weighted outer spatial shift the
two total-array boundaries have exponents j+1 and n−1−j; as the left site
varies at fixed distance both lists have no repetitions. The interior hole
has exponents d,d+1. Since w_d=2P_d/L sums to one,
Σw_d|δ_{d+e}|≤sqrt(2 max P) for e=0,1, by Cauchy and Σδ²=L. The estimates
remain valid when a hole meets an endpoint by the triangle inequality.
The ordinary interior convolution uses at most two copies of each positive
distance, giving Σ|δ_{k−j}|≤sqrt(2nL). These observations give precisely
the two distinct endpoint budgets in the outer recurrence.

The positive cross-row bound follows by shifting the difference of Toeplitz
weights to u_k² A_ik. The product of displacement jumps is bounded by
Σ|δ_{|k−a|}| |δ_{|k+1−i|}−δ_{|k−i|}|≤4L. At the deepest expansion the
factor (τ/n)τ=L/n² is bounded by the governing upper q. At all earlier
steps τ/n≤sqrt(q_max/N). The centered child midpoint remains fixed within
one sum. It costs only against the deleted entries because complete rows
have equal mass. The third/fourth/fifth minor bounds all refer to the
original S and the same normalization.

For 3000–10000, deleting r entries costs at most
min(sr,v_max²[1.78r+2.56² sqrt(2rq_max)])/n. Here 1.78 bounds the
maximum natural entry multiplied by n, independently of the squared-row
bound used for collisions. For the last range one detail about the floor
in the truncation merits explicit checking. Put j=floor(sqrt(n)/4)≥162.
Then n<16(j+1)². Majorize n times the terminal contribution by
2(8/l²)²[16(j+1)²]³(.722)^(j−5), l=1.028. Its ratio on passing from j
to j+1 is at most .722(164/163)^6<1. Its initial value is less than one
by the included integer comparison. This establishes the unbounded tail
with the staircase jumps as well as throughout each interval between them.

The finite exact rational ledgers replayed here are be2a18b992fa5336fa639a7c9b3eb09a53bd6cc3,
b8594096bbf671e7ec31f5d28416990d72fb0877 and 576cddcec3280a61c179e64635842e0991035210.
The last is the rational replacement for the older floating ledger cited
by the first version of cutoff-425000.md. The independent integer replay
checks the cofactor identities at every admissible choice of omitted sets
and adjacent varied rows through deletion depth four on five symmetric
stochastic examples of orders four through eight, 23322 identities altogether.
These examples test implementation signs. The symbolic Laplace argument
proves them at all orders. Run `node cofactor-signs.cjs`.
