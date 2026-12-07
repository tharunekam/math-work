# Unconditional descent on a terminal interval of distance bands

Let F have order n, zero diagonal, and entry f(|i−j|) off the diagonal, with f a permutation of 1,…,n−1. For n≥2^100 the following hold.

* Sorting any inverted pair d<e with n−d≤2^(−65)n strictly decreases the permanent.
* Sorting any inverted pair d<r with n−r≤2^(−88)n strictly decreases the permanent, with no restriction on d. In particular the largest misplaced rank can be placed directly while r is in this terminal interval. A minimum-permanent permutation fixes every rank in the interval.

All assertions allow arbitrary row sums. The constants are conservative. The first result includes the outer part of the registered H2 adjacent exchange. The second can be iterated without controlling intermediate profiles.

## Uniform scales and minors along any two-band swap

Interpolate two band values linearly during a swap. The resulting matrix agrees with an admissible permutation except at at most two distances. Write X=F/n² and let S=diag(v) X diag(v) be its symmetric doubly stochastic scaling. The scale exists and is unique since the support contains precisely the off-diagonal positions and n≥3. For a direct proof, minimize the strictly convex function (1/2)Σ X_ij exp(z_i+z_j)−Σ z_i. Writing its linear part as −(1/(n−1))Σ_(i<j)(z_i+z_j) expresses it as a sum of coercive functions of each pair sum; those pair sums jointly determine z. The critical equation gives v=exp(z), and uniqueness gives reversal symmetry v_i=v_(n+1−i).

Put U=(Σ v_i)/n. Since X_ij≤1/n, v_i≥1/U. In each row, at most n/4+5 entries have F_ij<n/8: each distance occurs at most twice, the two modified distances cost at most four, and one diagonal may occur. Hence Σ_j X_ij≥1/16 and v_i≤16U. Likewise at most n/64+5≤n/32 entries have F_ij<n/128; those columns carry at most (n/32)(16U)/n=U/2 of the row-independent mass (Σ v_j)/n. Therefore 1/v_i≥U/256, which gives U≤16. Taking the better of 16U and 256/U gives the uniform bounds

    a=2^(−4) ≤ v_i ≤ b=2^6.

Thus S_ij≤C/n, C=2^12, and every off-diagonal S_ij≥c/n², c=2^(−8). Every two rows share at least n/3 columns where both F entries are ≥n/8. The common row mass of S is therefore ≥ε=2^(−13).

Let Q_ij=per(S with row i and column j deleted)/per S. Then, for n≥2^100,

    max_ij |Q_ij−1| ≤ K/n,      K=2^42.

For detail let Γ_h be the maximum ratio, in either direction, of h-deletion minors differing by one row or one column. As in the first-order cofactor lemma in parity-ramp-counterexample.md, expansion along the two distinct columns gives

    Γ_h−1 ≤ (Ch/n)/(1−Ch/n) + [(1−ε+Ch/n)/(1−Ch/n)](Γ_(h+1)−1).

Indeed the two column weight vectors restricted to surviving rows lose at most Ch/n of their original masses; their normalized common mass is at least ε−Ch/n. The compared expectations use the same next-order minors whose maximum/minimum ratio is at most Γ_(h+1). A direct matching redirection to the new column, with a single transposition with a fixed other row if it hits a forbidden diagonal, gives Γ_H≤2(Cn/c)² for H=floor(√n). Each of the two operations is injective on its own case. Iterating to H, the multiplier is ≤1−ε/2 because Ch/n≤ε/4, and the additive source is ≤2Ch/n. Thus Γ_1−1≤8C/(nε²)+2(Cn/c)² exp(−√n/2^15)≤K/n. For x=√n/2^15 use exp(−x)≤16!/x^16. The terminal term is at most 2(C/c)²·16!·2^240/n^6≤1/n because its numerator is ≤(2^100)^5. Finally Σ_j S_ij Q_ij=1, which transfers the ratio bound to the claimed absolute one.

## Translation controls the variation of the scales

On sites 1,…,n−1 write w_i=log(v_(i+1)/v_i). Set P_ik=X_ik v_k/(Σ_(j<n) X_ij v_j) for k<n. The scaling equations in consecutive rows and X_(i+1,k+1)=X_ik give

    w_i = −log Σ_(k<n) P_ik exp(w_k) + E_i,     |E_i|≤ 4b²/n.

In each of the two complete sums before division one endpoint has been dropped. Its contribution is ≤b/n and the full sum is ≥1/b, giving the displayed log estimate. On the segment tw, 0≤t≤1, the log-sum derivative is a stochastic kernel whose kth weight is proportional to X_ik v_k^(1−t) v_(k+1)^t. The geometric factors lie in [a,b], so each of two rows assigns weight ≥a/(8bn) to at least n/4 common columns, as above. Its common mass is ≥2^(−15). The mean-value integral from 0 to w contracts oscillation by 1−2^(−15). It follows that osc(w)≤2^30/n. Reversal symmetry gives w_i=−w_(n−i), hence

    |v_(i+1)−v_i| ≤ b·2^29/n ≤ L/n,     L=2^36.

## Comparing bands and performing the placements

The derivative of log per F with respect to its dth band value is 2V_d/n², where

    V_d=Σ_(i=1)^(n−d) v_i v_(i+d) Q_(i,i+d).

This identity treats the v as fixed for the entry derivative at the specified matrix; it follows directly by differentiating the original permanent and rescaling its minors. Write l=n−d. First drop the Q factors in the difference V_d−V_(d+1); the absolute error is at most 2b²Kl/n. The remaining difference is

    v_l v_n + Σ_(i=1)^(l−1) v_i [v_(i+d)−v_(i+d+1)] ≥ a²−bLl/n.

Consequently V_d−V_(d+1)≥a²−(bL+2b²K)l/n≥2^(−9) whenever l≤2^(−65)n. All these inequalities hold on every permitted interpolation, even when the two swapping bands are far apart. Telescoping gives V_d>V_e in that terminal interval. Integrating on the linear path from the sorted to the inverted endpoints proves the first assertion.

For a general d<r with n−r≤2^(−88)n, the first case handles n−d≤2^(−65)n. Otherwise Q lies between 1/2 and 2, so V_d≥(a²/2)(n−d)>2^(−74)n and V_r≤2b²(n−r)≤2^(−75)n. Integration again gives strict descent. If a permutation minimizing the permanent has a misplaced largest rank r in that terminal interval, all ranks above it are fixed, the value r is at some d<r, and f(r)<r. The strict decrease contradicts minimality.
