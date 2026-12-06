# Uniform dimension factors in the paired permanent lower bounds

For an order n path, let D(i,j)=|i-j|, A(i,j)=f(|i-j|) for a permutation f of 1,…,n−1 with f(0)=0, and q=Σ_d(f(d)−d)²/n². The signed coefficient argument retains the nonnegative paired term d_j in degree 2j, with multiplier
\[
 F_{2j}(n)=\prod_{i=0}^{2j-1}\frac{n}{n-i}.
\]
For n>2j−1, each factor is nonincreasing as n increases and at least 1. Thus on N≤n≤U the common lower multiplier is F_{2j}(U). Without a finite upper order, 1 is a lower multiplier for every n. The same multiplier on an adverse term or on the **upper** bound for the natural permanent is bounded above by F_{2j}(N). The old medium scripts used F_{2j}(N) for both signs. Their published numeric lower values are withdrawn.

The replacement code uses a second running product for the positive pairs in the finite windows. In the infinite windows it omits this product. All negative error multipliers and natural upper multipliers retain the minimum order N. All lower d_j are nonnegative, as their recursion starts at d_0=1 and uses even trace lower bounds which are maximized with an even power of a nonnegative odd-space spectral witness. These facts establish the orientations independently of numerical size. The original source and replacement Git object IDs and complete stdout are in the accompanying manifest and receipt.

The two order-1000 lower comparisons `natural-profile/perturbed-cycle-comparison.js` and `perturbed-fourier-chains.js` use 1 + T/2 + T²/8 with no finite multiplier. The finite rising-inverse factor in `natural-profile/natural-paired-newton.js` is on a natural **upper** bound. Auditing the remaining scripts in both directories found no other instance of a dimension-dependent multiplier on the positive lower terms. The small-displacement Cauchy estimates use their evaluated adverse factors as upper bounds. Neither the endpoint capacity inequality nor its mixed geometric estimate uses these multipliers.
