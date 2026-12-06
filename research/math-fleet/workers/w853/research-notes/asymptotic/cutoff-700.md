# The distance matrix strictly minimizes the permanent from order 700

For every integer n ≥ 700, let A have entries f(|i−j|), with f any permutation of the positive distances 1 through n−1 and f(0)=0. Let D have entries |i−j|. Write L = Σ_d (f(d)−d)² and q = L/n². Then

    log(per(A)/per(D)) ≥ q/256.

The identity is the unique minimizing band permutation at each such order. The result applies uniformly in n and in all (n−1)! choices of f.

* For 0 ≤ q ≤ .020 use the moving-cofactor comparison and the one-sided autocorrelation estimate in one-sided-band-autocorrelation.md. Its eight interval bounds give a normalized error at most 1.1071559 and an endpoint contribution at least 1.1388772.
* For .020 ≤ q ≤ .171 use signed-core-medium.md. Compress chains before taking absolute values, and retain an interior vertex of every returning chain so each retained cycle has at least two edges. The rational ledger verifies all 151 displacement cells. Its smallest adjusted lower is 1.1960647, above the natural upper 1.195157. The raw overlap bound .3227 follows from interpolation-shape.js, evaluated at (700,171), with the exact fixed-point result in natural-profile/midpoint-geometry-700-0171.json.
* For q ≥ .171 use capacity-displacement-0171.js and its exact ledger, combined with the universal finite scales in natural-profile/natural-finite-scales.md. The capacity estimate reserves the same q/256 log gap.

The previously established order-1000 proof remains available in cutoff-1000.md. The finite initial cases cover n ≤ 20. At this checkpoint the unrestricted interval 21 through 699 and a Lean proof of the complete original remain open.

Reproduce the middle ledger with `node signed-core-medium.js natural-profile/profile.json`. The raw shape values use `node -e "const p=require('./natural-profile/profile.json'); console.log(require('./interpolation-shape').verify(p,700,171))"` from this directory.
