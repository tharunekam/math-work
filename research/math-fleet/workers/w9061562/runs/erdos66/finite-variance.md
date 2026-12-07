# An unavoidable square-root error in finite cyclic models

Let A lie in a finite abelian group of order m≥2, put k=|A| and μ=k²/m, and let r(t) count ordered pairs with sum t. Then

    (1/m) Σ_t (r(t)−μ)² ≥ (k−μ)²/(m−1).

Equality holds precisely when all nonzero differences have the same number of ordered representations. The statement applies to every finite group in the cyclic construction, regardless of primality or factorization.

Let s(d) count ordered pairs in A² with difference d. Count quadruples a+b=c+d either by their common sum or by the equality a−c=d−b. This gives Σ_t r(t)²=Σ_d s(d)². Also s(0)=k and Σ_{d≠0}s(d)=k(k−1). With an arbitrary ordering on the nonzero group elements, expansion gives the exact integer identity

    m(m−1) Σ_t r(t)² − (m−1)k⁴ − k²(m−k)²
       = m Σ_{d<e, d,e≠0} (s(d)−s(e))².

Indeed the sum of squared differences on the right, divided by its factor m, equals (m−1)Σ_{d≠0}s(d)²−k²(k−1)². Nonnegativity proves the variance bound and identifies equality. This is the standard additive-energy and difference-set calculation; no priority claim is made.

For a sequence of cyclic groups of orders m→∞ suppose μ→∞, μ=o(m), and max_t|r(t)−μ|=o(μ). For every fixed 0≤κ<1 one then has

    (μ/m) · #{t : |r(t)−μ|>κ sqrt(μ)} → ∞.

To see this, the variance lower bound divided by μ tends to 1, because k/m→0. If the displayed exceptional count is D and the maximum error is ε_m μ, the variance is at most κ²μ+(D/m)ε_m²μ². Since ε_m→0, rearrangement proves the claim. In particular achieving a vanishing *relative* error at logarithmic mean still requires departures of square-root size on more than O(m/log m) residues. Centering here is at the actual mean k²/m.

The exact integer identity was independently evaluated over all 16,380 subsets of Z/mZ, 2≤m≤13; 378 attained equality. To reproduce that finite test in Node:

```javascript
"use strict";

// Check the integer variance identity for all subsets of these cyclic groups.
let sets = 0;
let equalityCases = 0;
for (let m = 2; m <= 13; m++) {
  for (let mask = 0; mask < 2 ** m; mask++) {
    const A = Array.from({length: m}, (_, i) => i).filter(i => (mask >>> i) & 1);
    const r = Array(m).fill(0);
    const s = Array(m).fill(0);
    for (const a of A) for (const b of A) {
      r[(a+b) % m]++;
      s[(a-b+m) % m]++;
    }
    const k = A.length;
    const energy = r.reduce((total, count) => total + count * count, 0);
    let residual = 0;
    for (let i = 1; i < m; i++) {
      for (let j = i+1; j < m; j++) residual += (s[i]-s[j]) ** 2;
    }
    const left = m*(m-1)*energy - (m-1)*k**4 - k**2*(m-k)**2;
    if (left !== m*residual) throw Error(`Identity failed at modulus ${m}, subset ${mask}`);
    sets++;
    if (residual === 0) equalityCases++;
  }
}
console.log(JSON.stringify({smallestOrder: 2, largestOrder: 13, subsets: sets, equalityCases}, null, 2));
```
