# A uniform subfield obstruction for cyclic binary runs, including odd subfield degrees

Let s≥6 divide an ambient degree n. If a power on GF(2^n) is a four-uniform permutation, its restriction to GF(2^s) is a permutation with differential uniformity at most four. Suppose the restricted exponent, up to binary Frobenius rotation, is a single nonempty proper cyclic run of t ones, 1≤t<s. Then the following list is a necessary condition.

| Subfield degree s | Permitted run lengths on that subfield |
|---|---|
| even | s−1 |
| odd | 2, (s+1)/2, s−1 |

A run of length one is a Frobenius permutation, with a constant derivative on all 2^s inputs, so it is excluded as well. The same test applies if the inverse restricted permutation exponent has such a run. This statement covers arbitrary dependence of t on s or n, every torus projection in a quadratic lift, and more general ambient extensions. It is a necessary test; it does not assert that an arbitrary lift of an entry in the table is four-uniform.

In even subfield degree the complete W104 single-run classification, with its published predecessors credited, already excludes each eligible permutation run other than the inverse rotation. The cubic t=2 fails to permute an even-degree binary field. See [ALL-CYCLIC-RUNS.md](ALL-CYCLIC-RUNS.md).

In odd subfield degree, the Blondeau–Canteaut–Charpin linearized fibre formula for the Mersenne power gives numbers 2^e−2 off the exceptional output one. At one the number is 2^gcd(s,t−1). Its exponent gcd(s,t−1) is odd, so this number is two or at least eight. Hence any Mersenne power in odd degree with differential uniformity at most four is APN. The December 2026 preprint of Cheng and Hu, Theorem 1.1, proves that the only APN run lengths in 2≤t<s for odd s are 2,(s+1)/2,s−1. This is their theorem, used here as an ordinary-paper input. All three permute the odd-degree field: their respective length gcds with s are 1,1,1. The middle power is the inverse of the Gold power 2^((s+1)/2)+1 modulo 2^s−1. The final power is a Frobenius rotation of inversion.

Finally, any ground-field fibre persists under extension. Binary Frobenius rotations have identical differential uniformity. For permutations the inverse interchanges input and output differences, so the same exclusion holds after inversion. This proves the test.

### A linear cutoff for negative Mersenne ground restrictions

Fix r≥2, and consider x↦x^(1−2^r) on GF(2^s) with s≥2r+3. It is Frobenius-equivalent to the run t=s−r. If s is odd, none of the three APN exceptions occurs. The preceding argument supplies an actual fibre of at least six. If s is even and r is even, then the endpoint fibre has size 2^gcd(s,r+1) with odd gcd, and all other fibre sizes have the form 2^e−2. The earlier theorem of Göloğlu gives non-APN for t≠2, hence a six-input fibre. If s is even and r is odd, a common divisor gcd(s,r)>1 already gives at least six inputs at output zero, since that divisor is odd and at least three. With gcd(s,r)=1 the power is a permutation; its run t is not s−1 and the even-degree single-run classification again supplies six.

Thus EVERY s≥2r+3 gives a six-input fibre for x^(1−2^r). For uq−v with negative ground exponent u−v having odd part in absolute value 2^r−1, the ambient derivative inherits the same six-input lower bound for every half-degree m≥2r+3. No gcd condition on u and v is needed. The independent splitting-curve theorem in the negative-power directory gives much larger exact fibre sizes once its higher threshold is reached.

### Sources

* K. Cheng and J. Hu, [On the APN property of Mersenne powers over binary fields](https://arxiv.org/abs/2612.01066), December 2026 preprint, Theorem 1.1.
* C. Blondeau, A. Canteaut and P. Charpin, [Differential properties of x ↦ x^(2^t−1)](https://arxiv.org/abs/1108.4753), IEEE Transactions on Information Theory 57 (2011), 8127–8137.
* F. Göloğlu, A note on Differential properties of x ↦ x^(2^t−1), IEEE Transactions on Information Theory 58 (2012), 6986–6988.
