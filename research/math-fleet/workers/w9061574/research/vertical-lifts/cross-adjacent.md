# A transverse line and two arbitrary adjacent layers

For $K,L\ge0$ with $K-L\equiv3$ or $7\bmod12$, there are infinitely many $n$ coprime to 6 for which $1+n^7 2^k3^\ell$ is composite on each of the two entire layers $\ell=L,L+1$ and the entire transverse line $k=K$. The same $n$ retains the five differences $-2,-1,0,1,2$, the strip $k-\ell\equiv3\bmod4$ and the seventh-power grid. All roots in the displayed CRT progression above the used divisors work.

The previous adjacent and transverse constructions agree modulo the compact root progression. Two additional divisors, 811 and 3889, occur in both constructions. Remove their adjacent classes and keep their transverse prescriptions. The eight replacements in **cross-adjacent-delta.json** restore the full second-layer cover. The new 183 classes exhaust all 716,040 residues. Each replacement has directly verified 2- and 3-periods coprime to 7, so the local seventh root exists for every allowed $K,L$. At each block the verifier checks the required divisibility, the full resulting progression modulo the transverse certificate, and the retained adjacent congruence after removing 811 and 3889.

```sh
node cross-adjacent.mjs | diff -u cross-adjacent-receipt.json -
node cross-adjacent.mjs 8 1
node cross-adjacent.mjs 463 456
```

The default example covers the entire lines at k=4 and l=1,2. Its root has 6,041 digits and its modulus 6,042. The program executes the two named source verifiers before checking the combined root.
