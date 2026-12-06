# Four more complete rank-two classes selected by compatible point pools

The all-isogeny census had six split curves on which its necessary common-origin test admitted a four-element subset. The separate proofs already cover 21840f2 and 174915e2. The remaining four rank-two classes now have a complete positive-input chart determination. All nine primitive triples with any positive input are recorded in the machine-readable receipt.

| Split curve | Number of primitive triples | Highest multiplicity | Inputs on a four-input curve |
|---|---:|---:|---|
| 27720bk2 | 3 | 4 on \((1,7,22)\) | \(2,17,23,24\) |
| 73920fv2 | 3 | 1 | |
| 82110bh2 | 2 | 4 on \((1,8,161)\) | \(1,3,19,120\) |
| 367710bh2 | 1 | 4 on \((1,17,120)\) | \(1,6,161,1680\) |

Use the same canonical-height, elliptic-logarithm and divisor arguments as in [the rank-three proof](AllOriginsRankThree.md), with the two published free generators and all four torsion cosets. The certified lower eigenvalues are \(0.218,0.233,0.246,0.321\) in the order shown. For rank two it suffices to check the endpoint vertices of the three-entry symmetric interval Gram matrix. The complete catalog rows in the receipt give minimal models, generators and torsion. [Cremona generator data](https://github.com/JohnCremona/ecdata/tree/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/allgens)

The uniform analytical constants of the companion proof apply with the smaller rank. For each model the starting bound \(M<10^{180}\) reduces with \((\log_{10}C,\log_{10}H)=(550,180),(13,2)\). The corresponding bound \(Z<q+40000(C/H)^2\) gives \(M<100\) and then \(M<28\). Every word in the complete resulting box is either excluded by the certified signed-log and height inequality or evaluated with all torsion cosets. The four per-curve numbers of individually eligible coordinates are 10, 10, 12 and 9. The exact divisors of \(N(N-pD)\) then exhaust every possible normalization and produce the nine triples. Nonprimitive multiples follow by transferring a common divisor of the positive input to the coefficients.

The shared verifier functions were rerun on these four and the previous twenty rank-three cases. Every earlier rank-three receipt, including all matrix entries and group word counts, was reproduced unchanged.

~~~sh
node verify-all-origins-four-rank-two.mjs
~~~
