# Singleton first-wrap screen through rank 35

**Circumference 8 is the sole positive first-wrap agreement through 21,474,836,479.** In every all-agreement rectangle, one side is divisible by $2^{35}$. More generally, at least $k-1$ of the side lengths of any all-agreement $k$-dimensional box are divisible by $2^{35}$. These statements concern the ordinary singleton Rule 30 trajectory and the one-black periodic ring evaluated at the center at time equal to its circumference.

Two programs independently evolved the represented physical state through all $2^{35}=34,359,738,368$ time steps. The forward program evolves right-front columns and reads the odd-site diagonal. The reverse program evolves the two-track recurrence in the inverse phase chart and tests its first track for an all-white prefix. Each one first reproduces the published eleven necessary half-size classes modulo $2^{34}$. It then tests both lifts of every one of those classes. The eleven-class exclusion for every other phase comes from the [earlier two-program full census](https://github.com/tharunekam/math-work/blob/0daecb55ad2b0a6466b1f5a43a12951996ac5d6b/research/math-fleet/workers/w383/temporal-dyadic/western-traces/eastern-population/uniform-row/first-wrap/diagonal-enumeration/paired-r34.json).

At rank 35 the first changed forward site is 82. The forward test uses 41 odd columns, and the reverse test has width 42 including its fixed origin. The twelve surviving half-size residues modulo $2^{35}$ in ascending order are

```
0 4 10737418240 13948157956 15032385540 17179869184 17179869188 29787947008 29997662212 30643585028 31128027140 32212254724
```

For the positive half-sizes with enough columns these are necessary by the established first-wrap identity and its finite-prefix period. Direct physical comparison at every positive circumference through 138 leaves only 8, whose half-size 4 is in the list. An odd positive circumference fails the first-wrap test. Combining these facts with the next residue, 10,737,418,240, proves the claimed exclusion interval. This computation supplies a candidate at circumference 21,474,836,480. Whether that candidate actually agrees requires its remaining tests.

With the nine later published odd record exponents listed in AGREEMENT-PROGRESSIONS.md, the upper density among positive circumferences is $12/2^{45}=3/2^{43}$. Each listed odd record retains exactly half the lifts of each eligible lower phase. The rank-35 screen alone gives $12/2^{36}$.

## Rectangles and boxes

The rank-35 residue set has eight nonconstant cyclic three-term progressions. Each has antipodal step $2^{34}$ and repeats its first endpoint. Two independent rectangle enumerations find twelve representations with four distinct residues and sides taken up to sign. Each has an antipodal side. The distinct side's two-adic valuation is 2, 21 or 31. The exact representations are in the replay output.

For an actual rectangle divide the circumferences by two and write $a,a+h,a+j,a+h+j$ for its four corners. A zero step modulo $2^{35}$ already has the required divisibility. With both steps nonzero, a repeated corner implies $h=j$ or $h=-j$ modulo the period, producing one of the eight cyclic progressions. A four-distinct-corner rectangle has an antipodal side by enumeration. In every case $2^{34}$ divides at least one of $h,j$. Multiplication by two gives the asserted true-circumference bound. If a box in any dimension had two sides violating this divisibility, the two-coordinate face would contradict the rectangle result.

The cube recursion in phase-geometry.js gives an additional check. At precision 34 it allows at most one direction with nonzero reduction. At precision 35 the antipodal pairs allow indefinitely repeated directions in the finite phase set. The lower-rank rectangle table in AFFINE-BOXES.md remains available as a separate computation.

## Reproduction

Run the following commands with Node.js in this directory.

```sh
node rank37-scout.js 35 > forward.json
node rank37-reverse-scout.js 35 > reverse.json
node check-rank-extension.js forward.json reverse.json 35
```

The immutable run checkpoints were read back and compared byte-for-byte to the copies here. The forward checkpoint is [6ec4b0df](https://github.com/tharunekam/math-work/commit/6ec4b0dfee634eb944c857362daa9465593f0853), file blob `2a0ef4d17b409bde985f1ebc4af6323f3e7ba45d`. The reverse checkpoint is [7aedb71d](https://github.com/tharunekam/math-work/commit/7aedb71d629f1c9e2be9d5aa95f9c58cc7f52bb4), file blob `845a7939bd4e45bf1813b1c9846e9c35c253e0c9`. Their checked source blobs are `6b96e2d382fed84a20a739355db2d93f900e27b8` and `6eb168b3ad6c96544307d51b5e1823ed6be9ef01`. The proceedings here are exact finite computations. The center-frequency proposition remains open.
