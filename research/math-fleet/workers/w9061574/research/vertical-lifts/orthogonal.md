# An arbitrary transverse line and an arbitrary adjacent pair

For **every** pair of nonnegative integers $K,L$, there are infinitely many $n$ coprime to 6 such that $1+n^7 2^k3^\ell$ is composite simultaneously on the following subsets:

- The entire transverse line $k=K$ and both entire layers $\ell=L,L+1$.
- All five diagonals $k-\ell=-2,-1,0,1,2$ and the strip $k-\ell\equiv3\bmod4$.
- The grid where 7 divides both $k$ and $\ell$.

The same witness protects the periodic enlargements $k\equiv K\bmod U$ and $\ell\equiv L,L+1\bmod V$ for fixed explicit $U,V$ independent of the chosen positions. Both periods are coprime to 7. The decimal periods are in **orthogonal-receipt.json**.

## One common phase

Start with the unconditional seventh-power adjacent certificate for the prescribed $L$ from **seventh-pair.mjs**. Write $y$ for the old compact seed and $t$ for its simultaneous translation; $7\mid t$. Modulo the original prime-to-6 core the root is $6^{t/7}y$. The supplied 131-class table at normalized first exponent 1 exhausts the 237,600 residues of the second exponent. The three carried classes have divisors $5,19,23$, and the other 128 use distinct blocks coprime to the full adjacent modulus.

For $x=K+t$, take the phase shift $B=-7(x-1)$. The exact identity
$$3^7-2=2185=5\cdot19\cdot23$$
gives $2^x3^B=2$ on every carried divisor, with negative exponents interpreted in the unit group. Thus each source class $(a,e)$ becomes the actual class $b=a+B-t\bmod e$. This shift is common to every class, so the classes still cover every $\ell$. On a fresh block $d$, the 3-period $e$ and an explicit 2-period $u$ are coprime to 7. With $v$ inverse to 7 modulo $\operatorname{lcm}(e,u)$, prescribe $n=-(2^K3^b)^{-v}\bmod d$. CRT combines these assignments with the complete adjacent root progression. All divisors are smaller than the final root, and every sufficiently large member of that CRT progression works. The seventh-grid assertion follows from odd-power factorization.

The program verifies each period and each representative divisibility, the original normalized phases at the three carried divisors, the complete finite union, and retention of the adjacent root modulo its full modulus. The least common multiple of the checked 2-periods on the 131 horizontal rows is $U$. The least common multiple of the compact 3-period and the checked 3-periods of the adjacent table is $V$. Both are computed as part of the receipt. No primality assumption on a CRT block enters these checks.

## Replay

```sh
node seventh-pair.mjs | diff -u seventh-pair-receipt.json -
node orthogonal.mjs | diff -u orthogonal-receipt.json -
node orthogonal.mjs 0 0
node orthogonal.mjs 100 938
```

The default example uses K=L=1. Its explicitly recorded root and modulus each have 8,175 digits. The period U has 2,005 digits, and V has 3,329 digits. The source of additional candidate factors was Samuel S. Wagstaff Jr.'s [Cunningham main tables, November 29, 2026](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt). All numerical conditions used in the proof are independently replayed from the archived decimal blocks.

The separate Lean theorem at `UniformSeventhPair.lean` handles the adjacent component. This file gives the numerical CRT certificate and mathematical proof of the added unrestricted transverse component. These families still leave other exponent points open.
