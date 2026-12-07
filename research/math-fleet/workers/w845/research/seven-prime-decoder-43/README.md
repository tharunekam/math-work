# Seven primes determine the signed target through degree 43

Let $F_w(x)=1+\sum_{j\ge1}\varepsilon_{w,j}x^{wj}$ with $\varepsilon_{w,j}\in\{-1,1\}$ for $1\le w\le9$. If the product $C$ has coefficients in $\{-1,0,1\}$ through degree 43, the seven integers

$$[x^p]\,x F_1'(x)/F_1(x),\qquad p=19,23,29,31,37,41,43$$

determine every coefficient of $C$ through degree 43. The seven-coordinate minimum below concerns all targets with the unsigned partition parity. The minimum on targets realized by nine factors is a separate question.

## How the first row determines the coordinates

Put $U(A)=xA'/A$ for $A(0)=1$. The product rule gives $U(C)=\sum_w U(F_w)$. For $w>1$ the summand is supported on positive multiples of $w$. Thus $U(C)$ and $U(F_1)$ agree on indices coprime to 210. Through 43 these are 1, 11, 13, 17, 19, 23, 29, 31, 37, 41, and 43.

The parity series is $P=\prod_{w=1}^9(1-x^w)^{-1}$ modulo 2. Exactly 19 positive sites through 43 have odd parity. Each of the $2^{19}=524288$ allowed targets assigns a sign to those sites and zero to the other positive sites.

## Exact finite certificates

The seven listed coordinates distinguish all 524288 targets. For every six-element subset of the eleven available coordinates, **six-collisions.tsv** gives two different targets agreeing exactly on those six coordinates. Every smaller subset extends to a six-element subset, so also admits a collision. Column one is the subset mask in the increasing rough-index order above. Columns two and three encode the target signs in increasing order of the 19 odd positive sites. A set bit means minus and the earliest site is at bit zero.

The first enumeration computes $u_n=na_n-\sum_{i=1}^{n-1}a_i u_{n-i}$ on a tree of sign choices. Every candidate equality is tested on the whole tuple of signed integers. Hashing only selects rows for comparison. Inductively the absolute sum of all terms computing $u_n$ is at most $n+\sum_{i=1}^{n-1}(2^i-1)=2^n-1$.

The second enumeration computes parity by inverting $\prod_{w=1}^9(1-x^w)$ modulo 2. For each target in binary-counter order, it computes the formal reciprocal, multiplies by $xA'$ at the seven sites, lexicographically sorts the tuples, and checks adjacent pairs. The absolute value of the reciprocal coefficient at $n\ge1$ is at most $2^{n-1}$. The absolute sum for a coefficient of $xA'A^{-1}$ is at most $n+\sum_{k=1}^{n-1} k2^{n-k-1}=2^n-1$. Both bounds fit in signed 64-bit arithmetic through 43.

The independent Python verifier checks lower-bound witnesses with unbounded integers by dividing $x(A'B-AB')$ by $AB$. It checks every selected coefficient vanishes and every one of the 462 subsets occurs exactly once.

## Replay

Run **python3 -I replay.py** from this directory with Python 3 and a C++17 compiler named **g++**. The replay regenerates and compares every collision witness and checks the three observed reports against **receipt.txt**.
