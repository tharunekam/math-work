# Gaussian divisor grids: complete cross-palette diagnostic

Status: exact finite computations, plus an elementary exact formula for the constant-norm subfamily. No Lean claim. This is a bounded negative result for specified candidates, not a proof that every Gaussian divisor construction fails and not a solution of Erdos661.

## 1. Candidate and exact search scope

Take Gaussian prime generators
\[
\pi_1=2+i,\quad \pi_2=3+2i,\quad \pi_3=4+i,\quad \pi_4=5+2i
\]
of distinct rational prime norms \(5,13,17,29\). For \(1\le r\le4\), form the \(4^r\)-point divisor grid
\[
S_r=\left\{\prod_{j=1}^r c_j:c_j\in\{1,\pi_j,\overline{\pi_j},p_j\}\right\}.
\]
Index each point by the \(2r\) bits specifying its exponents of \(\pi_j,\overline{\pi_j}\). Every balanced cross palette below contains **all** squared distances \(|a-b|^2\), \(a\in A,b\in B\). Squaring preserves the number of Euclidean distance values.

The diagnostic covers:

* Every nonzero binary linear cut of the standard grid, \(A=\{x:v\cdot x=0\}\), \(B=\{x:v\cdot x=1\}\).
* Every such cut for every generator-unit parameter choice \(\pi_j\mapsto i^{u_j}\pi_j\), \(u_j\in\{0,1,2,3\}\), with conjugate generator adjusted accordingly. These are parameter choices; geometric equivalences are not deduplicated.
* Every balanced 8/8 cut of every one of the 16 unit-parameter grids at \(r=2\), with complementary cuts identified.
* Every single balanced point exchange from each standard and unit-optimized winning linear cut at \(r=3,4\).
* The explicitly listed disjoint rotations, negative copies, multiplicative cosets, and geometric cuts.

The finite enumeration completes all these scopes. It does not exhaust all balanced cuts at \(r=3,4\), alternative prime tuples, arbitrary subsets, or \(r>4\).

## 2. Main result

| \(r\) | \(|S_r|\) | Each side \(n\) | Best standard linear cut \(k\) | Best unit-parameter linear cut \(k\) | Optimized \(k/n\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 4 | 2 | 2 | 2 | 1 |
| 2 | 16 | 8 | 22 | 17 | 2.125 |
| 3 | 64 | 32 | 273 | 218 | 6.8125 |
| 4 | 256 | 128 | 4217 | 3334 | 26.046875 |

The optimized parameter choices \(u=(u_1,\ldots,u_r)\) and nonzero binary cut masks are respectively
\[
(0),3;\qquad (1,0),15;\qquad (1,0,3),15;\qquad (1,0,3,2),207.
\]
The JSON records the exact coordinates, winning point-index sets, full winning palettes, and every linear-cut count.

There are 69,564 unit-parameter/linear-cut combinations in total, built from 8,486,808 unordered pair evaluations. At \(r=2\), all
\[
16\binom{15}{7}=102{,}960
\]
balanced cuts were enumerated; the global minimum over these unit-parameter grids is 17. For the standard generators alone, the minimum is 22.

At \(r=3\), all 1,024 exchanges were checked for each of the standard and optimized winners. At \(r=4\), all 16,384 exchanges were checked for each winner. No exchange decreases the palette count in any of these four cases. This certifies only the stated local condition, not global optimality.

No tested family approaches a sublinear complete palette. The growing ratios in this finite table are diagnostic evidence only, not an asymptotic assertion about arbitrary cuts.

## 3. Rotations, shells, and cosets

Write
\[
H_r=\{\prod_j c_j:c_j\in\{1,\pi_j\}\},\qquad
T_r=\{\prod_j c_j:c_j\in\{\pi_j,\bar\pi_j\}\},\qquad
R_r=\{\prod_j c_j:c_j\in\{1,p_j\}\}.
\]
All rows use standard generators. The code checks equal cardinality and disjointness exactly before counting the full cross palette.

| \(A,B\) | Size of each side | \(k\), \(r=1\) | \(k\), \(r=2\) | \(k\), \(r=3\) | \(k\), \(r=4\) |
|---|---:|---:|---:|---:|---:|
| \(S_r,iS_r\) | \(4^r\) | 9 | 88 | 1066 | 15802 |
| \(S_r,-S_r\) | \(4^r\) | 7 | 62 | 738 | 10077 |
| \(H_r,iH_r\) | \(2^r\) | 4 | 14 | 49 | 192 |
| \(H_r,-H_r\) | \(2^r\) | 3 | 9 | 32 | 116 |
| \(H_r\setminus\bar H_r,\bar H_r\setminus H_r\) | \(2^r-1\) | 1 | 6 | 26 | 113 |
| \(T_r,iT_r\) | \(2^r\) | 3 | 9 | 27 | 81 |
| \(T_r,-T_r\) | \(2^r\) | 2 | 5 | 14 | 41 |
| \(T_r,R_r\) | \(2^r\) | 2 | 7 | 28 | 122 |

The best pair of distinct fixed-digit valuation cosets, over every prime position and every pair of its four digits, has
\[
(n,k)=(1,1),(4,9),(16,110),(64,1567).
\]

For the geometric conjugate cut \(A=\{\Im z>0\}\), \(B=\{\Im z<0\}\) in \(S_r\), the results are
\[
(n,k)=(1,1),(6,20),(28,322),(120,5334).
\]
For the inner/outer cut around norm \(P=\prod p_j\), omitting its equality shell, they are
\[
(n,k)=(1,1),(6,20),(28,333),(120,5264).
\]

## 4. An exact formula explaining the constant-norm shell

For any number \(r\) of distinct split rational primes and chosen conjugate Gaussian prime factors, let \(P=\prod p_j\) and \(T_r\) be as above. Unique factorization gives \(|T_r|=2^r\) and \(T_r\cap(-T_r)=\varnothing\): equality up to the unit \(-1\) would force the same prime-factor choices and hence the same nonzero point.

For \(z,w\in T_r\),
\[
|z-(-w)|^2=2P+2\Re(z\bar w).
\]
As \(z,w\) vary independently, the product \(z\bar w\) ranges over exactly the \(3^r\) Gaussian integers
\[
\prod_{j=1}^r e_j,\qquad e_j\in\{\pi_j^2,p_j,\bar\pi_j^2\}.
\]
Every listed product is attained. Distinct choice vectors give distinct Gaussian prime valuations, so these products are distinct. All have complex modulus \(P\). Two points on this circle have equal real part exactly when they coincide or are conjugate.

The only product fixed by conjugation has every choice \(e_j=p_j\), because a real Gaussian integer has equal valuations at each conjugate prime. That product is the positive integer \(P\); a negative real exception is impossible with these factor choices. Thus there is one singleton conjugation orbit and \((3^r-1)/2\) two-element orbits, proving
\[
\boxed{|D(T_r,-T_r)|=(3^r+1)/2,\qquad |T_r|=2^r.}
\]
The ratio is \(\tfrac12(3/2)^r+2^{-r-1}\), which grows. This subfamily has many repetitions compared with \(n^2\) pairs, but it cannot supply the requested \(o(n/\sqrt{\log n})\) upper bound.

The formula and its associate/negative-real edge cases were independently checked by agent pr_audit. It is an ordinary proof, not part of the Lean-verified palette theorem.

## 5. Exactness and reproducibility

Run
\[
\texttt{node check\_gaussian\_divisor\_grids.js > gaussian-divisor-grids.json}.
\]
No packages are needed. Coordinates, squared distances, binary spans, transforms, multiplicities, and counts use exact integers within the JavaScript safe range; the code asserts that every squared distance is a positive safe integer. Decimal ratios are display only.

For efficient linear-cut scoring, for each squared-distance color \(d\), let \(L_d\) be the binary span of all index XORs \(i\oplus j\) realizing \(d\). A cut \(v\) misses that color exactly when \(v\in L_d^\perp\). Hence
\[
\mathbf1_{v\in L_d^\perp}
=\frac1{|L_d|}\sum_{h\in L_d}(-1)^{v\cdot h}.
\]
The script accumulates integer weights \(N/|L_d|\) and performs a Walsh transform of length \(N=4^r\). Dividing by \(N\) yields the number of missing colors exactly. For this bounded search, every intermediate transform value fits signed 32-bit arithmetic. The code checks divisibility, legal count ranges, and direct full-cross enumeration for the winning cut of every unit variant. It also compares every standard-generator linear-cut score with independent direct enumeration.

The consolidated script was rerun after assembly and exactly reproduced all previously computed baseline, coset, unit-cut, balanced-exhaustion, and swap results. No unfinished palette or silently truncated search is reported as complete.

## 6. Consequence for the active problem

This candidate search produced no upper bound useful for the exact planar little-o target. It rules out neither other prime selections nor nonlinear larger-grid partitions. The durable result is a complete, reproducible finite diagnostic and an exact all-\(r\) count for the negative-shell pair. Further actual-construction work should use a different mechanism rather than treating common factors or repeated pinned distances as evidence for a small complete cross palette.
