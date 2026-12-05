# Equal-squareclass inputs for the fixed coefficient pair (1,8)

Write A(x)=(x+1)(8x+1), F(x)=xA(x), and sf for the positive squarefree part. We checked two overlapping regions for positive integers x<y with sf(F(x))=sf(F(y)).

| Region | Equal-squareclass pairs found |
|---|---|
| Every x<y≤10,000,000 | (17,136), (114,664), (4607,36856) |
| Every x≤1000, x<y≤10^80 | (17,136), (114,664) |

In both regions the only pair with y≠8x is (114,664), of squareclass 11969430. **No integer third coefficient c can give two squares at that pair.** Indeed 23 divides each A(114)=104995 and A(664)=3533145 exactly once. If both A(x)(1+cx) and A(y)(1+cy) are squares, reducing the remaining factors modulo 23 forces c=1 and c=8 modulo 23, respectively. This treats every coefficient simultaneously. The other two pairs belong to the separate y=8x investigation.

## How the finite searches are certified

In the square box the first C++ sieve removes p² once for each divisible power p^(2j) from each integer through 8·10^7+1. The factors x and either x+1 or 8x+1 are coprime; the latter pair can share only 7. The resulting squareclasses are sorted without truncation in a split 128-bit representation. A separately coded smallest-prime-factor recurrence and two explicit gcd cancellations yield the identical ordered collision file. There are no random tests, row skips, or truncated prime factorizations.

For the long rectangle fix d=sf(F(x)). Since gcd(y,y+1)=gcd(y,8y+1)=1 and gcd(y+1,8y+1) divides 7, any match has y=hA², y+1=kB² for coprime squarefree h|d and k|rad(7d/h). This gives kB²−hA²=1. The case h=k forces consecutive positive squares. For k<h, the reduced rational kB/A satisfies
`|kB/A−√(hk)| = k/[A²(kB/A+√(hk))] < 1/(2A²)`.
For h<k use hA/B instead, with absolute error h/[B²(hA/B+√(hk))]. Here A≥B follows from kB²−1≥hB². Both ratios are reduced because y and y+1 are coprime. Legendre's criterion puts the required fraction among the regular convergents of √(hk). The code exhausts these up to denominator floor(√(10^80+1)), then checks dF(y) by integer square root. The run examined 1,254,077 distributions, 4,123,035 convergents and 816,600 deduplicated candidate inputs for their respective x. The receipt counts streams actually computed, including any cache evictions. Three small boxes were checked independently by direct multiplication and square root.

For each surviving off-ratio pair the coefficient stage also gives an independent all-height test. Write sf(F(x))=sf(F(y))=d and let p/q=√(F(y)/F(x)) in lowest terms. If the original ordinates are a,b>0 then
`(pa−qb)(pa+qb)=D=q² A(y)(y−x)/x>0`.
All positive divisor pairs U<V of D determine candidate ordinates a=(U+V)/(2p), b=(V−U)/(2q). Reconstruct c=(a²−A(x))/(xA(x)) and test both equations exactly. The code factors D from factorizations of x, y+1, 8y+1, y−x and the known prime support of q. All prime factors are certified by trial division. For (114,664), p/q=14, D=17045875=5³7²11²23, and none of its 72 divisors produces a valid positive integer c. Direct trial through √D checks its 36 unordered factor pairs' count independently.

## An all-height obstruction to further affine alignments

Suppose the rational affine map L(X)=mX+b carries two distinct roots of F, drawn from {0,−1,−1/8}, onto two of these roots. Suppose x and y=L(x) are positive integers with x<y and sf(F(x))=sf(F(y)). **Then y=8x.**

A negative slope forces b≤0. A positive slope m<1 forces b≤m<1, ruling out an increase of one on any positive input. For m=1 the distinct pair distances 1, 7/8, 1/8 give only the identity. Comparing the ordered two-root distances and intercepts for m>1 gives exactly 8X, 7X−1/8 and (8X+1)/7. The second has no integer values at integers.

For the last map write x=7u−1, y=8u−1. Then F(x)=49u(7u−1)(8u−1), F(y)=8u(8u−1)(64u−7). A common squareclass implies that 2(64u−7)(7u−1)=z² for some positive integer z. Thus L=896u−113 and M=8z satisfy
`L²−14M²=225, L≡6 (mod 7), M≡0 (mod 4)`.
If M≥60, multiplication by 15−4√14 sends this solution to L′=15L−56M>0 and M′=15M−4L≥0. Positivity of L′ follows from 15√14>56. Nonnegativity of M′ follows from M²≥3600. Also M′<M because 14M<4L. This preserves the norm and both congruences. The only nonnegative M<60 for which 225+14M² is square give (L,M)=(15,0),(27,6),(69,18). The first has L≡1 modulo 7; the other two have M≡2 modulo 4. Descent therefore rules out this final affine map at every height.

The finite and affine conclusions apply only when the input squareclasses agree. They do not bound the number of arbitrary positive marks on one target curve. No six-witness construction follows.

## Replay

Compile `pairs.cpp` and `independent.cpp` under C++17, passing 10000000 as their sole argument. Feed the first program's output to `python enumerate.py groups-10m.tsv paired-10m.json`. Run `python rectangle.py 1000 <10^80 in decimal> rectangle-1000.json`, then `python audit.py`. All source files and compact receipts are covered by the manifest.
