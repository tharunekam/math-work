# Unrestricted exponent heights at seven and nine exceptional marks

For \(n=7\) or \(9\), let \(T\) be any set of \(n\) distinct positive integer exponents. For every finite \(S\) of odd cardinality \(m\le13{,}333{,}335\), one has \(W_1(S)\ne W_3(T)\), with no assumption on the shapes, minima, maxima or adjacency of the supports. Here \(W_d(U)=\sum_{I\subseteq U}(d)_{|I|}2^{\sum I}\).

This adds actual unbounded-height exclusions to @kamijyojapan's registered adjacent-support case. The [2,001 all-shape census](../leading-term/Cardinality2001.md) handles the lower ordinary orders. The elementary moments and their canonical predecessors retain the credits of @RoaringRagnar, @jknollm and @YizhiJiao. The new computations cover every odd order from 2,003 through 13,333,335. Unrestricted ordinary order at arbitrarily large exceptional exponents remains open.

| Exceptional order | Eligible ordinary order/phase pairs | Primary prefix nodes | Independent replay nodes | Live leaves |
| --- | --- | --- | --- | --- |
| 7 | 1,131,242 | 100,557,118 | 100,556,868 | 0 |
| 9 | 915,837 | 109,428,307 | 109,427,791 | 0 |

## The binary and real necessary conditions

Use the complement expansion \(A_h(B)=\sum_i e_i(2^{-B})/h^{\underline i}\). Equality of full moments forces
\[
             M A_m(S)=c A_p(T),\qquad p=n+2,\quad
             c=p!2^{-k-1},
\]
where \(M\) is the normalized factorial \(m!\) in \([1,2)\), and the integer \(k\) specifies its relative dyadic phase. Every viable phase lies in the enumerated finite range by \(1\le A_h\le h/(h-1)\), and the deliberately generous phase guard retains a superset of those phases.

At each exponent the exceptional bit is the binary branch. The ordinary bit is determined exactly by \(W_1(S)=W_3(T)\bmod 2^{e+1}\): both moment insertions have odd leading multiplier. Thus the tree contains every possible pair of prefixes. Reciprocal mass at all future exponents starting at \(e\) is at most \(2^{1-e}\). The complement expansion on a prefix \(B\), with new tail mass \(w\), increases by at most \(2(w/h)/(1-w/h)\). Consequently a prefix's possible completed factor lies between its current value and that value plus \(4w/h\). Intervals for the two sides are rounded outwards before a disjoint pair is discarded.

At every tested order \(m\ge2003\), the inequality \(m(m+1)/2>nF+\log_2((n+2)!)\) holds for either final depth \(F=60,62\). Hence if all \(n\) exceptional bits are already used below \(F\), the full ordinary monomial exceeds the entire exceptional moment and that branch is impossible. This removes a saturated exceptional prefix. All other branches retain the entire, unlimited future tail bound and are continued until their two real intervals separate. Every leaf separates by the final depth.

## The primary directed representation

The primary implementation maintains a bracket for \(m!\) using 93 fractional bits. Integer multiplication and the same power-of-two renormalization on both endpoints preserve its accumulated enclosure. Within the prefix tree it propagates the scaled rows
\[
 T_j=j!A_j(B),\qquad
 S_j=\frac{A_{m-j}(L)}{m^{\underline j}},
\]
including the appropriate constant mantissa multipliers. Adding a reciprocal weight \(x=2^{-e}\) to the exceptional prefix updates \(T_j\) by \(xT_{j-1}\), in descending index order. Adding it to the ordinary prefix updates \(S_j\) by \(xS_{j+1}\), in ascending order. Each dyadic product is rounded down.

For the ordinary rows the final row is 9. Its true scaled value is at most \(2\cdot2^{94}/(2003-8)^9<1\); keeping the zero lower approximation is valid. Initial errors in every earlier row are below 2. A reciprocal insertion multiplies the maximal inherited row error by at most \(1+x\) and adds less than one rounding unit. Since all distinct positive reciprocal weights sum to less than one, the product of these factors is less than 3. An allowance of \(4F\) fixed-point units covers the resulting error through \(F=60\). Twice the factorial interval width separately covers the initial mantissa uncertainty since \(A_m\le2\). The exceptional row propagation is exact at the root and has the same rounding bound.

The modular moment rows use unsigned arithmetic modulo \(2^{64}\). The first neglected term involves eleven distinct positive exponents, whose sum is at least 66, so it cannot affect the tested bits through 60. All real mantissa products fit within unsigned 128 bits: the factorial multipliers are scaled before multiplication, and viable root phases keep the compared values below a fixed multiple of \(2^{93}\). Multiplication by any tested ordinary order adds fewer than 24 bits.

## The independent representation

The replay instead uses one-sided 86-bit mantissas, bracketed between \(z-3m\) and \(z\). The relative contribution of each upward rounding is at most \(2^{-86}\), with \(z\le2^{87}\), so this lower endpoint is conservative. Complement factors themselves are represented at precision \(2^{64}\). Exceptional updates use \(A_j\leftarrow A_j+xA_{j-1}/j\). Ordinary updates use \(A_{m-j}\leftarrow A_{m-j}+xA_{m-j-1}/(m-j)\). The latter truncates at total reciprocal degree eight; the omitted tail in its top row is at most \(\sum_{i\ge9}m^{-i}\), below one \(2^{64}\)-scaled unit. The same \(4F\) roundoff bound is retained at \(F=62\).

A split-limb multiplication computes \(\lfloor xy/2^{64}\rfloor\) exactly, including the rounding direction for the upper comparison. The largest internal product has fewer than 128 bits. Independently reconstructed elementary-symmetric polynomials of the direct weights determine the modular parity at each branch, through degree ten. Degree eleven again vanishes modulo the needed \(2^{63}\). Thus the second replay changes mantissa direction, factor normalization, reciprocal depth, modular representation, and final exponent depth.

[Primary source](verify_all_height_7_9.cpp) · [Primary result](all-height-7-9-primary.txt) · [Independent source](replay_all_height_7_9.cpp) · [Independent result](all-height-7-9-replay.txt). Each source accepts 7 and 9 as command-line arguments, and reproduces both complete rows.

The full ordinary term also gives finite-height consequences without any ordinary cardinality restriction. Put \(D=13{,}333{,}337\). An exceptional order \(n\) is excluded whenever \(n\max T+\lceil\log_2((n+2)!)\rceil\le D(D+1)/2\), using \(W_3(T)<(n+2)!2^{n\max T}\).