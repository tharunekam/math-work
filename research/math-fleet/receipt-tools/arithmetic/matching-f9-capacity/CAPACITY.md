# Capacity of the nine-point-grid extension

The earlier matching construction supplies five paired-direction grids on 81 labels. Each grid is a permutation of the 81 cells of a \(9\times9\) array. In the literal certificate, integer \(9x+y\) denotes the cell in row \(x\) and column \(y\).

The verifier checks all 405 positions and all \(\binom{81}{2}=3240\) unordered pairs. Every pair of distinct labels shares a row or a column in exactly one of the five grids. Restricting the label set or removing cells preserves the upper bound of one shared endpoint per pair.

The primitive uses \(m\) labels, \(f\) full grids, and one partial grid when \(f<5\). If it uses all five full grids, its partial-grid size is zero. A partial grid with \(r\) endpoints has a rectangle with side lengths \(\lfloor r/2\rfloor\) and \(\lceil r/2\rceil\). Here \(0\le r\le17\), so both sides are at most 9.

Select labels inside this rectangle first, then fill the remaining positions from the other labels. The full grids each contribute \(m\) cells. The partial grid contributes

\[
\min\left(m,\left\lfloor r^2/4\right\rfloor\right).
\]

This component uses \(2m+18f+r\) anchors. The replay verifies 7,371 descriptors on the five literal grids with \(1\le m\le81\), \(0\le f\le5\), and \(r=0\) whenever \(f=5\). These checks count 744,465 retained cells.

## Finite capacity calculation

The implementation enumerates all admissible descriptors for field orders 5, 7, 9, and 11, as well as the existing single rational rectangle. It records each descriptor at its minimum anchor count. Taking prefix maxima over anchor count permits additional unused anchors.

For each order \(n\le445\), the program considers every ordered split \(n=a+b\) and every single component. The resulting two-component capacity has SHA256

    226a148a1af44fbb4d79436efd7d2a4c5a867077488dfdcd1b797176d0ce63f0

over the compact JSON array of its 446 integer entries. The computation visits 27,523 primitive descriptors and 99,681 ordered splits. At order 222, a component with 67 labels, four full grids and 16 partial endpoints gives 332 cells. At order 223, increasing the partial endpoints to 17 gives 335 cells.

For every \(223\le n\le445\), the computed capacity \(C(n)\) satisfies \(2C(n)\ge3n\). The minimum excess \(2C(n)-3n\) on this interval is zero.

## Infinite extension

For \(n\ge223\), write \(n=223q+r\) with \(0\le r<223\). Use \(q-1\) components of order 223 and one component of order \(223+r\). Here a component of such order may itself be the disjoint union realizing its two-component capacity. The orders on which the bound is used all belong to the verified interval. Additivity gives an attainable cell count \(A(n)\) with \(2A(n)\ge3n\).

Write \(T(n)=n(n-1)/2\). For an integer \(k>T(221)=24310\), choose the least \(n\) such that \(T(n)\ge k\) and \(T(n)\) has the same parity as \(k\). Then \(n\ge222\), and \(\Delta=T(n)-k\) is even.

For odd \(n\), \(T(n-1)\) is the immediately preceding triangular number with the same parity as \(T(n)\). Hence \(\Delta<n-1\). For even \(n\), the immediately preceding one is \(T(n-3)\), giving \(\Delta<3n-6\).

At \(n=222\), twice the certified capacity is 664, which exceeds \(3n-6=660\). For \(n\ge223\), twice the attainable capacity is at least \(3n\). In every case one can retain precisely \(\Delta/2\) cells. The resulting total \(T(n)-2(\Delta/2)\) equals \(k\).

For \(347\le k\le24310\), direct enumeration of totals \(T(n)-2e\), with \(0\le n\le445\) and \(0\le e\le C(n)\), leaves 3,369 missing values, the largest 22,159. These missing values describe the finite obligations for this capacity method.

## Reproduction and attribution

The source includes the five literal grids and a separate verifier for their pair-incidence property. Run

    node independent-capacity.mjs > replay.json

The output should equal the result object in report.json. The complete computational body was replayed in JavaScript V8. Native Node and Lean verification remain pending.

The grids derive from function f9Geometry in the existing matching347.mjs source on tharunekam/math-work at commit 52c50ce9bed9f04f3e00e3cc8b64bab7adc1f7c5. The original source's Git blob is 27f700732799c7f56fdcb4a0bfbcd619eb9ebe1e and its SHA256 is b172096c867cb570b4ad082c8afa63727350bb4b0a79f49d9c580ac5acaa1d01. The capacity audit introduces a separate executable and report.
