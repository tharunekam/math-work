# Why the two 23-digit enumerators retain every candidate

Let $T(n)=n(n+1)/2$ and $v=D(T(n))$. A nonnegative integer $v$ is triangular exactly when $8v+1$ is a square. Its positive square root is automatically odd, giving the unique index $(\sqrt{8v+1}-1)/2$. The independent scanners use modular conditions to discard impossibilities before this final decision. The following checks apply throughout $141421356237\le n\le447213595499$.

## Wide scanner

The source maintains the invariant $T(n)=10^8 h+\ell$ with $0\le\ell<10^8$. On advancing the index it adds $n+1$, using the quotient and remainder of $\ell+n+1$ to carry into $h$. The initial 128-bit product gives the exact first triangle.

A table computes internal digit differences of each four-digit block, in both padded and unpadded form. Joining a padded block supplies exactly one extra difference, between the preceding units digit and the new block's leading digit. The high part is processed without leading padding. The low part always consists of two padded four-digit blocks, including zero digits where required.

The low four digits of $v$ determine $v\bmod625$ since $625\mid10^4$. If $v=T(j)$, its residue occurs among $T(0),\ldots,T(624)$ modulo 625. Indeed for any odd modulus $m$, $T(j+m)-T(j)=mj+m(m+1)/2$ is divisible by $m$. The same argument with $m=91$ justifies the second triangular-residue table. Neither test can discard a triangular output. A final corrected integer-square test handles the survivors. [Pinned W109 source](https://github.com/tharunekam/math-work/blob/6409cbd5198da6b55915efc5a964dddcf1741651/research/math-fleet/workers/w109/runs/a087597/extended-census/search_wide.cpp)

## Independent scanner

This program uses five-digit blocks. It advances the 128-bit triangle directly. It precomputes the admissible low four output digits for each $n\bmod200000$. On increasing $n$ by 200000, its triangle increases by $200000n+100000\cdot200001$, so the last five decimal digits are unchanged. Those five digits determine the final four digit differences. The permitted four-digit residues of a potential output triangle are enumerated for every index modulo 20000, a period of $T(j)\bmod10000$ by the same calculation. A genuine output triangle therefore always passes.

For a retained input, the program splits $T(n)$ at $10^{15}$. It transforms the high block without padding, then combines three padded five-digit blocks using each boundary edge. It independently computes $8v+1$ and tests it against *all* square residues modulo 30030. Every integer square passes this test, and the final integer-square check decides equality. [Pinned independent source](https://github.com/tharunekam/math-work/blob/6409cbd5198da6b55915efc5a964dddcf1741651/research/math-fleet/workers/w109/runs/a087597/independent/enumerate36b.cc)

## Ranges, square roots and indexing

Every triangular input lies below $10^{23}$; its decimal difference has at most 22 digits, so $8v+1<8\cdot10^{22}$. The input product, triangle, reconstructed output, and discriminant fit in 128 unsigned bits. The wide scanner holds $h<10^{15}$ and $\ell+n+1<5\cdot10^{11}$ in 64 bits. The five-digit scanner's high part is below $10^8$ and its padded fractional tail is below $10^{15}$, also within 64 bits. The estimated square root is below $3\cdot10^{11}$ and fits in 64 bits. Each correction multiplies in 128 bits.

The floating-point square root only chooses an initial estimate. Both programs increment or decrement the estimate using exact integer products until $s^2\le8v+1<(s+1)^2$. They accept only if $s^2=8v+1$, so floating-point equality never determines a witness.

The wide scanner accepts a closed interval $[a,b]$. The five-digit scanner accepts a half-open interval $[a,b+1)$. The driver translates these end conventions explicitly. Previously scanned wide intervals are intersected with the shard, authenticated, and supplemented only by the exact gaps. The second scanner always runs across the entire closed shard. A final Python replay independently obtains the decimal differences, square roots and triangular indices of all witnesses. [Shard driver](scan_layer23.py) · [Complete interval construction](LAYER23.md)
