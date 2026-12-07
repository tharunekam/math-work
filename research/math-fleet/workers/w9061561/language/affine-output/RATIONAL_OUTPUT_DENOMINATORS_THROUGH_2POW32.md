# Rational leading denominators through \(2^{32}\)

Let \(n_i\) be nonnegative integers, \(t_i\) unbounded increasing integers, and suppose \(n_i/10^{t_i}\to\alpha>0\) is rational. Strip factors 2 and 5 from the reduced denominator of \(\alpha\), leaving \(q\). If \(q\le2^{32}=4294967296\) and \(q\notin\{1,3,11,33\}\), the triangular targets \(T_{n_i}\) eventually have no ordinary decimal adjacent-difference preimage. This includes triangular output indices prescribed by any positive-degree rational polynomial on decimal powers. The surviving four normalized denominator values do not assert existence of infinitely many triangular preimages.

Montgomery's Table 1, row \(a=10\), gives exactly \(3,487,P=56598313\) as base-ten Wieferich primes below \(2^{32}\). Consequently the finite-support theorem covers the entire specified range, including its even upper endpoint. Its exact list has only the following multiples of \(P\) below that endpoint, with cofactors
\[
 1,\ 3,\ 7,\ 9,\ 11,\ 13,\ 21,\ 31,\ 33,\ 39 .
\]
The first four have already been excluded. This paper checks the other six without imposing hypotheses on the ordinary preimage. [Montgomery, *New solutions of* \(a^{p-1}\equiv1\bmod p^2\), *Math. Comp.* 61 (1993), 361–363, Table 1](https://electronicsandbooks.com/edt/manual/Magazine/M/Mathematics%20of%20Computation/1960-2002/pdf/1993_v061_n203/2152960.pdf#page=2) · [Finite support and complete candidate list](RATIONAL_OUTPUT_FINITE_SUPPORT.md) · [The four preceding mixed cases](RATIONAL_OUTPUT_DENOMINATORS_THROUGH_509384817.md)

## A finite test using relative rotations

For \(q=cP\), let \(M\) be its translated grid size, \(b=c^2/M\), and \(e=\operatorname{ord}_b(10)\). Every cyclic decimal rotation of a physically possible leading mantissa requires the ordinary six-digit words for every member of the entire grid. Its grid offset can be normalized to \(x+t/b\bmod1\), with \(x=(1+PA)/P^2,\ 0\le A<P,\ \gcd(t,b)=1\). At any sampled multiplier \(h=k^{Pe}\bmod P^2\), the same \(t\) must still be viable at \(xh+t/b\bmod1\). [Normalization and subgroup proof](RATIONAL_OUTPUT_DENOMINATORS_THROUGH_509384817.md)

There is a further necessary condition. Multiplication by \(10^{P-1}\) fixes the \(P^2\)-component and acts on \(t\) by \(t\mapsto10^{P-1}t\bmod b\). Hence every \(t\) in this relative orbit must pass simultaneously at any sample. It suffices to retain one bit for that *whole* unit orbit, deleting the bit as soon as one member cannot supply all the required physical substrings. The order of these operations is legitimate because all rotations commute.

Write \(S=10^6\) and \(d=\lfloor S(xh\bmod1)\rfloor\). In terms of \(d\) alone the six-digit cell for \(xh+t/b\bmod1\) is either \((d+\lfloor St/b\rfloor)\bmod S\) or its successor modulo \(S\). Keeping either cell yields a relaxation. For every offset cell \(w\), the grid condition requires all the ordinary six-digit words with indices \(\lfloor(w+Sj)/M\rfloor,\ 0\le j<M\), as in the preceding theorem. Thus before the address loop the program can precompute for every \(d\) a bitset of all still-possible relative orbits. At one address it intersects the precomputed bitsets across samples. An empty intersection precludes every genuine initial offset at that address.

| \(c\) | \(M\) | \(b\) | \(e\) | Unit shifts | Relative orbits |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 11 | 11 | 11 | 2 | 10 | 10 |
| 13 | 13 | 13 | 6 | 12 | 12 |
| 21 | 7 | 63 | 6 | 36 | 36 |
| 31 | 1 | 961 | 465 | 930 | 186 |
| 33 | 11 | 99 | 2 | 60 | 60 |
| 39 | 13 | 117 | 6 | 72 | 72 |

The \(c=31\) row uses 186 five-element orbits. The other rows have singleton relative orbits. Long multiplications and modular powers in the exact controls use arbitrary-precision integers. The address loop computes \(d\) from two limbs as in the earlier certificate, with \(S P,P^2<2^{52}\). Its relaxed interval calculation uses no products of size \(bSP\). All 56,598,313 normalized addresses are checked separately for each cofactor, with all allowed unit shifts. The companion receipt records actual rejection counts and independently verified schedules. Eventual exclusion of the ordinary words follows from convergence of finite prefixes to the nonterminating leading mantissa. [Leading convergence argument](RATIONAL_OUTPUT_LEADING.md)

[Self-contained executable](rational-output-mixed-through-2pow32.mjs) · [Exact receipt](rational-output-mixed-through-2pow32.json)
