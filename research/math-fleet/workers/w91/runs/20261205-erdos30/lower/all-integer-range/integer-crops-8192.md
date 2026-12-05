# Integer Sidon rulers through 8,192 marks

For every integer \(6\le m\le8192\), there is an integer Sidon set of \(m\) marks in \([1,(m-1)^2-5]\). Consequently, for every integer \(20\le N\le67{,}108{,}858\),

\[
 h(N)\ge \lfloor\sqrt{N+5}\rfloor+1.
\]

Indeed, take \(m=\lfloor\sqrt{N+5}\rfloor+1\). The stated range gives \(6\le m\le8192\) and \((m-1)^2-5\le N\). The six-mark base is \(\{1,2,5,11,13,18\}\). Each of the other 8,186 sizes has a row in `crops-8192.csv`. Each row gives the mark count, prime-power field order, invertible exponent multiplier, first occupied residue, and occupied interval width. The independent verification checks that the directed interval contains exactly the claimed number of actual marks.

## Recovering the trace-one ruler

For each supplied prime-power \(q\), take the archived polynomial \(X^2-tX+n\) over \(F=\mathbb F_q\). Both programs check the full order \(M=q^2-1\) of the residue \(x=X\); hence its powers fill the nonzero elements of the two-dimensional algebra and that algebra is a field \(E\). They separately check \(x^{q+1}=n\) and that \(n\) generates \(F^\times\).

The set \(S=\{e\bmod M:\operatorname{Tr}_{E/F}(x^e)=1\}\) has \(q\) marks and is cyclic Sidon. To see the latter, write its trace-one elements as \(h(\theta+c)\), \(c\in F\), with \(h\) spanning the trace-zero line and \(\theta\notin F\). Equality of products of two such elements gives equality of the sum and product of the two base-field coordinates, by linear independence of \(1,\theta\). Thus the unordered pairs coincide. Multiplication of exponents by a unit preserves cyclic Sidonicity. Translating an occupied arc to begin at 1 preserves Sidonicity for integer sums, as integer equality implies equality modulo \(M\).

The generator partitions the nonzero field into the directions \(x^jF^\times\), \(0\le j\le q\). Exactly one direction has trace zero. In every other direction the one trace-one point has exponent
\[
   j+(q+1)\log_n\!\bigl(1/\operatorname{Tr}(x^j)\bigr).
\]
The generating program tabulates the base-field logarithms and recurs on the trace of \(x^j\). It then tests consecutive marks in sorted unit dilations. If the two ends of a directed interval between marks are \(d\) residues apart and precisely \(q-m\) marks lie strictly between them, the complementary arc has \(m\) marks in \(M-d+1\) sites.

The independent replay instead enumerates the affine points \(c+dx\) satisfying \(2c+td=1\), recovers the projective class of each using its coordinate ratio, and recovers the base-field scalar from its nonzero coordinate. Matrix powering verifies the quadratic order. Sorted binary searches count the marks in each supplied crop. This replay reads the certificates directly and does not use the source program's choice of gap or trace recurrence.

## Reproduction

Build from the directory containing the two crop programs; pass `-I` pointing to the previously archived prime-power phase sources. The verifier consumes `fifth-phases-65536.txt`, `independent_fifth_replay.cpp`, and the checked CSV. The ordinary C++ release build uses no Lean declarations. The JSON receipt includes the exact compilation and replay commands, compiler version, hashes, output and status. This is a finite integer bound. The all-size asymptotic Erdős statement remains open.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Werror -I.. independent_integer_crops.cpp -o independent_integer_crops
./independent_integer_crops ../fifth-phases-65536.txt crops-8192.csv
```

[Replay from this repository layout](integer-crops-8192-independent.json). The original receipt preserves its working-directory paths.
