# A finite Sidon set from the first 114 dyadic blocks

The 114 certified blocks give one finite Sidon set \(A\) of exactly **27,506,351,319,845** positive integers. Its largest element is

\[
N_* = 4,683,451,957,576,667,716,005,519,575,971,422,135.
\]

The last block alone contributes 7,705,468,942,187 elements. Here the Sidon property applies to all sums from \(A\), including sums using elements from different blocks. The construction is explicit through its index formulas. [Dyadic block construction](band-rulers.md) · [Independent arithmetic review](band-review.json)

## Encoding and proof

For \(0\le j\le113\), put \(f(j)=(-1)^j j\). Its least and greatest values are \(-113\) and \(112\). For \(1\le a<2^{114}\) define

\[
E(a)=451 a+f(\lfloor\log_2 a\rfloor),\qquad
A=\bigcup_{j=0}^{113} E(B_j).
\]

Equal code sums have tag sums congruent modulo 451. The tag sums lie in \([-226,224]\), an interval of width 450, so this congruence determines the tag sum exactly. Subtraction and division by 451 recover the ordinary sum. From the ordinary sum and tag sum the two dyadic labels are recovered by the alternating-label lemma: the maximum label has two consecutive possibilities, and the jump between their tags exceeds the entire diameter of the preceding tags. [Proof of the alternating-label lemma](polynomial-code.md)

For equal sums from \(A\), reorder their source pairs to match the recovered labels. If the two labels coincide, uniqueness follows from the source block's Sidon property. For distinct labels, compare \(a+b=u+v\), where \(a,u\) lie in one block and \(b,v\) in the other. If \(a\ne u\), then \(|a-u|=|v-b|>0\) occurs as a positive difference in two distinct blocks, contrary to the certificate. Therefore \(a=u\) and \(b=v\). This proves the Sidon property for the entire set.

The function \(E\) is strictly increasing on this finite domain: if \(a<b\), the increase in \(451a\) is at least 451 and the tag can decrease by at most 225. In particular, distinct points within and across blocks remain distinct, and block endpoints stay ordered.

## Exact endpoints and counts

Let \(k_j=\lceil 2^{j/2}/(j+2)^2\rceil\) and let \(w_j\) denote the actual span of the \(j\)-th block. Its minimum original point is \(2^j\). Its maximum coded point and the cumulative count at that endpoint are exactly

\[
N_j=451(2^j+w_j)+f(j),\qquad
|A\cap[1,N_j]|=\sum_{i=0}^j k_i .
\]

| Last scale \(j\) | Size of this block | Count through the endpoint | Exact coded endpoint \(N_j\) |
|---:|---:|---:|---:|
| 22 | 4 | 33 | 1,891,644,205 |
| 28 | 19 | 97 | 121,065,478,947 |
| 41 | 803 | 3,162 | 991,761,706,537,550 |
| 66 | 1,857,685 | 6,863,527 | 33,277,937,804,449,945,064,942 |
| 113 | 7,705,468,942,187 | 27,506,351,319,845 | 4,683,451,957,576,667,716,005,519,575,971,422,135 |

At scale 113 the exact original maximum is \(2^{113}+423898565842729516379190456=10384594140968221099790509037630648\). Its label is odd, so its code is 451 times that integer minus 113.

There is also a count available at every cutoff in the certified range. Since \(w_j<2^j\) and \(f(j)\le112\), we have \(N_j<902\cdot2^j\). For \(902\le N<902\cdot 2^{114}\) write \(j=\lfloor\log_2(N/902)\rfloor\), so \(0\le j\le113\). Then

\[
|A\cap[1,N]|\ge k_j
\ge\frac{2^{j/2}}{(j+2)^2}
>\frac{\sqrt{N/1804}}{(j+2)^2}.
\]

This is a finite construction. The registered infinite problem requires lower density at arbitrarily large cutoffs.

## Replay

The companion coded_horizon.py reproduces all block counts, exact spans, cumulative counts, and endpoints with integer arithmetic. It uses the independent seed and recursive prime certificates from review_bands.py. The 114 serialized rows have SHA-256 bc985ec5b964e44de7d2280b68c1a755e7b9b4fbf16c011970efd883bc40ed62.

The replay explicitly enumerates all 568 points from scales 0 through 35 and five representative points from every later scale. It compares all 459,361 unordered sums, including repeated summands, from those 958 sampled points. Each sum is unique and decodes to the correct ordinary sum and labels. The mathematical argument above extends the property to all 27,506,351,319,845 points. [Executable replay](coded_horizon.py)
