# Independent mixed radices through twelve

In each raw row independently choose an arbitrary infinite radix schedule \(b_0,b_1,\ldots\) from \(\{2,\ldots,B\}\). With \(s_0=1\), \(s_{j+1}=b_j s_j\), expand each index \(n=\sum_j d_j s_j\). The sign at this row index is the product of independent signs attached to the position-and-digit pairs \((j,d_j)\), where digit zero always contributes \(+1\). Both the schedule and every digit sign may vary between rows. For the nine weights \(1,\ldots,9\), the following maxima concern flat product coefficients in all unshifted degrees from zero through the listed endpoint.

| Largest allowed radix \(B\) | Maximum flat degree | Normalized row tuples at the maximum |
|---:|---:|---:|
| 2 | 21 | 24 |
| 3 | 22 | 1,616 |
| 4 | 22 | 9,478 |
| 5 | 23 | 26 |
| 6 | 30 | 2,231 |
| 7 | 31 | 168 |
| 8 | 33 | 8 |
| 9 | 33 | 804 |
| 10 | 33 | 1,196 |
| 11 | 42 | 102 |
| 12 | 42 | 318 |

Each finite row word is counted once even when multiple schedules realize it. The replacement \(X\mapsto-X\) allows normalization of row 1's first sign to \(+1\): at a given weight and place it merely multiplies each digit sign by \((-1)^{w d_j s_j}\). Thus normalization preserves the maxima and halves the number of labelled solutions.

**Exact verification.** The trie method enumerates radix schedules until the place value exceeds the needed row index. It assigns all signs to the available nonzero digits, computes every row word, and inserts the distinct words in a prefix trie. The quotient method instead accepts a current row word \(a_0,\ldots,a_h\) with \(a_0=1\) exactly when some first radix \(b\) satisfies
\[
                 a_n=a_{b\lfloor n/b\rfloor}a_{n\bmod b}
            \quad(0\le n\le h)
\]
and the decimated word \(a_0,a_b,\ldots,a_{b\lfloor h/b\rfloor}\) passes the same test. Positions in the first digit block carry free signs, and this recursion terminates. In either method every admitted finite row word extends to an infinite mixed-radix row, by continuing its schedule and selecting arbitrary unused digit signs.

At weighted degree \(d\), the search chooses the next sign of each row whose weight divides \(d\), rejects unavailable word continuations, and computes the exact product coefficient. The trie method uses a balanced multiplication tree and the quotient method uses successive factors. In an internal multiplication node \(AB\), the degree-\(d\) coefficient is \(A_d+B_d+\sum_{j=1}^{d-1}A_jB_{d-j}\), since both constant coefficients are one. The absolute convolution sums at every internal node are bounded by the unsigned restricted partition counts, which the verifier checks against the exact binary64 integer range. The search has no heuristic cut or visit budget.

At \(B=12\), both methods visit 27,043,946 flat prefix nodes including the root. The first empty degree is 43. The receipt includes the complete degree histograms and witnesses at the last nonempty level. A maximum through unshifted degree 42 corresponds to degree 51 after the registered \(X^9\) shift. The class allows no schedule radix exceeding twelve, and its obstruction leaves general unrestricted rows open.

**Reproduction.** Save blob a520b8ec7cddd9c45d43fcf0d6c8ea4094fa0c59 as verify-mixed-radices.js and run each mode at the first empty degree. For example use `node verify-mixed-radices.js 12 43 trie` and `node verify-mixed-radices.js 12 43 quotient`.
