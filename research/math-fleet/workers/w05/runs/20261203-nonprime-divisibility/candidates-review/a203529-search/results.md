# Valuation search for A203529

The registered statement asks whether \(\prod_{j=0}^{n-1}j!\) divides \(\prod_{i<j}(c_i+c_j)\), where \(c_i\) lists the positive nonprimes, beginning \(1,4,6,8,9\). Every prefix through \(n=100000\) passed. No claim about all \(n\) follows from this computation.

For a prime power \(q=p^r\), let \(P_q(n)\) count the unordered pairs with \(q\mid c_i+c_j\), and let \(D_q(n)=\sum_{j=0}^{n-1}\lfloor j/q\rfloor\). The prime valuations of the two products are the sums of \(P_q(n)\) and \(D_q(n)\) over powers of the same prime \(p\). Checking \(P_q\ge D_q\) at each power suffices. A failure at a single power would require checking the complete sum before deciding divisibility. Only \(q<n\) can have \(D_q>0\).

| Last prefix | Last nonprime | Prime-power inequalities with positive denominator tested | Full prime valuations certified | Negative prime-power gaps |
|---:|---:|---:|---:|---:|
| 5,000 | 5,757 | 1,955,387 | 1,796,864 | 0 |
| 100,000 | 110,486 | 512,971,848 | 504,803,463 | 0 |

At 5,000, [search.cpp](search.cpp) uses a smallest-prime-factor sieve and factors each of the \(5000\cdot4999/2\) pair sums once. It accumulates full prime valuations directly, including numerator contributions from powers exceeding \(n\). For each newly appended \(c_n\), the new denominator valuation at \(q\) increases by \(\lfloor(n-1)/q\rfloor\). The [first log](first5000.log) records the direct valuation results.

The independent [Python implementation](verify.py) identifies nonprimes by trial division and processes one prime power at a time. Adding \(c_n\) increases \(P_q\) by the number of earlier values in residue class \(-c_n\bmod q\). It computes \(D_q=qk(k-1)/2+kr\) directly using \(n=kq+r\), then sums across powers to check the full valuations. Its counts and minima agree with the first implementation. [Independent log](residue5000.log)

The larger [sweep](sweep.cpp) uses a Boolean prime sieve, a pair-count histogram of size \(q\), and 64-bit integer accumulators. Both the received term \(c_n\bmod q\) and denominator increment are updated using increasing interval endpoints. This implements the per-power sufficient condition for all relevant prime powers. It reproduced the 5,000-prefix counts and finished the 100,000-prefix bound. [Control log](sweep5000.log) · [Main log](sweep100000.log)

The C++ programs need only the standard library. To reproduce:

~~~
g++ -std=c++20 -O3 search.cpp -o search
./search 5000
python verify.py 5000
g++ -std=c++20 -O3 sweep.cpp -o sweep
./sweep 5000
./sweep 100000
~~~
