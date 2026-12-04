# Fixed-shift Hankel tests on Shallit's four-letter word

For the fixed point beginning at 1 under 1→12, 2→23, 3→14, 4→32, let H(n,k) be the integer Hankel matrix with entries w[k+i+j] for 0 ≤ i,j < n, starting the word at index zero. At each shift in the following table every H(n,k), 1 ≤ n ≤ N, was invertible modulo 2^61−1. These are five fixed-shift experiments. The full two-parameter problem remains open in this work. Historical priority and overlap are undergoing separate review.

| k | N |
| ---: | ---: |
| 0 | 32768 |
| 1 | 65536 |
| 16777213 | 131072 |
| 23119479 | 131072 |
| 6148914691236517205 | 262144 |

A further run at shift zero with requested limit 1048576 was stopped before issuing a result. It contributes no additional tested orders.

## Index conventions and proof

Over a field K, take A(x)=∑_{i=0}^{2N−1} w[k+i] x^{2N−1−i} and F(x)=A(x)/x^{2N}. Write deg for the largest exponent of a Laurent series at infinity, with deg(0)=−∞. A vector giving the coefficients q_j of Q(x)=∑q_j x^j annihilates H(n,k) exactly when deg Q<n and there exists P∈K[x] with deg(FQ−P)≤−n−1. Indeed, the coefficient of x^{−i−1} is ∑q_j w[k+i+j] for 0≤i<n. Removing the polynomial part of FQ gives P.

Let P_j/Q_j be the regular polynomial continued-fraction convergents of F, starting with P_0=0,Q_0=1, and let d_j=deg Q_j. Euclidean division gives d_j as the cumulative degrees of the partial quotients and deg(FQ_j−P_j)=−d_{j+1}, with zero residual for the terminal exact convergent. This follows by substituting the next complete quotient into the unimodular two-by-two convergent matrix. When d_j<n<d_{j+1}, Q_j is a nonzero kernel vector. The terminal exact denominator likewise witnesses every strictly larger n. Conversely, at n=d_j>0 a putative Q,P with deg Q<n and deg(FQ−P)≤−n−1 must satisfy P Q_{j−1}−P_{j−1} Q=0. Both Q(FQ_{j−1}−P_{j−1}) and Q_{j−1}(FQ−P) have negative degree, and their difference is the indicated polynomial. Coprimality of P_{j−1},Q_{j−1} now makes (P,Q) a multiple of (P_{j−1},Q_{j−1}). Every nonzero multiple's residual has degree at least −n, a contradiction. Thus the positive d_j are exactly the invertible orders. A=0 gives none.

The C++ half-GCD accelerates this Euclidean prefix. It stops when the second remainder has degree below N. The accumulated positive quotient degrees sum to 2N minus the degree of the first remaining polynomial, as checked in the executable. The degree of any next denominator is then >N. Packed GMP multiplication uses 192 bits per coefficient. The unreduced coefficient sum is below length times (2^61−1)^2, below 2^192 throughout the accepted size range. The computation uses unsigned 64-bit shifts. These five inputs have k+2N−1<2^64.

## Independent checks

The differential script uses dense finite-field determinants at every tested order up to 128, including artificial zero/sparse streams and the genuine word. All 2,415 comparisons agreed, including 809 modular zeros. The five primary pilot receipts use p=2^61−1.

Two separate binary certificates use p=5. Each encodes four polynomials U,V,R,S low-degree first. The Python verifier reconstructs the letters by dyadic block inflation and checks with exact packed-integer multiplication that US−VR=±1, deg(V)<N, and deg(Ux^{2N}+VA)=N. These identities alone suffice for nonsingularity. For a hypothetical singular P,Q as above, Q(FV+U)−V(FQ−P)=QU+VP has negative degree and is therefore zero. Since gcd(U,V)=1, the pair (P,Q) is a polynomial multiple of (−U,V). But deg(FV+U)=−N, so a nonzero polynomial multiple cannot have residual degree ≤−N−1. This is an independent check of the order-32768 determinant at shift 1 and order-131072 determinant at shift 23119479, even without trusting the half-GCD. The supplied single-order certificates cover those two determinants.

Run from this directory with Python 3, g++ and GMP.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror fixed_shift.cpp -lgmp -o fixed_shift-bin
./fixed_shift-bin 262144 6148914691236517205
python differential.py
python verify_single.py sample32768.gz
python verify_single.py sample131072.gz
```

To regenerate the polynomial rows, extract the unchanged arithmetic prefix used by the primary executable, then compile the exporter.

```sh
python -c "from pathlib import Path; s=Path('fixed_shift.cpp').read_text(); Path('fixed_shift_core.tmp.hpp').write_text(s.split('int main(int argc,char**argv){')[0])"
g++ -std=c++17 -O3 -Wall -Wextra -Werror cert_export.cpp -lgmp -o cert_export-bin
./cert_export-bin 131072 23119479 5 sample131072.raw
gzip -nc sample131072.raw > sample131072.gz
```

A nonzero determinant in one prime field certifies a nonzero integer determinant. A zero modulo a prime would require further investigation. No candidate zero in the integer problem is reported here.
