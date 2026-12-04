# Scaling the seven-distance seed by Gaussian radices and split-prime residues

Let \(A_0,B_0\subset\mathbf Z[i]\) be the sixteen-point masks in the inverse-spectrum report. Two direct lifts of these masks give exact, different asymptotic outcomes. The small-radix construction achieves the classical \(O(n/\sqrt{\log n})\) order, with a matching order lower bound for its untrimmed levels. The split-prime construction at primorial scale has an exponentially growing palette-to-size ratio for the full product code and for the specified high-rate correlated subcodes.

## 1. The seed at vector level

Its complete difference set is
\[
 U=A_0-B_0=\{z\in\mathbf Z[i]:N(z)\le29,\ z\equiv1\bmod(1+i)\},\qquad |U|=52.
\]
The seven norm values \(1,5,9,13,17,25,29\) have respectively \(4,8,4,8,8,12,8\) difference vectors. Enumerating the 256 ordered pairs gives the following multiplicities \(m(u)=\#\{(a,b):a-b=u\}\).

| \(m(u)\) | 1 | 2 | 4 | 5 | 7 | 9 | 13 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| Number of vectors \(u\) | 8 | 12 | 8 | 8 | 4 | 8 | 4 |

Thus \(\sum m(u)=256\) and \(\sum m(u)^2=1904\). The two masks obey \(B_0=iA_0-4+i\). The companion program verifies these identities directly and contains the two coordinate lists.

## 2. Small Gaussian radices fill a disk at every level

Set \(A_1=A_0,B_1=B_0\). At each later level choose a Gaussian integer \(\beta_j\) with \(2\le N(\beta_j)\le29\) and form
\[
 A_{j+1}=A_0+\beta_j A_j,\qquad B_{j+1}=B_0+\beta_j B_j.
\]
The relation \(B_j=iA_j+c_j\) persists, so both sizes are equal. Their complete difference sets obey the exact vector recurrence
\[
 D_1=U,\qquad D_{j+1}=U+\beta_jD_j. \tag{1}
\]
Every independent choice of the two difference vectors is realized by an actual pair of new points. Applying the norm after this vector sum includes its mixed dot-product term.

Let \(\Lambda=(1+i)\mathbf Z[i]\), which has covering radius one. Every \(D_j\) lies in one coset \(h_j+\Lambda\), with \(h_1=1\) and \(h_{j+1}=1+\beta_jh_j\) modulo \(\Lambda\). Define \(R_1=\sqrt{29}\) and \(R_{j+1}=|\beta_j|(R_j-1)\). Then
\[
 \{z\in h_j+\Lambda: |z|\le R_j\}\subseteq D_j. \tag{2}
\]
For the induction take \(z\) in the next coset and disk. Choose a smallest-modulus representative \(u\) of \(z-\beta_jh_j\) modulo \(\beta_j\Lambda\). Since the covering radius of \(\beta_j\Lambda\) is \(|\beta_j|\), one has \(|u|\le|\beta_j|\le\sqrt{29}\). Its parity is odd, so \(u\in U\). Now \((z-u)/\beta_j\) has the required preceding parity and modulus at most \(R_{j+1}/|\beta_j|+1=R_j\). This proves (2).

Write \(P_j=\prod_{\ell=1}^{j-1}|\beta_\ell|\), with \(P_1=1\). The normalized recurrence subtracts \(1/P_j\) at each step, giving
\[
 R_j/P_j=\sqrt{29}-\sum_{\ell=1}^{j-1}1/P_\ell
 \ \ge\ \sqrt{29}-(2+\sqrt2)>0.
\]
Equation (1) also bounds every \(|z|\) in \(D_j\) by a constant times \(P_j\), since the reciprocal products are summable. The same bound holds for the two point sets themselves.

Let \(B(X)\) count positive integers up to \(X\) expressible as two squares. Landau's theorem gives \(B(X)\sim KX/\sqrt{\log X}\) with \(K>0\). An even integer \(2m\) is representable exactly when \(m\) is, by multiplication or division of a Gaussian representative by \(1+i\). Thus both even and odd norm counts are asymptotic to \(KX/(2\sqrt{\log X})\). The zeros of the difference set contribute at most one further value. The two disk inclusions yield, uniformly in the stated bounded radices,
\[
 |\{N(z):z\in D_j\}|\asymp P_j^2/\sqrt{\log P_j}.
\]
As \(|A_j|\ll P_j^2\), this prevents a little-o gain for any untrimmed balanced, disjoint sequence of these levels. The argument does not pass this lower bound to arbitrary smaller submasks.

For the explicit choice \(\beta=3+2i\), the seed \(A_0\) covers all thirteen residues modulo \(\beta\). Every level \(A_j\) then covers every residue modulo \(\beta^j\), by induction on its lowest digit. Hence \(13^j\le|A_j|\ll13^j\). At every odd \(j\) the two colors have opposite parity, so they are disjoint. This gives a verified infinite recurrence of classical order. Between consecutive odd levels, the sizes have bounded ratio, so choosing the first odd level of sufficient size and taking equal subsets gives the same \(O(n/\sqrt{\log n})\) upper bound at every size. The proven order lower bound refers to the full levels.

| Level \(j\) | Each side | Color intersection | Distinct vectors | Squared-distance values |
|---:|---:|---:|---:|---:|
| 1 | 16 | 0 | 52 | 7 |
| 2 | 221 | 181 | 909 | 114, including zero |
| 3 | 2,934 | 0 | 12,796 | 1,109 |

Each row was computed both by (1) and by full direct pair enumeration. The second row describes the intermediate overlapping sets. The first and third are disjoint witnesses.

## 3. Squarefree primorial moduli and disks before equidistribution

Let \(\pi_j\) be pairwise coprime Gaussian primes over distinct rational split primes \(p_j>116\), \(N(\pi_j)=p_j\), and \(M_r=\prod_{j\le r}\pi_j\). Put \(P=\prod_{j\le r}p_j=N(M_r)\). All 52 vectors in \(U\) remain distinct modulo each \(\pi_j\), since \(N(u-u')\le4\cdot29=116\). Both seed masks are likewise injective. This follows from their coordinate lists or by subtracting the same opposite point and using the bound for \(U\).

In each residue field put the two seed masks, allowing common nonzero multipliers and arbitrary translations of either mask. Under the Chinese remainder bijection the difference mask for the full product has exactly \(52^r\) words. For each word, select independently a local pair that realizes its coordinate difference. Both resulting product words belong to the full masks. Thus **any actual Gaussian representatives** realizing the two complete codes generate at least \(52^r\) distinct difference vectors.

There are \(16^r\) words on each side. With the same local translations on the two colors, they are disjoint because no nonzero member of \(U\) vanishes in any chosen residue field. Taking one smallest-modulus Gaussian representative of each word puts all points in a disk of radius \(|M_r|/\sqrt2\). More generally assume the point sets occupy a common disk of radius \(R_r\) with
\[
 4R_r^2\le P^{1+o(1)}.
\]
This covers sectors or other restricted regions at this scale whenever the required words occur. No equidistribution assumption about the point sets is used.

For \(s>0\), the number \(r_2(s)\) of Gaussian vectors of norm \(s\) is at most \(4\tau(s)\). Indeed Gaussian unique factorization gives at most \(a+1\) allocations for a split prime of rational exponent \(a\), one allocation for each admissible inert or ramified exponent, and four units. For \(s=0\) there is one vector.

A short upper-divisor estimate suffices. For \(s\le X\), set \(Y=\log X/(\log\log X)^3\). The contribution of all primes \(p\le Y\) to \(\log\tau(s)\) is at most \(Y\log(1+\log X/\log2)=o(\log X/\log\log X)\). For \(p>Y\), use \(a+1\le2^a\) and \(\sum_{p>Y}a_p\le\log X/\log Y\). It follows uniformly that
\[
 \max_{1\le s\le X}\tau(s)\le
 \exp\!\left((\log2+o(1))\frac{\log X}{\log\log X}\right).
\]
If the \(p_j\) are the successive primes \(1\bmod4\) above 116, the prime number theorem in that progression gives \(p_j\sim2j\log j\), hence \(\log P=(1+o(1))r\log r\). Applying the divisor bound with the common upper bound \(X=P^{1+o(1)}\) gives \(r_2(s)\le2^{r+o(r)}\) throughout the actual difference disk. Dividing the number of actual difference vectors by this maximum proves
\[
 k_r\ge \frac{52^r}{2^{r+o(r)}}=26^{r-o(r)}.
\]
In particular the complete palette already grows faster than the number \(16^r\) of points per side. Any prime sequence satisfying \(\log P\le(c+o(1))r\log r\) yields the corresponding denominator \(2^{cr+o(r)}\).

### Correlations and missing residue words

Take any two correlated subcodes of the local seed products, each of size \(n\). Assume the actual point sets realize those \(n\) distinct residue words on each side. The full-code residue-difference multiplicity function is a coordinate product of the seed functions \(m\), up to residue permutations. Its squared sum is \(1904^r\). Restricting to the subcodes can only decrease each multiplicity. If the realized residue differences have support of size \(T\), Cauchy–Schwarz therefore gives
\[
 n^4\le T\,1904^r.
\]
Each different residue vector requires a different actual difference vector. Within the same primorial-scale disk,
\[
 \frac{k_r}{n}\ge \frac{n^3}{1904^r\,2^{r+o(r)}}. \tag{3}
\]
Consequently the ratio grows exponentially whenever
\[
 \liminf_{r\to\infty} n^{1/r}>(2\cdot1904)^{1/3}\approx15.61585.
\]
This includes arbitrary subexponential-density losses from the full \(16^r\) code. For more than one actual point per codeword (3) uses the number of distinct realized words. No assertion for the total point count follows without controlling that multiplicity.

For a finite two-prime instance, the program uses \(\pi_1=11+4i\) and \(\pi_2=10+7i\) of norms 137 and 149. It lifts all codewords to the centered fundamental square of \(M_2=82+117i\) by exact modular inverses and nearest rounding. This gives 256 disjoint points per color. The 65,536 pairs produce 2,704 distinct residue difference words, 7,446 actual difference vectors, and 1,689 squared distances. The actual largest squared distance is 25,477. This calculation tests the proposed scaling operation on all pairs.

## 4. Remaining construction question

The seed combines a small number of norm values with a relatively large complete vector palette. Small radices force those vectors to fill a disk. Independent reductions at sufficiently large split primes preserve the vectors as distinct residue choices, while the primorial radius limits how many can share an actual norm. For smaller correlated subcodes the energy threshold (3) leaves an unresolved range. A different local seed with a smaller vector-to-point ratio, repeated representatives per residue, or a different scale also requires a separate argument. A congruence mask by itself gives an upper bound for the actual palette only after the complete set of cross norms and its physical size range have been controlled.

The Landau asymptotic and its arithmetic-progression context are stated in Ofir Gorodetsky, *Sums of two squares are strongly biased towards quadratic residues*, §1, https://arxiv.org/pdf/2111.12662 . The fixed-modulus prime number theorem used above follows, for example, from the explicit error estimates of Bennett, Martin, O'Bryant and Rechnitzer, *Explicit bounds for primes in arithmetic progressions*, Theorem 1.1 and its stated companion estimates, https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf . The arguments about Gaussian residue words and actual difference vectors are elementary derivations. The program and full JSON supply the finite arithmetic checks. No Lean verification is claimed for this note.
