# Irreducibility and common divisors in the 937 decimal quotient progressions

Take an admissible cofactor $F\le 10^8$, with its ordered prime/exponent decimal code $C$. The earlier complete enumeration gives 937 progressions
$$
Q_i(t)=\frac{A_i10^{h_i t}+1}{D_i},\qquad A_i=C_i10^{\ell_i+1},\quad D_i=F_i-10,\quad t\ge0.
$$
Their original table is `../../all-families-100m.csv`, Git object 4b54126c1e8145c4ae98537b7be181a131533a9b. Here the family property ensures integer quotients. Primality of a quotient would provide an actual fixed point when the final prime exceeds the preceding primes.

## An Eisenstein prime for every family

Each of the 937 rows admits a prime $p\nmid10$ with $C=pb$ and $p\nmid b$. The certificate records a concrete $p,b$ for every row. It uses 363 different witnessing primes, of which the largest is 7,931,731. There are 936 distinct codes. For the registered R1, $C=74=37\cdot 2$. For the registered R2, $C=3573=397\cdot 9$. The third two-prime family uses $C=37$.

Consequently $X^d+C10^L$ is Eisenstein at $p$ for every $d\ge1$ and $L\ge0$. Its reciprocal $C10^LX^d+1$ is irreducible over the rationals. Multiplying the equation by a rational unit or replacing the exponent index by an arbitrary arithmetic progression preserves this conclusion. Specializing $X=10$ gives integers, whose compositeness can still be proved by modular or Fermat certificates.

For the norm proof, let $\alpha^d=-1/(C10^L)$. If an irreducible factor has degree $e$, then $N(\alpha)^d=(-1/(C10^L))^e$. The valuation gives $d\,v_p(N(\alpha))=-e$, hence $d\mid e$. Since $1\le e\le d$, the factor has the whole degree. The companion Lean source expresses this argument for an arbitrary degree, including the two registered coefficients.

## Uniform bounds for every pair of quotient sequences

For a positive rational number $C$, record the signed vector
$$
V(C)=(v_2(C)-v_5(C),\; (v_p(C))_{p\ne2,5}).
$$
The kernel of $V$ consists exactly of integral powers of ten, and every recorded vector has an outside component equal to one. If $C_i^a/C_j^b$ is a power of ten for positive $a,b$, then $aV(C_i)=bV(C_j)$. At a component equal to one in each vector we separately obtain $a\mid b$ and $b\mid a$. Hence $a=b$, and $C_i/C_j$ is a power of ten. Stripping trailing decimal zeros leaves 936 distinct values. The unique repeated value is 3,873,311. The two factorizations are $3^8\,7331$ and $3^8\,7^3\,31$. Their periods are 7,667,902 and 69,763,102 respectively, so they do not have equal polynomial degrees.

For $g=\gcd(h_i,h_j)$, put $e=h_j/g$ and $f=h_i/g$. Then
$$
\gcd(Q_i(t),Q_j(t))\;\mid\;\left|(-1)^fA_i^e-(-1)^eA_j^f\right|.
$$
Indeed, a common divisor is coprime to ten. Raise the two numerator congruences to $e,f$, eliminate the common power $10^{t h_i h_j/g}$, and cancel it. The displayed integer is nonzero for **every one of the 438,516 pairs**. Distinct valuation vectors give nonvanishing independently of the initial lengths. The single identical vector gives nonvanishing because its two periods differ. The Python replay checks every scaled-vector inequality directly without expanding the enormous powers.

Every pair of original sequences therefore has a finite, parameter-independent set of possible common prime factors. In particular, for any desired $k\ge1$ one can choose a common arithmetic progression on which **all 937 quotients simultaneously have at least $k$ distinct private prime factors each**. Start outside all primes dividing the product of the finitely many displayed nonzero integers. On any arithmetic progression a given quotient acquires a prime outside any fixed finite set $S$. To prove this, fix one term and retain its valuations at $S\setminus\{2,5\}$ by keeping its numerator congruent modulo the corresponding $p^{v_p(D_iQ_i)+1}$. A common multiple of the multiplicative orders of ten preserves these congruences. Two and five never divide the quotient. The remaining progression is unbounded, whereas a positive integer supported only at $S$ with these fixed valuations is bounded. Once a fresh prime divides one term, refine the progression to preserve numerator divisibility modulo $D_i p$. This is possible because that modulus is coprime to ten. Repeat finitely many times, excluding already collected primes. Since the common-divisor bounds are avoided, every retained prime divides its assigned quotient throughout the final progression and divides no other quotient there.

The duplicated decimal code gives another explicit exclusion when the two different progressions are compared at the **same digit length**. Their length congruences intersect exactly at $L=257187555685967+267468314676002s$, $s\ge0$. The two denominators 48,098,681 and 69,763,103 are coprime. The common numerator $10C10^L+1$ is divisible by their product and exceeds it. Each quotient consequently has the other denominator as an explicit proper divisor on every one of those lengths.

Run `node certify.mjs` and `python3 verify.py` in this directory. The first reconstructs every original decimal code before selecting a prime. The second independently sieves all possible witnessing primes and checks all pairwise valuations and the digit-length Chinese remainder calculation.

## Explicit simultaneous progression

The archived construction gives four different private primes for each of the 937 original families. It uses safe primes $p=2q+1$, with $q$ prime, and chooses an even common parameter $t$. The nonidentity square $100$ generates the order-$q$ subgroup of the multiplicative group modulo $p$. A discrete logarithm therefore solves the chosen family's numerator congruence for $t/2$ modulo $q$. Each proposed residue is checked against all 937 numerators. The accepted safe primes have different $q$, so the Chinese remainder theorem preserves all previously assigned divisibilities.

The result contains 3,748 distinct primes at most 952,859, a first parameter with 19,769 digits, and a period with 19,770 digits. The independent verifier checks 3,511,876 original family/prime comparisons, the full period congruences, and 7,496 original numerator congruences modulo $D_i p$ at the first two progression parameters. All quotients exceed their assigned primes because the first recorded width is at least 136 digits. Run `node verify-private.mjs` for the explicit progression or `node build-private.mjs` to reconstruct it.
