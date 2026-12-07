# Generic rotated-grain direction obstruction

2026-12-07. W57 generation 2. Written proof, not Lean checked. This concerns contact **directions**, not the sites themselves, and does not assume their angles are algebraic.

## Theorem

Fix a positive integer r and choose R to be either the Gaussian integer ring Z[i] or the Eisenstein integer ring Z[omega], omega = exp(2 pi i/3). There is a finite upper bound on the diameter of every original triangle-free global optimizer whose diameter-spanning contact component has all unit steps among the units of R rotated by at most r complex scalars u_j of modulus one, subject to this independence hypothesis:

    1, Re(conj(u_i) u_j), Im(conj(u_i) u_j) (i<j)

are linearly independent over Q for the Gaussian case. In the Eisenstein case replace each imaginary part by sqrt(3) times that imaginary part. The rotations may vary with the optimizer; the bound is uniform over them. There is no condition on sites outside that component. The number r may be an upper bound rather than an exact count (apply the argument to the actual number of rotations).

## Shell counting lemma

Let L>=1 be an integer. A vector obtained by at most L such steps can be expressed as w=sum_j u_j z_j, with z_j in R and sum_j |z_j| <= L. Choose one such representation for each distinct vector. Its squared norm is

    |w|^2 = N + 2 sum_(i<j) Re(conj(u_i) u_j C_ij),
    N = sum_j |z_j|^2, C_ij = conj(z_i) z_j.

Here N is an integer. In the Gaussian case C_ij=a+ib with integers a,b. In the Eisenstein case C_ij=a+b i sqrt(3) with rational a,b (denominator at most 2). Thus independence forces all representations on any one physical squared-distance shell to have identical N and identical C_ij. This follows by subtracting the two displayed formulas and comparing the rational coefficients; the sign on the imaginary part is immaterial.

For a nonzero shell, if all C_ij vanish then exactly one z_j is nonzero. Its norm is N<=L^2. There are at most 6 r tau(N) tuples: in either ring, the number of elements of any prescribed positive norm m is at most 6 tau(m). To see this by unique factorization, an inert rational prime contributes at most one choice of exponent, a ramified prime also at most one, and a split prime p with p^e || m at most e+1 choices between its two conjugate factors; there are at most six units. Both rings are Euclidean for the norm.

Otherwise fix a pair i<j with C_ij nonzero and put M=|C_ij|^2, a positive integer at most L^4. Since |z_i|^2 divides M, the number of choices of z_i is at most

    sum_(a|M) 6 tau(a) <= 6 tau(M)^2.

Once z_i is fixed all the other z_k are determined, using conj(z_i) z_k=C_ik for k>i and conj(z_i) z_k=conj(C_ki) for k<i. Counting all tuples can only overcount the distinct physical vectors; no label consistency is required. Hence any nonzero shell has cardinality at most 6r tau(N) in the first case or 6 tau(M)^2 in the second.

For every epsilon>0 the elementary uniform divisor bound tau(m)<=A_epsilon m^epsilon follows by writing m as a product of prime powers: (e+1)<=2^e<=p^(epsilon e) for p>=2^(1/epsilon), and sup_e (e+1)/p^(epsilon e) is finite for each of the finitely many smaller primes. Therefore the shell count is O_(r,epsilon)(L^(8 epsilon)) in both cases.

## Apply to the original optimizer

Use W57.ChordCount.exists_connected_core_with_many_diameters, native receipt exterior-4d4d51c, as recorded in DIAMETER-COUNT.md. The original triangle-free optimizer with n>=3 has a connected subset of its original critical unit component containing k>=D unordered diameter chords. Its 2k oriented diameter vectors are distinct: if two ordered pairs with identical vector v have distinct starts separated by h, their crossed squared lengths sum to 2D^2+2|h|^2, a contradiction.

Each diameter vector has a walk of length at most n-1 in the original unit graph. The elementary area bound n<=(2D+1)^2 follows by placing disjoint open radius-1/2 disks around the original sites within a radius D+1/2 disk centered at one site. Thus for D>=1 take L=n-1<=9D^2. With epsilon=1/32, the shell lemma gives

    2D <= 2k <= C_r L^(1/4) <= sqrt(3) C_r sqrt(D).

In particular D<=3 C_r^2/4. This is a finite bound depending only on r, not on the rotation angles. It also gives a finite cardinality bound. Thus sufficiently large optimizers within the stated direction class have an exact original unit triangle.

## Scope and further implication

For fixed r, the independence condition is generic in the measure-theoretic sense: a nonzero rational relation would be a nonzero trigonometric polynomial in the angles (the constant and distinct Fourier frequencies e_j-e_i have independent coefficients), with zero set of measure zero; take the countable union over rational relations. This does NOT show that optimizers are generic. The theorem says that any sufficiently large triangle-free optimum represented by a bounded number of such rotated direction grains must satisfy a nontrivial rational relation among these relative rotation entries. This applies even to transcendental angles, unlike the bounded-height field argument. Exceptional algebraic or transcendental angle dependencies remain possible. Neither the representation by boundedly many grains nor their independence follows from true optimality alone. The arithmetic shell lemma and the already verified original diameter count are independent inputs. No unrestricted root proof or native verification of this new lemma is claimed.
