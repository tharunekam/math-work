# Affine-motion polynomial rigidity and actual primitive CRT masks

Target: Erdos661.erdos_661. Research only; the balanced root remains open.

## 1. A rigidity theorem for generic independently affine motions

Let A,B be disjoint finite sets in R², each of size n. Give each point a velocity; assume only that the B velocities have affine form w(b)=Mb+c, with M a real 2x2 matrix. A velocities v(a) may be arbitrary. At time t the cross squared distance is the polynomial
f_ab(t)=|b-a|² + 2t (b-a)·(w(b)-v(a)) + t²|w(b)-v(a)|².
Let L be the number of distinct *polynomials*, and K(t) the actual number of values at time t. For all but finitely many real t, K(t)=L (each pair of distinct polynomials has at most two common-value times). Coincident moving points can only occur at finitely many times, since the original configuration is disjoint and all trajectories are affine.

**Theorem.** Either L≥ceil(n/4), or there are real α,β and a vector c such that every point in both colors moves by the *same* direct similarity generator M=αI+βJ, J(x,y)=(-y,x), velocity Mp+c. In the latter case all polynomials are the original squared distances multiplied by the same scalar polynomial (1+αt)²+β²t². Except at its zero, there is no change of normalized palette.

Proof: fix a pin a. If n>4L, one class of the polynomial map b↦f_ab contains at least five distinct b. The constant coefficient restricts them to a circle of radius r>0 about a. Write h=b-a, d=Ma+c-v(a). The linear coefficient/2 is hᵀMh+h·d. On h=r(cos θ,sin θ) this is
r²(tr M)/2 + r²(M11-M22)cos(2θ)/2 + r²(M12+M21)sin(2θ)/2 + r d1 cos θ + r d2 sin θ.
Subtract the observed common coefficient. A nonzero trigonometric polynomial of degree ≤2 has at most four zeros on the circle: substitute z=e^{iθ} and multiply by z² to get an ordinary polynomial of degree ≤4. Five distinct zeros therefore force all nonconstant coefficients to vanish. Hence M11=M22, M12=-M21, and d=0. The argument applies to each pin since L is global. Thus M is the asserted generator and v(a)=Ma+c for every a. The identity for the scalar polynomial follows by expanding, or from h·Jh=0 and |Jh|=|h|. This proof uses only the constant and linear coefficients; it requires neither a common lattice nor an invertible M.

In particular, for generic t all independent non-similarity affine families have K(t)≥n/4. This is not a lower bound on arbitrary configurations at special times.

## 2. A quantitative exceptional-time theorem

For any family of L distinct real polynomials of degree ≤2, let K(t) denote the number of distinct values. For every integer 1≤k<L,
  #{t in R: K(t)≤k} ≤ floor(2k(L-1)/(L-k)).
Indeed, if m_i are the sizes of the equal-value classes at t, their sum is L and C(t)=sum binom(m_i,2)≥(L²/K(t)-L)/2≥L(L-k)/(2k) by Cauchy-Schwarz. Each unordered pair of distinct polynomials collides at at most two real times. Thus sum over all exceptional times of C(t)≤2 binom(L,2)=L(L-1). Combining gives the assertion, including repeated roots counted only once. For k≤L/2, at most 4k exceptional times can give such a palette. This is an actual scalar-value theorem, not a bound on a modular residue envelope. It does not preclude one specially chosen time per n.

## 3. Genuine complete-cover integer masks for independent affine shears

Take A from {(x,y): x≥0,y≤0}, containing (0,0); B from {(u,v): u≥0,v≥1}, containing (0,1),(1,1). The two velocities are (0,x) and (u+v,v-1). At positive t,
 A(t)=(x,y+tx), B(t)=(u+t(u+v),v+t(v-1)).
Both affine maps are invertible for t>0: their determinants are 1 and (1+t)². For t larger than the maximum A x-coordinate, the colors are disjoint because every B x-coordinate is at least t. All cross velocity differences are nonzero (their first coordinate has magnitude u+v≥1).

Each polynomial f=(X+tU)²+(Y+tV)² has a root mod any split prime p larger than the absolute velocity coordinates: factor f=(X+tU+i(Y+tV))(X+tU-i(Y+tV)), i²=-1 mod p. At least one slope is nonzero since p is odd and (U,V) is not zero mod p. Assign a distinct such prime to every distinct polynomial in every separated block. Choose t in the corresponding root classes by CRT. Extra primes may be assigned redundantly to any polynomial. Every actual cross norm, including all mixed pairs, is covered in each block. Blocks can be made arbitrarily widely separated. For fixed finite L and arbitrarily large finite union of split primes, each sufficiently large block can be filled with redundant assignments, so the weighted sum of log(p)/p can grow without bound by the prime number theorem in arithmetic progressions. This last mass assertion is about possible CRT assignments, not a physical height bound.

Primitive control is unconditional: the two anchor edges have squared norms P=t²+1 and Q=(2t+1)²+1. Q-4P=4t-2, and 16P-(4t-2)(4t+2)=20. Thus every common divisor divides 20. Choosing t≡0 mod 10 makes P coprime to 20, so the full spectrum is primitive. Exclude 2,5 from assigned primes; CRT permits this extra congruence. Arbitrarily large positive CRT solutions have K=L, because the finitely many polynomial collision times and overlaps can be avoided. The theorem in §1 applies to B's nonscalar symmetric part; these generic affine masks cannot prove the asymptotic root.

## 4. Exact experiments and limits

Thirty scopes, n=4,6,8,12,16, two triangular seed orders, one to three separated blocks. Each block starts at least twice the preceding last prime. For each scope 128 deterministic CRT root selections were compared; the smallest positive representative was chosen. All 30 actual masks primitive and disjoint, 3096 mixed pairs, 6192 assigned-prime divisibility checks. Each actual distance equals its polynomial evaluation. Complete coordinate data are encoded by the base masks and exact decimal t; no floating arithmetic is used for the actual spectra. Max-coordinate-to-period ratios in ppm are recorded exactly rounded down, not asserted to vanish asymptotically. All actual palettes equal L and none improves compact grids. The experiment uses the maximum coordinate, not Euclidean disk radius.

Independent same-worker audit of readback data: recompute actual distances by dot-product expansion; block primes by a sieve, test gcd with entire block products rather than the assigned edge prime. Reconstruct polynomials from evaluations at -1,0,1, enumerate every integer collision time by solving polynomial differences, count collision pairs and compare the bound in §2. All integer roots use a checked perfect-square condition on small safe-integer discriminants. Factor actual exception palettes to test the necessary condition that each norm has at least two distinct split primes; this is not sufficient for two disjoint covers. See independent-audit.json for exact counts. No independent human reviewer or Lean compilation of the five elementary identities yet. The 496-declaration candidate is still separately queued; these files are not an official root submission.

## 5. Review of mathematical edge cases

Second derivation of the four-zero step: substitute x=r(1-s²)/(1+s²), y=2rs/(1+s²) in hᵀMh+h·d=constant. Multiplication by (1+s²)² gives a polynomial of degree ≤4. If the omitted point (-r,0) is a solution then its degree-four coefficient vanishes and there are at most three other roots unless the polynomial is zero. Thus five distinct points again force an identity, and testing the antipodal axis and diagonal points forces d=0, equal diagonals and opposite off-diagonals of M. This also handles M=0, reflections, and rank-deficient matrices. The radius is nonzero because A,B are disjoint at t=0. At a singular common similarity time all points can collapse, which is excluded from the root. In the collision count, integer exceptions are a subset of real exceptions, so the exact integer audit cannot prove sharpness over all real parameters. No claim of historical novelty or general optimality.
