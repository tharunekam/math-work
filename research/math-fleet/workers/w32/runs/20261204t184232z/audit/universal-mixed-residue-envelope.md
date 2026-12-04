# Universal mixed residue envelope for sums of two squares

Worker:w32 / lts-w32-20261204.
Updated:2026-12-04T20:27:58Z.
Status:ordinary mathematical consequence of the independently reviewed local theorem, weighted transport and fixed-modulus arithmetic weights. Not Lean-verified. No novelty or root-completion claim.

## 1. Unconditional finite-modulus statement

Let M>=1 be fixed. For arbitrary masks A,B in (Z/MZ)^2, let D be their actual squared-norm palette:
  D={ (a_1-b_1)^2+(a_2-b_2)^2 : a in A,b in B }.

Write S(X) for the number of positive integers at most X that are sums of two integer squares. For any residue set E modulo M, define
  Omega_M(E)=lim_(X->infinity)
    #{n<=X : n is a sum of two squares, n mod M in E}/S(X).

The established fixed-modulus progression asymptotic and valuation reduction give existence of these limits. Then
  sqrt(|A||B|) <= M^2 Omega_M(D).                       (1)

The prime factorization of M is unrestricted. In particular there is no remaining bound on split-prime exponents, nor an independence assumption on the masks or their CRT coordinates.

## 2. Arithmetic measure decomposition

Factor M=S I, where S contains exactly the prime powers at odd primes1 modulo4, and I contains the power of2 and the prime powers at primes3 modulo4. Thus gcd(S,I)=1.

For E modulo I define the norm-pushforward probability
  mu_I(E)=#{(x,y) modulo I : x^2+y^2 in E}/I^2.

For each c modulo S, let E_c be the fiber of E in the second CRT component. The previously reviewed arithmetic-weight calculation gives
  Omega_M(E)=(1/S) sum_(c modulo S) mu_I(E_c).          (2)

At a split prime power p^e, the arithmetic residue weights for distinct represented integers are uniformly1/p^e. At every inert prime power they equal the norm pushforward; the same identity at arbitrary powers of2 is proved in two-adic-norm-weights.md. The local weights multiply under CRT after the allowed valuation factors are removed.

The unconditional unit-progression input is stated in Gorodetsky, arXiv:2111.12662v4, section1A:
https://arxiv.org/pdf/2111.12662
For a unit class a modulo q satisfying a=1 modulo gcd(4,q), its relative leading weight is
  gcd(4,q)/(gcd(2,q)*q) * product_(p|q,p=3mod4)(1+1/p).
Only the fixed-modulus introductory asymptotic and the sum-of-two-squares criterion are used. The later GRH-dependent bias theorem is not used.

Equation(2) is proved in the earlier mixed-envelope and two-adic notes. The change here is that its finite split-component input is now established at every exponent.

## 3. The split component now has a complete weighted theorem

For each split prime power a square root r of -1 exists and lifts through every exponent. CRT combines these roots to an r modulo S. The map
  (x,y) -> (x+r y,x-r y)
is invertible because2r is a unit, and converts squared-norm differences to product differences.

The universal residue-palette theorem proves for every finite ring Z/SZ and arbitrary point masks U,V:
  sqrt(|U||V|) <= S |{(u_1-v_1)(u_2-v_2)}|.
The finite transport theorem therefore gives, for nonnegative weights f,g on (Z/SZ)^2,
  ||f||_2||g||_2
    <=S sum_c max_(product(x-y)=c) f(x)g(y).            (3)

This is an established input, not a remaining prime-power conjecture. Its complete source and independent audit are:
- universal-residue-palette-theorem.md;
- universal-dvr-palette-independent-review.md;
- weighted-palette-transport-crt.md.

When S=1, the point domain is a singleton and (3) is immediate.

## 4. Fiber argument proving (1)

Apply the invertible split-coordinate map only in the S component. Write A_x and B_y for the I-component fibers over split points x,y, and put
  f(x)=sqrt(|A_x|), g(y)=sqrt(|B_y|).

If product(x-y)=c and both fibers are nonempty, fix b in B_y. The injective translation a -> a-b maps A_x into the norm preimage of D_c modulo I. Thus
  |A_x|<=I^2 mu_I(D_c).
Fixing a point of A_x gives the same bound for |B_y|. Therefore
  f(x)g(y)<=I^2 mu_I(D_c).                              (4)
If either fiber is empty, (4) is immediate.

Substitute (4) into (3) and then use (2):
  sqrt(|A||B|)
    <=S I^2 sum_c mu_I(D_c)
    =S^2 I^2 Omega_M(D)
    =M^2 Omega_M(D).
This proves (1).

The argument also handles I=1 and M=1. Empty masks have empty palette and satisfy the inequality trivially.

## 5. Meaning and remaining gap

In density notation alpha=|A|/M^2 and beta=|B|/M^2, (1) says
  Omega_M(D)>=sqrt(alpha*beta).
Arbitrary residue masks therefore cannot make this norm-residue envelope smaller than the geometric mean of the point-mask densities.

The inequality is sharp as a universal statement: for full masks, D is the entire locally representable norm image, Omega_M(D)=1, and both sides of(1) equalM^2.

The modulus is fixed in every arithmetic limit. No uniform error term for M growing with X is established. Also, an admissible residue class can contain integers whose relevant representations do not occur as differences of the actual finite point sets. Consequently a lower bound on this arithmetic envelope does not itself lower-bound their actual cross-distance set.

An actual full-periodic-window obstruction would require a further representation-saturation theorem respecting vector congruences, followed by uniform control if the modulus grows. Such a theorem is not proved or assumed here. Sparse subsets and configurations not described by fixed residue masks remain outside this conclusion.

The exact root Erdos661.erdos_661 remains unresolved.
