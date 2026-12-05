# Four-term arithmetic progressions of marked signed triples

Written research theorem. At White's scalar density threshold the separated
linear Fourier profile theorem implies Gowers U^3 uniformity for the
macroscopic markings of proper signed triples. This gives a joint law at
four locations sampled along an arithmetic progression. The averages range
over both the starting point and the common difference. The argument gives
a necessary condition for attaining the scalar threshold. Establishing a
strict density saving requires a further obstruction.

## Statement

Let A_j be integer B3 sets in [1,N_j], with N_j tending to infinity,
m_j=|A_j| and m_j^3/N_j tending to lambda in (0,infinity). Write
nu_j=m_j^(-1) sum_{a in A_j} delta_a on Z, and suppose its image under a/N_j
converges weakly to a probability mu on [0,1]. Assume I_2(mu)<infinity and

  nu_j-hat(theta_j) -> 0 whenever N_j ||theta_j||_{R/Z} -> infinity.     (1)

At the scalar threshold lambda=2/c_* these hypotheses follow from
RESEARCH_SEPARATED_FOURIER_PROFILES.md. The same proof below applies to any
sequence satisfying the stated hypotheses. We use e(t)=exp(2 pi i t).
Finite or real measure transforms use a sum or integral with no cardinality
factor. Signs of the Fourier exponent do not affect the estimates.

For continuous complex coordinate weights f,g,k on [0,1] of modulus at most
one, define the bounded marking

  M_j(t) = (1/2) sum_{a+b-c=t; a,b,c in A_j pairwise distinct}
                       f(a/N_j) g(b/N_j) k(c/N_j).

The two positive orderings are both included. B3 signed uniqueness implies
|M_j|<=1. Write h for the density of the convolution of f mu, g mu, and the
reflection of k mu (reflection has no complex conjugation here). Its absolute
value is bounded by h_0, the density for three unit weights. Indeed, weak
convergence and signed uniqueness give lambda h_0<=2 almost everywhere:
the three-coordinate equality events contribute O(m^2) mass before division
by m^3, and the remaining signed values have multiplicity at most two.
For C_j(t)=[t/N_j,(t+1)/N_j) define

  H_j(t) = (m_j^3/2) integral_{C_j(t)} h(x) dx .

Then M_j-H_j tends to zero in the interval U^3 norm on, for example, the
integer interval [-3N_j,3N_j]. Here H_j is a lattice function with uniformly
bounded values since m_j^3/N_j -> lambda. Both functions are extended by
zero outside their support. The same result holds for finite linear
combinations of products of coordinate weights and, by uniform approximation,
for any fixed continuous three-label marking. The positively unordered
interpretation averages the two orderings of the positive labels.

## Comparison with two-step nilsequences

Suppress j and write N=N_j,m=m_j. The approximation estimates below are
uniform over all tests in each fixed complexity class; their frequencies and
orbits may vary with N. Reflect a coordinate measure when the sign of its
slot is negative. For a continuous weight f let nu_f assign mass f(a/N)/m
to a. Then (1) holds for nu_f too by uniform approximation of f by a finite
sum of characters of the real coordinate a/N. Its transform at theta=z/N
converges to the transform of f mu at z, locally uniformly in z. Also
mu-hat(z) tends to zero at infinity: it is uniformly continuous, since mu is
compactly supported, and belongs to L^4 by the energy hypothesis. The same
follows for (f mu)-hat by the finite-character approximation.

Let rho_delta be a real, nonnegative smooth probability kernel supported on
[-delta,delta], obtained by dilation of a fixed kernel. Replace one factor
nu_f by the lattice cell masses of (f mu)*rho_delta. For this difference nu
one has

  limsup_j sup_{theta in R/Z} |nu-hat(theta)| <= e_f(delta),             (2)
  e_f(delta)=sup_z |(f mu)-hat(z)(1-rho_delta-hat(z))| -> 0.

In verifying (2), bounded N theta (with theta in [-1/2,1/2]) gives the
ordinary continuum Fourier limit. When N|theta| tends to infinity the
original factor tends to zero by (1). The transform of the cell masses of
a fixed compactly supported L^1 density tends to zero uniformly in the same
regime. For a smooth compactly supported density this follows by summation by
parts, giving O(1/(N||theta||)); L^1 approximation proves the general
case. Every subsequence has one of these two types of further subsequences.
The final limit in (2) uses the real-line decay of (f mu)-hat.

The other two slots, original or already replaced by their smoothed versions,
have total variation dominated by the corresponding positive probability
measures (use the unit weights with the same smoothing). Let P_N be the
convolution of these two dominating probabilities, with the signs of their
slots. For fixed delta, its macroscopic limit Q has a density q with

  ||q||_2 <= sqrt(I_2(mu)).

Indeed the two underlying factors are mu or a reflection, possibly convolved
with a probability. Plancherel gives the same L^2 bound for the unsmoothed
convolution with either sign. The transform of P_N is uniformly close, on
R/Z, to that of the lattice cell masses Q_N(t)=integral_{C_j(t)}q. For
bounded N theta both transforms have the same limit. The factorwise bound
(1), or the L^1 cell-mass estimate for a smoothed partner, controls unbounded
N theta; Q_N also satisfies the L^1 cell-mass estimate.

We first consider a test psi on the integers, |psi|<=1, having the following
uniform property: for every eta>0, for every c,d in the coordinate range,
the function D_{c,d}(s)=psi(s+c) conjugate(psi(s+d)) can be approximated to
sup error eta on the relevant interval by a finite sum of ordinary characters
e(theta s) with total absolute coefficient sum bounded solely in terms of eta
and the test class. For these functions, the Fourier comparison just proved
gives

  sup_{c,d} |sum_s (P_N(s)-Q_N(s)) D_{c,d}(s)| -> 0                    (3)

at fixed delta, uniformly over that test class. First take N to infinity at
fixed eta, then take eta to zero. No approximation of P_N in total variation
is involved.

In the correlation with psi(a+b-c), consider the telescoping term where the
third variable being replaced has signed difference-measure nu as in (2).
Reflections let this variable be written additively. Cauchy-Schwarz with the
two dominating partner probabilities bounds the squared absolute correlation
by sum_s P_N(s)|sum_c nu(c)psi(s+c)|^2. Expand the square and apply (3);
||nu||_TV<=2, so P_N may be replaced by Q_N with error o(1). For C>0
clip q at C. Since q is a probability density with the uniform L^2 bound,
the discarded mass is <=I_2(mu)/C and contributes at most 4I_2(mu)/C.
The remaining cell weights are at most C/N. On the required range of s,

  (1/N) sum_s |sum_c nu(c)psi(s+c)|^2 <= C_0 sup_theta |nu-hat(theta)|^2.

To verify this, embed all the bounded-length coordinate intervals in a
cyclic interval of length O(N), for example 100N when delta<1. Set psi to
zero away from the part actually evaluated and use finite Parseval on the
whole cyclic group. Its squared l^2 norm is O(N). The embedding preserves
all the required s+c values and evaluations of the transform of nu are
ordinary circle frequencies. In particular C_0 is absolute. The limsup of
the squared correlation is therefore at most

  4I_2(mu)/C + C_0 C e_f(delta)^2.

There are three such telescoping terms. First choose C large, then let delta
decrease to zero. After replacing all three coordinates, the finite
convolution of the three smooth cell-mass factors differs by o(1) in l^1
from the cell masses of their continuum convolution at fixed delta. This is
the usual Riemann sum estimate for compactly supported smooth densities.
That continuum triple convolution tends in L^1 to h as delta decreases,
because it convolves h with three approximate identities. The contribution
of degenerate coordinate triples to the original average is at most 3/m.
Multiplying by the bounded factor m^3/(2N), we have proved

  (1/N) sum_t (M_j(t)-H_j(t)) psi(t) -> 0                               (4)

for every test class with the stated uniform derivative approximation.

## Why the inverse-theorem tests qualify

The inverse theorem for the interval U^3 norm detects a bounded function by
a bounded-complexity two-step linear nilsequence. Its linear formulation is
GI(2) as stated in Green, Tao and Ziegler, Annals of Mathematics 176 (2012),
1231-1372, Conjecture 1.2 and the discussion of the earlier known cases, and
their Appendix C compares the polynomial and linear formulations.
https://annals.math.princeton.edu/wp-content/uploads/annals-v176-n2-p11-p.pdf
A modern finite-group inverse theorem is Jamneshan and Tao, Discrete Analysis
(2023), Theorem 1.10. https://arxiv.org/abs/2112.13759

For completeness, here are the uniformity details on a fixed connected
two-step nilmanifold G/Gamma. The inverse theorem uses finitely many
nilmanifolds at each prescribed norm threshold and equibounded Lipschitz
observables. The initial point of F(g^n x Gamma) can be absorbed into F and
the translation g by choosing x in a fixed compact set of representatives.
The resulting translates of F stay equicontinuous. On the compact central
torus G_2/(G_2 intersect Gamma), Fejer smoothing in the vertical action
uniformly approximates these observables by a fixed finite linear combination
of vertical-frequency components. Treat one such component F at a time,
using linearity of (4). Thus F(zy)=chi(z)F(y) for central z in G_2.

Write g^h=u_h gamma_h with u_h in a fixed compact set of representatives.
Since [G,G] is central, u_h^(-1)g u_h=g z_h with z_h central in G_2.
For psi(n)=F(g^n Gamma), direct multiplication gives

  psi(n+h) conjugate(psi(n))
    = chi(z_h)^n H_h(g^n Gamma),
  H_h(y)=F(u_h y) conjugate(F(y)).

H_h is invariant under the vertical torus and descends to the horizontal
torus G/(G_2 Gamma). This family of functions on the horizontal torus is
equicontinuous and uniformly bounded, because u_h ranges in a fixed compact
set and F ranges in a uniformly Lipschitz family. Finite trigonometric
approximations therefore have uniform coefficient bounds at every fixed
sup error. Translation along g^n on the horizontal torus makes these
ordinary linear characters in n, with the prefactor chi(z_h)^n adding a
single frequency. Further translation from n to s+d does not change their
coefficient norms. This proves the derivative property. A sum of
vertical-frequency components need not have this property termwise after
squaring; linearity allows each component to be handled *before* squaring.

Consequently (4) applies to all the test sequences supplied by GI(2), and
the claimed interval U^3 convergence follows by its contrapositive. The
argument works on any fixed O(N) interval containing the supports and having
length comparable to N.

## Four locations and their labels

For four fixed markings M_{j,l}, l=0,1,2,3, with corresponding densities
h_l, the uniformly bounded interval generalized von Neumann inequality and
a telescoping replacement give

  lim (1/N_j^2) sum_{x,d in Z} product_{l=0}^3 M_{j,l}(x+l d)
      = integral_{R^2} product_{l=0}^3 [(lambda/2) h_l(u+l v)] du dv.

One may use the usual three applications of Cauchy-Schwarz in a prime
cyclic group of order comparable to and larger than the support diameter by
a fixed sufficiently large factor. Lift the signed common difference using
the first two locations; the subsequent locations in a bounded interval make
wraparound impossible at this size. The U^3 norm of the zero extension is
equivalent up to a fixed factor to the interval norm. The model Riemann sum
limit first holds for continuous compactly supported densities. L^1
approximation and the uniform L^infty bounds extend it to h_l above, since
each location participates in O(N_j) progressions. Fixed interval windows
at each location can also be inserted by bounded smooth approximation with
O(epsilon N) boundary error. With all four locations restricted to the full
core at saturation, unit markings have limiting density one there, and the
same formula for general markings gives the conditional law of their labels.
Repeated underlying labels across different locations are permitted in the
finite count. Fixed continuous markings do not resolve equality of individual
labels as m_j increases.

This four-location conclusion does not specify the correlation for a
prescribed fixed common difference. It is compatible with the independent
macroscopic conditional marking model and by itself leaves the density
coefficient open.
