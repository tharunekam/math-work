# Coupling a B3 Fourier coefficient to its doubled frequency

Worker: w34 / Erdos241.erdos_241. Date: 2026-12-04.
Status: exact finite conditional reduction and rigorously justified interval localization, with a separate exploratory numerical example. Written mathematics, not a new Lean-checked theorem. No unconditional density improvement or solution to the interval asymptotic is claimed.

## 1. Finite odd abelian groups

Let A be a B3 set in an odd-order finite abelian group G of order M, with m=|A|>=2, and lambda=m^3/M. B3 uses multisets of three members, including repetitions. Let F(xi)=sum_{a in A} conjugate(xi(a)), Q=|F|^2, and use normalized averaging over all characters. Define

T  = average Q(xi)^2 Q(2xi),
T' = average Q(xi) Q(2xi)^2.

Here 2xi is the squared character. T counts ordered a+b+2c=d+e+2f, and T' counts 2a+2b+c=2d+2e+f, all labels in A. Neither equation is directly covered by B3: each side uses four summands counted with multiplicity.

Write D=A-A, r_D(d)=#{(a,b):a-b=d}, and R4(t)=#{(a,b,c,d):a+b-c-d=t}. Standard exact B3 consequences are r_D(0)=m, r_D(d)=1 on D excluding zero, R4(0)=2m^2-m, and R4(t)<=2m off D.

Also D intersect 2D={0}, since a-b=2c-2d gives a+d+d=b+c+c, forcing c=d by equality of the two triples' multiplicities. Thus

T = sum_d r_D(d) R4(2d) <= 4m^3-3m^2.                   (1)

For T', use R4 of the set 2A; doubling is an automorphism in this section, hence 2A is again B3 and (2A)-(2A)=2D. Each nonzero d in D is off 2D, giving

T' = sum_d r_D(d) R4_{2A}(d) <= 4m^3-3m^2.              (2)

The exact doubled cross second moment is average Q(xi)Q(2xi)=m^2: its solutions satisfy a-b=2(c-d), forcing a=b and c=d. The ordinary moments of orders 1, 2, 3 of Q are respectively m, 2m^2-m, 6m^3-9m^2+4m. The last equality counts the three possible multiplicity patterns of a triple.

## 2. The finite Gram certificate

Set X=Q(xi)/m, Y=Q(2xi)/m. Write <f>_* = M^{-1} sum_{xi nonprincipal} f(xi), without renormalizing the nonprincipal set. Doubling preserves this measure. Define

p = 1-lambda/m^2,
q = 2-(1+lambda)/m,
r = 1-lambda/m,
s = 6-lambda-9/m+4/m^2,
u = T/m^3-lambda,
v = T'/m^3-lambda.

Here p=<X>_*=<Y>_*, q=<X^2>_*=<Y^2>_*, r=<XY>_*, s=<X^3>_*=<Y^3>_*, u=<X^2Y>_*, v=<XY^2>_*. The powers of m in the principal correction are essential: X(0)=Y(0)=m, not 1.

The two exact matrices

[p q r]      [p q r]
[q s u]  ,   [q s v]
[r u v]      [r v u]

are positive semidefinite. They are Grams of (1,X,Y) with weight X, and (1,Y,X) with weight Y, under the nonprincipal measure. Since M>=m^2 by the injectivity of 2a-b on A^2, p=1-m/M>0. Their Schur complements give the exact inequalities

(u-qr/p)^2 <= (s-q^2/p)(v-r^2/p),                       (3)
(v-qr/p)^2 <= (s-q^2/p)(u-r^2/p).                       (4)

All right factors are nonnegative. No spectral phase or independence assumption is used.

## 3. Conditional leading improvements, and what is missing

Consider a sequence as above with m->infinity. We may pass to a convergent subsequence lambda->L; the signed-triple counting bound gives L<=2. Equations (1)-(2) bound the two mixed moments, so pass also to a subsequence along which u,v converge to U,V. Put x=2-L>=0. The limiting constraints include

(U-2)^2 <= x(V-1),
(V-2)^2 <= x(U-1),
U,V <= 2+x.                                              (5)

Suppose additionally that limsup T/m^3 <= 4-eta with 0<eta<=1. Then U<=2+x-eta. If x>=eta the conclusion below is immediate. Otherwise eta-x<=2-U, and (5) gives

(eta-x)^2 <= x(1+x),  hence  x >= eta^2/(1+2eta).

Consequently one fixed saving in one mixed direction implies

limsup m^3/M <= 2-eta^2/(1+2eta).                        (6)

The same holds with T and T' exchanged. If both directions admit the same saving, then V<=2+x-eta and instead

(eta-x)^2 <= x(1+x-eta), hence x >= eta^2/(1+eta),

so

limsup m^3/M <= 2-eta^2/(1+eta).                         (7)

More generally one may insert different savings directly into (5). These are conditional improvements in odd finite groups, not the target interval theorem. We have not proved either mixed-energy saving in general.

At L=2 exactly, (5) forces U=V=2, hence T/m^3 and T'/m^3 both tend to 4. In words: an asymptotically saturated finite B3 packing would also have to asymptotically saturate both off-difference mixed-energy bounds. The ordinary scalar three-moment condition alone does not expose these two simultaneous requirements.

The limiting moment relaxation is feasible right at this endpoint. For instance on the unit circle with Lebesgue probability, set X(t)=2 * 1_{[1/4,3/4]}(t) and Y(t)=X(2t mod 1). Then X,Y are even under t->-t, each has law half delta_0 plus half delta_2, and they are independent as a pair. This follows by dividing into eight equal intervals (equivalently the indicators compare successive binary digits). Thus E X=1, E X^2=2, E XY=1, E X^3=4, and E X^2Y=E XY^2=2. This is a real doubling-dynamics witness for the scalar moments only. It is not the squared Fourier transform of a B3 indicator and does not satisfy all its convolution and sparsity identities. It is not a finite counterexample to a better density theorem.

## 4. What changes for integer intervals

Let A_j be B3 subsets of [1,N_j], N_j->infinity, m_j=|A_j| and m_j^3/N_j->lambda>0. Work on the frequency circle with Lebesgue probability, F_j(theta)=sum_{a in A_j} exp(2 pi i a theta), and X=|F_j(theta)|^2/m_j, Y=|F_j(2theta)|^2/m_j. Both weighted Grams above remain PSD on every common measurable frequency domain. There is NO principal atom of mass 1/M; replacing the central arc by such an atom would be incorrect.

Let the even/odd spatial measures m_j^{-1} sum_{a in A_j, a of parity i} delta_{a/N_j} converge weakly to mu_i. Put mu=mu_0+mu_1 and sigma=mu_0-mu_1. Use the real-line transforms and H=|hat(mu)|^2, S=|hat(sigma)|^2. Around theta=0, F_j(z/N_j)/m_j tends to hat(mu)(-z). Around theta=1/2, F_j(1/2+z/N_j)/m_j tends to hat(sigma)(-z). Around BOTH centers the doubled argument F_j(2theta)/m_j tends to hat(mu)(-2z).

Remove the two symmetric arcs |theta|<=R/N_j and |theta-1/2|<=R/N_j. Take j->infinity at fixed R, then R->infinity. Each removed moment of total degree at most two is O_R(m_j^2/N_j)=o(1). For degree three, its limit is obtained by integrating the following real-frequency densities over R, multiplied by lambda:

X^3 : H(z)^3 + S(z)^3,
Y^3 : 2 H(2z)^3,
X^2Y: (H(z)^2+S(z)^2) H(2z),
XY^2: (H(z)+S(z)) H(2z)^2.                              (8)

At fixed R, weak convergence and boundedness give the compact-integral limits by dominated convergence. Letting R increase uses monotone convergence; the full unremoved moments are uniformly bounded as in (1)-(2) for the integer counts (for T', only even nonzero d contribute). Thus the displayed integrals are finite. Choose a subsequence along which the two full mixed moments divided by m_j^3 have limits. Then the residual Gram still has p=1,q=2,r=1, but its X^3 and Y^3 entries need not agree, and their removed amounts are the profile-dependent expressions in (8), not lambda.

In the parity-balanced spatial case mu_0=mu_1=mu/2, the S terms vanish, and 2 integral H(2z)^3 dz = integral H(z)^3 dz. Writing

I3 = integral H^3,
K = integral H(z)^2 H(2z) dz,
J = integral H(z) H(2z)^2 dz,

and writing t,t' for full limiting mixed energies divided by m_j^3, the resulting inequalities are

(t-lambda K-2)^2  <= (2-lambda I3)(t'-lambda J-1),
(t'-lambda J-2)^2 <= (2-lambda I3)(t-lambda K-1).         (9)

The positivity factors on the right are also required. Formula (9) is a genuine joint interval constraint, but it has NOT yielded an improved unconditional B3 density bound.

For integer A of span H_A>0 the earlier span bound gives R4(2d)<=2m/(1+|d|/H_A) for nonzero d in D. It therefore saves a positive fraction of the mixed T upper bound when many differences are macroscopic. For T', terms with odd d vanish identically, and for nonzero even d the relevant R4 is R4_A(d/2). These savings do not automatically imply (6) or (7), because the residuals in (9) differ from the finite-group residuals.

As an illustrative diagnostic only: for the arcsine spatial profile on [0,1], parity-balanced, using 8192 mass bins and a zero-padded length-65536 FFT gave I2 approx .574738, I3 approx .449726, K approx .311962, J approx .257112. At lambda=2/I2 approx 3.47985, the exact-quantile R4 envelope evaluated numerically admits upper mixed caps about t<=3.33327 and t'<=2.90939. Substituting THESE UPPER VALUES as candidate feasible moments (not as actual moments of B3 sets) in (9) leaves positive determinant slacks about .38006 and .54256. This neither certifies quadrature nor proves anything about the true autoconvolution optimizer; it illustrates why a finite-group gain cannot simply be copied to intervals.

For an exact rational feasibility certificate with uniform spatial profile, rather than numerical quadrature, see the companion note RESEARCH_UNIFORM_TWO_FREQUENCY_WITNESS.md. That certificate is a witness to the stated relaxation, not an arithmetic construction.

## 5. Open combinatorial input and limits

For the first mixed inequality, the missing finite group estimate is an average bound strictly below the maximum on the dilated difference shifts:

sum_{d in (A-A) excluding 0} R4(2d) <= (2-eta)m^3 + o(m^3)

for some absolute eta>0. Each nonzero difference has a unique oriented pair, so no multiplicity has been hidden here. The reverse mixed estimate concerns halved difference shifts in odd groups. The existing integer-only real-label deficit correction, the sparse single-shift examples, the ordinary sixth energy, and the continuum Fourier contraction do not by themselves supply these statements.

Exact finite probes on prime-field moment curves, and on several finite Bose-Chowla sets, have mixed T/m^3 below 3 and increasing toward 3 in the sampled ranges, but no universal bound or limiting theorem follows from such samples. (The Bose-Chowla examples with odd field order have even ambient order; they serve only as data for T, not as instances of all the odd-group hypotheses.)

This note advances a conditional finite-group question and records the correct interval formulation. The root coefficient-one asymptotic remains open.
