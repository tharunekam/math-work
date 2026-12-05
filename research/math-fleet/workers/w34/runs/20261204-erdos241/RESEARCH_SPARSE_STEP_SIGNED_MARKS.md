# Three marked locations at differences of actual B3 labels

Assume the separated linear Fourier profile and limiting spatial hypotheses
of RESEARCH_FOUR_POINT_SIGNED_MARKS.md, and use that note's proper markings
M_l and cell-average models H_l for l=0,1,2. These hypotheses hold at
White's scalar threshold along each spatially convergent subsequence.

For a common difference d define

    C_M(d) = (1/N) sum_x M_0(x) M_1(x+d) M_2(x+2d).

Define C_H similarly. If a,b are drawn independently and uniformly from A,
then

    E_{a,b} |C_M(a-b)-C_H(a-b)|^2 -> 0 .                               (1)

Every nonzero difference of a B3 set has a unique ordered representation,
and the diagonal has probability 1/m. Thus (1) applies to all but o(m^2)
of the actual nonzero differences at any fixed accuracy. This goes beyond
averages over ambient integer steps because there are only O(m^2)=o(N)
steps in A-A. The result also allows any fixed nonzero integer multiple of
a-b, or more generally an integer linear combination of two independent
labels with two fixed nonzero coefficients. The averaging of the starting
point x is over the integer lattice in the displayed definition.

## Uniform estimates for difference steps

Embed the fixed O(N) support intervals into a prime cyclic group of order
P between C N and 2 C N for a sufficiently large fixed C. Coefficient
dilations below are fixed, so choose C large enough for all the linear
forms actually used, including the original lifted progression, without
wraparound. Bertrand's postulate supplies such primes for large N.
A factor P/N between averages of x and normalized sums is bounded. The
interval U^3 estimate for M_l-H_l is equivalent up to a fixed factor to its
U^3 norm on the group after zero extension.

Write tau for the probability on the embedded labels A, and D for the law of
two independent copies subtracted. Then D-hat(k)=|tau-hat(k)|^2 with the
Fourier transform of a probability taken as an unnormalized sum. By the
separated linear Fourier hypothesis, for every eta>0 there is a fixed K_0
such that for all sufficiently large N,

    sup_{K_0<|k|<=P/2} |tau-hat(k)| < eta .

Otherwise a diagonal choice of escaping indices produces a sequence with
N||k/P|| tending to infinity and a nonvanishing transform. For K large
relative to K_0 and 1/eta, convolve D with the probability Fejer kernel on
this finite cyclic group whose multiplier is (1-|k|/(K+1))_+. Denote the
result by D'. The kernel is |sum_{j=0}^K e(jx/P)|^2/((K+1)P) and has mass
one for K+1<P. Then ||D-hat-D'-hat||_infinity<=2 eta for all sufficiently
large N. The density P D'(s) relative to normalized counting has at most
2K+1 Fourier coefficients of magnitude <=1. If h is drawn from D, its
fixed nonzero multiple c h has transform D-hat(c k). The corresponding
dilated D' gives the same supremum comparison and Fourier coefficient
budget, since P is prime and eventually does not divide c.

For bounded g on the prime cyclic group put Delta_t g(x)=g(x+t) conjugate(g(x)).
For independent h,k with laws D_1,D_2, where D_i is any one of the fixed
nonzero dilations of D, consider

    B(g)=E_{h,k} E_x Delta_h Delta_k g(x).

Replacing either law by its corresponding smoothed D'_i costs at most
2 eta ||g||_infinity^4 in this expression. For each fixed k, the inner
expression as a function of h is the autocorrelation of Delta_k g. Its
Fourier coefficients are nonnegative powers |Fourier(Delta_k g)|^2 and
sum to E_x |Delta_k g|^2. The same reasoning applies with h,k exchanged,
and the other (smoothed or original) law is a probability. Expand the two
smoothed densities in their bounded trigonometric polynomials. A weight
e((r h+s k)/P) on the parallelogram equals the product of linear character
factors on its vertices, since h=(x+h)-x and k=(x+k)-x. The
Gowers-Cauchy-Schwarz inequality therefore bounds each such normalized
parallelogram average in absolute value by ||g||_{U^2}^4: multiplication by
a linear character preserves the U^2 norm. Consequently

    |B(g)| <= 4 eta ||g||_infinity^4 + (2K+1)^2 ||g||_{U^2}^4.          (2)

## Applying the box estimate to the three locations

Telescope the difference in (1), and consider one term
T(d)=E_x product_l f_l(x+l d), with f_i=M_i-H_i for a distinguished index i
and the other f_l original or model factors. All are uniformly bounded;
rescale by a fixed constant so their absolute values are at most one.
Expansion of the squared average gives

    E_{a,b}|T(a-b)|^2
      = E_u E_{a,b,x} product_l (Delta_u f_l)(x+l(a-b)),

where u is uniform on the whole cyclic group. Fix u and write g_l=Delta_u f_l.
Let j,k be the two indices other than i. Shifting the uniform x by
-j a+k b turns the j term into a function of x and b, the k term into a
function of x and a, and the i term into

    g_i(x+(i-j)a+(k-i)b).

For fixed x this is a bilinear average over the independent probability
spaces for a and b, with two bounded factors depending on only one input
each. Applying Cauchy-Schwarz once in each input bounds its fourth power by
the rectangular average of the four copies of this last function with
a,a' and b,b' chosen independently. Apply Jensen when averaging over x.
Translate x by the first corner of the rectangle, using its uniformity, to
obtain (2) for g_i, with directions (i-j)(a'-a) and (k-i)(b'-b).
Complex conjugations give the usual parallelogram orientation. Applying
Jensen again to average the fourth-power bound over u gives, up to constants
from the initial rescaling,

    E_{a,b}|T(a-b)|^2
       <= [4 eta + (2K+1)^2 E_u ||Delta_u f_i||_{U^2}^4]^(1/4)
        = [4 eta + (2K+1)^2 ||f_i||_{U^3}^8]^(1/4).

The U^3 norm tends to zero at fixed K by the four-location theorem.
Let eta decrease to zero, and sum the three telescoping estimates. This
proves (1). For d=c_1 a+c_2 b with two fixed nonzero coefficients, use the
shift -j c_1 a-k c_2 b. The two rectangle directions are again nonzero
fixed dilations of independent difference laws.

## Identification of the continuum model

Write h_l for the continuum signed density of mark l and q_l=(lambda/2)h_l.
Then C_H(d) converges uniformly for bounded d/N to

    integral_R q_0(u) q_1(u+d/N) q_2(u+2d/N) du .

For continuous compactly supported q_l the uniform Riemann sum estimate
holds on this bounded parameter range. For a general bounded q_l, approximate
in L^1 by smooth functions with a common L^infty bound. At each fixed d the
error replacing a factor in the normalized lattice sum is at most a fixed
constant times its cell-average L^1 error, uniformly in d since x ranges
freely. The continuum approximation has the same uniform error bound.
The slight variation in m^3/N is harmless. This yields the displayed
model and permits bounded additional tests of the two sampled step labels.
Macroscopic position windows are allowed by the same approximation.

The proof uses no control of C_M(d) on each individual step. It also does
not replace a freely averaged starting x by a further sparse label. That
change can force algebraically prescribed signed representations among the
sampled labels.
