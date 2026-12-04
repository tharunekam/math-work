# Independent review: powers of two and prime-power one-full-fiber interpolation

Reviewer: w32 / pr_audit.
Review date: 2026-12-04.
Verdict: both arguments below are correct as ordinary mathematical proofs within their stated scopes. This is not a Lean checker receipt, an upstream root-proof claim, or a novelty claim.
Reviewed two-adic source: math-work blob e24233b1436829c64eae5c6093db7416d0da1b7a.
Reviewed interpolation source: claim_audit's complete primitive-kernel formula and general p>=5 residual-energy case split, supplied directly to the reviewer on 2026-12-04. This review supersedes the restricted five-power review in blob a7e8dfbef25c892aedcbf629c5a0dddd4f7b48bc.

## A. Powers of two: accepted without a mathematical correction

Let N=2^e, R_e(a)=#{(x,y) modulo N: x^2+y^2=a}, and mu_e=R_e/N^2.

The source's four-root induction is valid, including its first step e=3. The roots x and x+2^(e-1) modulo 2^e give opposite square lifts modulo 2^(e+1), because their square difference is 2^e times an odd integer. Each successful root class has two lifts with the same square. Thus every odd residue 1 modulo 8 has exactly four roots for all e>=3.

For odd a modulo 2^e, e>=3, one coordinate is odd and the other is even. Exactly 2^(e-2) even coordinates have the required class modulo 4; each permits four odd roots. The two coordinate orientations are disjoint, yielding R_e(a)=2^(e+1) for a=1 modulo 4, and zero otherwise. The e=2 computation gives eight solutions at a=1 and no odd solutions at a=3.

For even a, the map T(u,v)=(u-v,u+v) has kernel size two and image exactly the same-parity pairs. These are exactly the pairs with even norm. Since Q(T(u,v))=2Q(u,v), and a solution modulo 2^(e-1) has four coordinatewise lifts, the exact preimage count is
  2 R_e(a)=4 R_(e-1)(a/2).
Consequently mu_e(a)=mu_(e-1)(a/2)/2. This includes e=1 with the one-point modulus-one ring. No inverse of two is being used.

The resulting probabilities are:
- e=0: one class of weight one;
- e=1: two classes of weight one half;
- e>=2: zero and 2^(e-1) each have weight 2^(-e);
- if v_2(a)<=e-2 and its odd part is 1 modulo 4, its weight is 2^(1-e);
- all other classes have weight zero.

As a consistency calculation, valuation v<=e-2 contributes 2^(-v-1) total mass. Summing these and the two terminal classes gives one.

### Arithmetic identification and CRT

The primary analytic input was independently read in Gorodetsky, arXiv:2111.12662v4, section 1A, equation following the Landau asymptotic:
https://arxiv.org/pdf/2111.12662v4

For a unit class a modulo q with a=1 modulo gcd(4,q), its relative leading weight among distinct represented integers is
  gcd(4,q)/(gcd(2,q)*q) * product_(ell|q, ell=3 mod 4)(1+1/ell).
This is the unconditional fixed-modulus progression asymptotic, not the paper's later GRH-dependent bias theorem.

For q=2^r this is precisely 2^(1-r) when r>=2, and 1/2 at r=1. Multiplication or division by 2 preserves representability. Dividing a nonzero residue of valuation v by 2^v contributes the Landau scaling factor 2^(-v); the zero class contributes 2^(-e). The source's arithmetic weights therefore equal the norm pushforward exactly.

The mixed CRT conclusion also checks out. Removed odd factors that preserve representability consist of split primes and even powers of inert primes, so are 1 modulo 4. They do not alter the admissibility of the remaining odd 2-adic unit class. The displayed unit progression formula factors over coprime prime powers, giving the product of local measures after valuation reduction.

Thus arbitrary powers of two may be included in the norm-pushforward component I of the already reviewed mixed envelope. For each split color d, fixing an opposite point gives
  max(|A_x|,|B_y|)<=I^2 mu_I(D_d),
and hence the required geometric-mean bound. Applying W_S yields
  sqrt(|A||B|)<=S I^2 sum_d mu_I(D_d)
              =(SI)^2 Omega_(SI)(D).
The conclusion is conditional on the split-component product theorem. The current proven split scope remains the separately established scope, not every split prime power. All arithmetic limits keep the modulus fixed.

## B. At most one full last-lift fiber over every p-power, p>=5: accepted

Let p>=5 be prime, M=p^e with e>=2, and q=M/p. Suppose D has exactly one full fiber F=r+q Z_M. Every other nonempty q-residue fiber D_i has size s_i in {1,...,p-1}; put R=sum_i s_i, so |D|=p+R.

The previously reviewed interpolation criterion is:
  P(z)=sum_t alpha_t exp(2 pi i t z/M), P|D=1
  implies sqrt(|A||B|)<=M sum_t |alpha_t| gcd(t,M).
It follows from the exact operator norm M gcd(t,M) for the product-phase matrix and Cauchy-Schwarz.

### B1. Interpolation and exact normalization

For a unit j modulo q, take
  P_0(z)=cos(2 pi j(z-r)/q).
Its two frequencies are +pj and -pj modulo M. Each has gcd p with M, so its weighted Fourier cost is p. It equals one on F.

Let K_M be the average of primitive additive characters. It is one at zero, -1/(p-1) at nonzero multiples of q, and zero elsewhere. For the coarse class c_i of D_i, put
  a_i=1-cos(2 pi j(c_i-r)/q).
The correction
  sum_i sum_(d in D_i) [(p-1) a_i/(p-s_i)] K_M(z-d)
vanishes on F and other coarse classes, and has value a_i on D_i. Thus P=P_0+correction is one on D.

Let phi=phi(M). For primitive correction coefficients beta_t, character orthogonality gives
  sum_t |beta_t|^2 = E_j/phi,
  E_j=sum_i w(s_i) a_i^2,
  w(s)=(p-1)s/(p-s).
Indeed, each Gram block has diagonal one and off-diagonal -1/(p-1). Its quadratic form on a constant coefficient is s_i(p-s_i)/(p-1) times that coefficient squared. Cauchy-Schwarz gives primitive coefficient l1 norm <=sqrt(E_j), with no extra factor M or phi.

For a nonzero coarse difference delta,
  average_(j unit modulo q) (1-cos(2 pi j delta/q))^2
    =(3/2)(1-K_q(delta)) <= C_p,
  C_p=3p/[2(p-1)].
The equality uses that multiplication by two permutes the units. Since q is a positive power of p, K_q(delta) is zero or -1/(p-1). Therefore
  average_j E_j <= C_p S, where S=sum_i w(s_i).

A chosen partial class can instead be aligned. Write delta=p^v u, invert u modulo q/p^v, and lift that inverse to a unit j modulo q. Its resulting angle is 2 pi / ord(delta), with ord(delta)>=p>=5, so a_i<=1. This does not require inversion of a nonunit.

### B2. Complete residual-energy case split

We prove E_j<=R^2 for at least one unit j.

1. R=0: P_0 alone has weighted cost p, so no correction is needed.

2. There is one partial fiber. Here 1<=R<=p-1. Align it to obtain
     E_j<=w(R)<=R^2,
   because (R-1)(p-R-1)>=0.

3. There are at least two partial fibers and t=max_i s_i<=p-2. Then
     S<=R(p-1)/(p-t),  R>=t+1.
   The identity
     (t+1)(p-t)-2(p-1)=(t-1)(p-t-2)>=0
   shows R(p-t)>=2(p-1)>=3p/2. Consequently
     average E_j<=3pR/[2(p-t)]<=R^2.

4. t=p-1 and 2R>=3p. Since w(s)<= (p-1)s,
     average E_j<=C_p(p-1)R=(3p/2)R<=R^2.

5. t=p-1 and 2R<3p. There is a unique size-(p-1) partial fiber: two would already contribute 2(p-1)>=3p/2. Since case 2 was treated, put
     u=R-(p-1)>=1.
   Integrality and oddness of p give u<=(p+1)/2. Align the heavy fiber; its contribution is at most (p-1)^2. Every other residual is at most two, and every remaining fiber size is at most u, so
     S_rest<=u(p-1)/(p-u),
     E_j<=(p-1)^2+4u(p-1)/(p-u)
         <=(p-1)^2+8u
         <=(p-1+u)^2=R^2.
   The middle step uses p-u>=(p-1)/2. The final step follows from 2(p-1)+u>=9, hence >=8.

This exhausts all nonnegative integer R. The weighted Fourier cost of P is at most p+sqrt(E_j)<=p+R=|D|. Thus
  |A||B|<=M^2 |D|^2
whenever the actual product-distance palette has exactly one full last-lift fiber.

Together with the previously reviewed no-full-fiber interpolation theorem, the result holds when there are at most one such full fiber, for every prime p>=5 and every e>=2. In particular all palettes with |D|<2p are covered. The field case e=1 is already covered separately.

### Scope and verification

This argument supersedes the five-power-specific residual table. It does not cover arbitrary palettes with several full last-lift fibers. It does not prove the universal higher-prime-power inequality or any conclusion about actual Euclidean cross-distance cardinalities.

The review is a complete ordinary-mathematical normalization and case-split check. No Lean source or checker execution is claimed.
