# Uniform in phases: direction entropy via modular two-hit certificates

This is a written proof, not Lean or official stock acceptance. Unlike TwoHitSiteCompression.md, the randomness is in the choice of directions, not in their phases. Every independently chosen integer start is permitted, with no common-window assumption. The unrestricted all-direction problem is not resolved.

## Finite theorem

Let P,k,b,G be positive integers with k>=2 and 2(k-1)<P. Let S be a pool of N distinct integer directions in (P,2P], and choose D uniformly from its G-subsets (G<=N). Set Q=4P(k-1)+1. Define J to be the maximum, over 1<=z<=2P(k-1), of the number of d in S for which z=a*d with 1<=a<k. In particular J=1 for prime directions: two distinct primes >P would have product >P^2>2P(k-1). For arbitrary directions J<=k-1, and J<=max_{z<=2P(k-1)} tau(z).

For 1<=a<=k set
    f=a/(bk)+2(1-a/k)^k+a(1-a/k)^(k-1),
    t_g=floor(fg).
Suppose f<=1 and G<=Q. With probability at least 1-sum_{g=g0}^G B_g, every subset E of D and every independently placed k-term integer progression per d in E has union U satisfying |E|<=b|U|. Here
    g0=max(bk+1, floor(b^2*k*(k-1)/J)+1),
    B_g=binom(Q,t_g)*binom(J*binom(t_g,2),g)*(G)_g/(N)_g,
where falling factorials are used and binom(x,y)=0 when y>x. The pool can be empty only in the trivial G=0 case, omitted. If J=0 the assertion is vacuous for nonempty S, since a direction witnesses itself. For b=1 this gives simultaneous Hall matching for every choice of placements.

Proof: suppose E has g rows and its union has s<g/b. Since a row contains k distinct sites, g>bk. Every unordered pair of distinct integer sites occurs in at most J rows: its positive difference must be a*d with 1<=a<k. Consequently g*k*(k-1)<=J*s*(s-1)<J*g^2/b^2, giving the second lower bound on g.

Independently sample every site of U with probability a/k. Augment the sample by enough sites of each row to ensure at least two hits in that row. The additions may overlap, so the resulting size is at most the initial size plus sum of max(0,2-H_d) over rows. The expected upper bound is s*a/k + g*(2(1-a/k)^k+a(1-a/k)^(k-1)) < fg. Thus there exists a set T of at most t_g sites with two hits per row. This is the earlier two-hit compression, with density parameter b retained.

Reduce T modulo Q, losing no more than its cardinality. The two hits in a given row differ by a positive integer <=2P(k-1)=(Q-1)/2, so their residues are distinct and the smaller circular separation of the unordered residue pair equals the original difference. Therefore every direction in E belongs to the candidate set L(Tbar) obtained by testing every unordered pair of residues for the allowed factorizations of its smaller circular separation. The number of candidates is at most J*binom(|Tbar|,2). Pad Tbar to t_g distinct residues if necessary (t_g<=G<=Q); the candidate set only grows. This reduction is valid even for starts of arbitrarily large magnitude and for disconnected configurations. It does not assert that the original progression unions lift from the smaller modulus.

There are binom(Q,t_g) possible padded sets and at most binom(J*binom(t_g,2),g) choices of E in each candidate set. For a fixed g-subset E of the pool, the probability E is contained in D is exactly (G)_g/(N)_g. Union bound proves the theorem. The same finite statement is a deterministic exclusion criterion: it suffices that no t_g-subset of Z/QZ has >=g candidate directions in D for any g>=g0.

## Asymptotic consequence

For 0<f<=1 put
    B=(eQ/(fG))^f * e*J*f^2*G^2/(2N).
The exact sum is at most sum_{g>=g0} B^g, hence <=B^g0/(1-B) if B<1. Indeed binom(Q,t_g)<=(eQ/(fg))^(fg) because x log(eQ/x) increases up to Q; binom(J*binom(t_g,2),g)<=(e J f^2 g/2)^g; and (G)_g/(N)_g<=(G/N)^g. The resulting per-row factor increases with g as g^(1-f), so is bounded by its value at G. Terms with t_g<2 vanish.

Take a prime pool S=(P,2P] or the entire integer pool in that band; respectively N asymp P/log P or N=P. Write G=floor(P^theta), with fixed 0<theta<1 (for primes G<=N eventually).

* If theta<1/2, take b=1 and sufficiently large fixed k, choosing a near log k so that f tends to 0 as k increases. J<=k-1 is constant, Q=O_k(P), and B=P^{2theta-1+(1-theta)f+o(1)}. Choose f<(1-2theta)/(2(1-theta)). Then failure is at most P^{-c_theta*g0} for large P. Increasing the fixed k gives any prescribed inverse-power failure bound, because g0>=k+1 (and >=k(k-1)+1 for primes). Thus almost every sparse direction family of size P^theta has simultaneous matching at CONSTANT length, uniformly for all starts.
* At theta=1/2, k=ceil((log P)^2), b=1 and a=ceil(2 log k) give B=o(1). In fact f=O(log log P/(log P)^2), (eQ/(fG))^f=1+o(1), and even the elementary J<=k-1 gives J f^2 G^2/N=O((log log P)^2/log P). This supplies a polylogarithmic-length boundary result without using the divisor estimate.
* If k=ceil(P^eta), b=1 and 0<eta<1, choose a=ceil(2 log k), eventually a<k. Then f=O(log k/k), with f>=a/k; the factor (eQ/(fG))^f=P^{o(1)} when G>=1. The divisor bound J=P^{o(1)} for general directions, or J=1 for primes, gives B<=P^{2theta-1-2eta+o(1)}. For every eta>max(0,theta-1/2), eta<1, the failure probability tends to zero; if g0>G the failure is zero already. For prime pools the resulting length exponent is strictly below theta/3 for 1/2<=theta<3/4 (choose eta between theta-1/2 and theta/3). In particular this is a polynomial improvement over the generic cube-root-in-family-size scale for those random sparse families, not over the unrestricted all-direction exponent.
* More generally if b=ceil(P^beta), beta>=0, k=ceil(P^eta), eta>0, eta<1, take a=ceil(2 log(bk)). Then f=O(log(bk)/(bk)), and the same argument yields B<=P^{2theta-1-2(beta+eta)+o(1)}. Thus beta+eta>theta-1/2 suffices for typical direction families to satisfy the expansion factor b for all phases. The fixed-parameter gap-lifting theorem in ../../kakeya/FiniteModulus.md transfers this statement to sufficiently large cyclic moduli for the selected directions; it does not imply the uniform modular child for every D.

The probability estimate concerns random directions, and is simultaneous over all integer starts of every chosen row. No random-phase hypothesis is used. For b=1, every interval of 2Pk consecutive integers contains at least k multiples of every direction in the band, so the same result gives width 2Pk for those direction families, uniformly in the offset. No claim is made for D equal to the full pool. At full density the displayed exponent requirement does not beat the established cube-root bound. Covering the full pool by good sparse subfamilies does not solve Hall because their chosen representatives can overlap. The deterministic candidate-set exclusion condition is a possible target for structured or pseudorandom direction sets, but no proof for arbitrary dense direction sets is supplied.

The only asymptotic external inputs are standard prime counting in a dyadic band and the elementary divisor estimate tau(z)=z^{o(1)}. Finite arithmetic audits test compression, circular decoding and the counting bound, not the analytic asymptotics or Lean.
