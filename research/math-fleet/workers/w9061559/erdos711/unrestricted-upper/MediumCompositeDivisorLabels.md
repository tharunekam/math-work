# Medium composite divisor labels: polynomial savings, beyond prime labels

2026-12-07. Written mathematics; finite exact arithmetic checks only. No Lean or official verdict and no priority claim.

## Statement

Fix 0 < a <= b < 1/3. In a dyadic direction band X/2 < d <= X, mark each row by any divisor q(d) of d in [c X^a, X^b], with fixed c>0. No squarefree, prime, or coprimality restriction is imposed. The starting phase modulo q(d) belongs to an allowed set R_q of at most B residues; B>=1 may depend on X.

For every epsilon>0, a sufficient row length for matching independently placed integer progressions in this band is

    C_(a,b,c,epsilon) X^epsilon max(
        B, B^(1/3) X^((2-a)/6), B^(2/7) X^((2+b)/7)) .       (1)

In particular if B=X^o(1), the exponent is max(1/3-a/6,(2+b)/7)<1/3. Genuine multiples have B=1. With B<=X^gamma, a polynomial gain remains whenever gamma<a/2 and b+2gamma<1/3. The local statement has no restriction on signs or magnitude of starts. A global independent-placement result follows below for B=1 or a fixed polynomial phase bound in each band. The unrestricted arbitrary-phase problem is not proved.

## 1. Local proof in a common window

First suppose the union of m distinct rows of even length L>=4 is in an interval of XL integer slots, and its size is <=m. All estimates are uniform in the window offset and the phases.

We use the elementary midpoint and complementary-divisor inequalities of UniformFourThirds.md, sections 2--5 (same branch). In its notation A=m^(-1) sum sigma_-1(d), the pair multiplicity second moment is <=33mL^2 A; the unmarked high-site energy is O(m^2 + sum_{e,f in D} B(e,f)), with B(e,f)<=sigma_-1(e) tau(gcd(e,f)). In particular for each eta>0, by the elementary divisor bound tau(t)=O_eta(t^eta), after adjusting eta,

    L^3 <<_eta X^eta m .                                      (2)

This uses only arbitrary-phase rows, not the marked hypothesis. We may assume L > X^b and L > C_eta B X^eta; otherwise (1) holds immediately, since b<(2+b)/7. By (2) we have L <<_eta X^(1/3+eta); choose eta small enough that q*2L <= X for all marks and sufficiently large X (the finitely many small X are absorbed in constants).

At a site u put Z(u)=#{q in the mark range: u mod q in R_q}. This is a count of eligible labels, one per modulus at any site. For a row of step e, any single class modulo q appears at most 1+L gcd(e,q)/q times, whether or not the class intersects the row. The identity gcd(e,q)=sum_{h|e,h|q} phi(h) gives, for Y=floor(X^b),

    sum_{q<=Y} gcd(e,q)/q
      = sum_{h|e,h<=Y} (phi(h)/h) sum_{j<=Y/h} 1/j
      <= tau(e)(1+log Y).

Consequently the sum of Z(u) over the mL actual row-site incidences is <= B m (Y+L max_e tau(e)(1+log Y)) <<_eta B m L X^eta. This is a per-row bound, rather than a density-dependent prime-label moment, and works for arbitrary composite q including prime powers.

Choose an absolute large K and retain sites V of degree >=L/K. At most mL/K incidences are outside V. Markov's inequality leaves all but a small absolute fraction of incidences with Z(u)<= C_eta B X^eta. At every such high site, partition its h incident rows by the designated modulus q; the residue for each is necessarily u mod q. Classes of size < h/(2 Z(u)) contain fewer than h/2 rows in total. Thus a positive fraction of all mL incidences has >= c_eta L/(B X^eta) other rows with the same designated q, since we assumed L sufficiently larger than B X^eta.

For each such (e,u), choose w on e with the same index parity, w!=u, and x=(u+w)/2. As in UniformFourThirds.md, removing triples with x or w low costs at most 2mL^2/K. Removing triples with actual pair multiplicity r(u,w)>C A costs at most 33mL^2/C. Fix K,C sufficiently large; a positive proportion survives. Choose a distinct left row d at u with the same mark q. There are >>_eta mL^3/(B X^eta) marked paths. The image (q,d,x,w) determines u=2x-w and has <= C A possible middle rows. All three sites on the middle row have the same residue a_d modulo q because q divides its step. This holds even for even q, since x is a midpoint of equal-parity indices.

For each q and allowed residue a put M_d(t)=#{v in V: v=t mod d} and

    E_(q,a) = sum_{d in D, q|d} sum_{t mod d, t=a mod q} M_d(t)^2.

For a fixed left row d of initial site a_d, w=2x-a_d mod d. On the t=a_d mod q fibre this map preserves that fibre and has at most two preimages. Cauchy--Schwarz bounds the possible (x,w) by sqrt(2) times its energy. Since A<<_eta X^eta, absorbing fixed multiples of eta into the arbitrary epsilon,

    m L^3 <<_eta B X^eta sum_q sum_{a in R_q} E_(q,a).          (3)

## 2. The energy bound for arbitrary composite q

For q in the mark range and each residue a,

    E_(q,a) << X^2 tau(q)^2 [q^(-2)+log^3(2L)/L].             (4)

The argument in InverseLogarithmicGain.md, section 4, is stated there for squarefree q. Here are the details establishing it for *every* q in the required polynomial range.

Translate all rows by -a, which preserves the common window length and all differences. The diagonal is at most (X/q) times the number of high sites divisible by q. Counting each such site through at least L/K rows, and using sum_{e<=X} gcd(e,q)<= X sum_{h|q} phi(h)/h<=X tau(q), gives a diagonal bound O(X^2[1/(qL)+tau(q)/q^2]).

For distinct high endpoints v,u, average over one actual row e through v and f through u, dividing by (L/K)^2. For each contributing d with q|d and d|v-u set k=|v-u|/d (1<=k<=2L). Fix k and the sign. Partition the u-row indices into <=1+L/k boxes of length <=k. The sign strip kX/2 < +/- (v-u)<=kX restricts the v-row index to an interval of O(k) consecutive positions. Enlarge to this rectangle. Requiring q|v and q|u selects either empty classes or one index class modulo q/h and q/g respectively, where h=gcd(e,q), g=gcd(f,q). In compressed indices i',j', the side lengths are <=U1=C(1+kh/q), U2=C(1+kg/q), and the congruence kq|v-u is exactly

    (e/h)i' - (f/g)j' = s (mod k)

for an arbitrary translated residue s. This is elementary linear congruence arithmetic for every positive q; no squarefree assumption occurs.

For a character of order l|k, the interval sum in i' is bounded by min(U1,1/(2||ve'/l||)), with e'=e/h, v a unit modulo l, and value U1 at integer arguments. The magnitude bound is independent of the interval start and s. Since hl<=q*2L<=X, the number of e'<=X/h in any residue mod l is <=2X/(hl). Summing over all possible slopes (enlarging the gcd stratum if necessary), the sum of these bounds is O((X/h)(U1/l+log(2l))). The same holds for f/g. Multiply the two estimates; character orthogonality and the triangle inequality bound the number of rectangle solutions summed over slopes with fixed h,g by

    O(X^2/(hg)) [
      (U1 U2/k) sigma_-1(k)
      + ((U1+U2)/k) tau(k) log(2k) + log^2(2k)].

Arbitrary starts and the rectangles depending on both slopes cause no difficulty, since all magnitudes were uniformly majorized before separating the slope sums. The first term after division by hg is O((k/q^2+1/k)sigma_-1(k)), using 2/q<=k/q^2+1/k. The other terms are O(tau(k)log(2k)+log^2(2k)). There are <=tau(q)^2 choices of h,g, also for prime powers. Summing 1+L/k boxes, both signs, and k<=2L gives O(X^2 tau(q)^2 [L^2/q^2+L log^3(2L)]), since sum_{k<=t} sigma_-1(k)=O(t), sum sigma_-1(k)/k^2 converges, and sum_{k<=t} tau(k)/k=O(log^2(2t)). Every actual weighted endpoint choice is counted (the sign and k uniquely recover d). Dividing by (L/K)^2 and adding the diagonal proves (4).

## 3. Eliminating the family density

There are at most X^b labels q and sum_{q>=c X^a} q^(-2)=O_c(X^(-a)). By (4), the elementary divisor bound, and |R_q|<=B, equation (3) implies for each eta>0 (relabeling the exponent of the divisor loss)

    L^3 <<_eta (B^2 X^(2+eta)/m) [X^(-a)+X^b/L].             (5)

Multiply (2) and (5), absorbing the arbitrarily small powers. We get L^6 <<_eta B^2 X^(2+eta)[X^(-a)+X^b/L]. At least one summand is at least half the sum, so

    L <<_epsilon X^epsilon max(
        B^(1/3) X^((2-a)/6), B^(2/7) X^((2+b)/7)).

Restoring the discarded small-L cases gives (1) for a common window, by Hall's theorem and even-length truncation. No restriction on m beyond m<=X was used. Notice that the Fourier error need not be absorbed by the main term; retaining it is what permits marks as large as X^(1/3-delta).

## 4. Independently placed rows and all scales

Let ell_X be an even integer satisfying the common-window sufficient length (1). Suppose the original rows of the band have k>=2ell_X terms with independent starts. Slide an integer window of W=X ell_X consecutive slots across the line. A row of step e and k terms is eligible if at least ell_X consecutive terms are in that window. The starts of eligible windows are the union, over i=0,...,k-ell_X, of intervals [a+(i+ell_X-1)e-W+1, a+i e]. They overlap or are adjacent because W>=ell_X e. Their union has exactly W+(k-2ell_X+1)e positions, at least (k-ell_X+1)e>=kX/4. At each start the local theorem matches every eligible row into its occupied sites. Summing over window starts, each occupied site is counted exactly W times. Thus for every subfamily of m_X rows, with union A_X,

    |A_X| >= k m_X/(4 ell_X).                                 (6)

Now for a Hall subfamily spanning all dyadic bands, A_X is contained in its union A. Sum m_X<=4 ell_X |A|/k over the bands. Choosing k>=4 sum_X ell_X (and increasing by an absolute constant if necessary) rules out deficiency. In particular if B_X<=C X^gamma for fixed gamma>=0 in each band, ell_X=O(X^(theta+epsilon)), theta=max(gamma,(2-a+2gamma)/6,(2+b+2gamma)/7). The dyadic sum is geometric. For genuine multiples gamma=0, the independently placed theorem holds at k=O(n^(theta+epsilon)). For periods d having q in [d^a,d^b], take c=2^(-a) to fit the dyadic condition. Common intervals then have sufficient width O(n^(1+theta+epsilon)), with all phases satisfying the mark budget. A modulus >n(n-1) transfers this restricted integer statement to cyclic Hall matching by the previously proved gap lift in FiniteModulus.md (with b there equal to 1); no claim about all modular rows.

## 5. Explicit reduction of the unresolved unrestricted exponent

Take a=2/19, b=4/19 and B=1. The two terms in theta agree at 6/19, so the covered periods admit distinct multiples in width O_epsilon(n^(25/19+epsilon)). This includes composite divisor labels even when no individual prime lies in that range. For a=1/14, b=1/4 the exponent is 9/28, giving width O_epsilon(n^(37/28+epsilon)).

For the latter choice, any d>1 with no divisor in [d^(1/14),d^(1/4)] has a factorization

    d = r p_1 ... p_t,  r<d^(1/14), t<=3, p_i>d^(1/4),

where r contains all prime factors below d^(1/14), and multiplicities are counted. Indeed no prime factor belongs to the forbidden divisor range. If the product of the small factors were >=d^(1/14), successively multiplying them until first crossing that threshold would produce a divisor <d^(1/7)<=d^(1/4), a contradiction. Four large primes would have product >d. The analogous a=2/19,b=4/19 gives t<=4 and r<d^(2/19). The converse factorization need not exclude all medium divisors, and is not asserted.

Reserve one interval block for the covered family and another for the remaining periods. Thus improving the unrestricted exponent reduces to the displayed small-cofactor, at-most-three-large-prime family (or a superset of it); in particular the pure prime case is still an obstacle. This is a structural reduction of the polynomial-exponent problem, not a smaller upper exponent for all periods.

The finite audit checks actual phase incidences, prime-power compression, integer character-majorant bounds on finite rectangles, actual marked path fibres and the exact sliding-window identity. It does not replace the analytic proof or certify it in Lean. The argument extends the earlier medium-prime results, using the existing midpoint and energy technique rather than claiming external novelty.
