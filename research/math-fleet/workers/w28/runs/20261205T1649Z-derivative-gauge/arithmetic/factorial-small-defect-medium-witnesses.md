# Factorial suppression of genuine small two-prime defects by preceding medium primes

Fix an interior real x with bounded upper symmetric density for the Euler-ratio law. Use the positive squarefree labels, time T_C=1/(φ(C)/C−x), e_C=C/T_C, Q_C=1+xT_C and true V_j(C)=(log C/log T_C)^j/[e_C(log T_C)^2] at fixed integer j≥0. S_j(X) has the original eligible prime and time cutoffs. For m mark its actual last two prime factors r<p=P, with κP≤r<p for fixed κ>0. Set A=m/(rp), q=Q_A and

    Δ=rp−q(r+p−1)=e_m/e_A>0.

Consider the complete small-defect interval 0<Δ≤K for any fixed K>0; no lower offset or gcd is required. Write N for the number of other prime factors s|A with s≥P^γ, for fixed 1/2<γ<1. The bound is useful even if all of these primes are smaller than P by a positive power. Constants below may depend on the fixed x,j,κ,γ,K,ε and the starting time.

## A genuine weighted factorial estimate

For each 0<ε<1, put α=131/208 and L(P)=P^α log³(2P). The following sum of true terminal weights, through any original horizon X, obeys

    Σ_m V_j(m) min(1,Δ) exp[(1−ε)N log(2+N)] / L(P)
                 ≪ 1+S_j(X).                                          (1)

Under the restriction p−r≤C P^θ, 0≤θ≤1 fixed, (1) also holds with L(P)=1+P^max(0,2θ−1). One may use the smaller valid bound up to constants. In particular L can be constant throughout the entire sqrt(P) gap range. For U these bounds follow by addition.

For the undamped original weights, define

    E(m)=(1−ε)N log(2+N)−log⁺(1/Δ)−log L(P).

Terminals with E(m)≥M contribute at most O(e^(−M))(1+S_j(X)), uniformly in X,M≥0. Thus at a finite positive derivative all terminals with E(m) tending uniformly to infinity supply o(S_j(X)). With arbitrary gaps, Δ≥P^(−λ) for λ≥0 fixed, and N≥(131/208+λ+δ)log P/log log P for fixed δ>0, choose ε sufficiently small to obtain this conclusion. For sqrt(P) gaps replace 131/208 by zero. The results bound the true positive mass entering any signed upper or lower comparison. They do not give a positive lower proportion of all problematic labels having such witnesses.

### How many final pairs a fixed A permits

At fixed A, a comparable pair with Δ≤K has q=(rp−Δ)/(r+p−1) comparable with P and r−q comparable with P, uniformly for all sufficiently large P. The second assertion follows by subtracting q from r, giving [r(r−1)+Δ]/(r+p−1). In particular T_A is comparable with P and T_mΔ=T_A rp≪P³. When the pair gap is at most C P^θ, put J=r+p and w=p−r. The identity

    (J−1)(J+1−4q)=w²−1+4Δ

puts the integer J in an interval of length O_K,C(1+P^max(0,2θ−1)) about 4q−1. For a fixed J the nonnegative integer w has its square in an interval of length 4K, giving O_K(1) possibilities. Distinct pairs have distinct (J,w). For arbitrary gaps write F(r)=q+q(q−1)/(r−q). The possible integers p lie in F(r)<p≤F(r)+C_K/q. Cover r−q by O_κ(1) dyads U comparable with q. The unsieved count with both moduli 1 in huxley-adaptive-two-prime-strip.md gives O(q^α log³(2q)) for these dyads. Its sawtooth calculation applies uniformly to interval shifts in [0,1] even if the width is much less than its absolute discrepancy: the sawtooth bound is independent of that width. The fixed horizontal stride guarantees T≥M in the corrected lemma. Equivalently apply its two endpoint estimates directly to the displayed interval. Thus, for either proposed L, the sum of 1/L(P) over all permitted terminal pairs from any fixed large A is O(1).

### Deleting any t witnesses in any one of their t! orders

First retain N≤log P and large P. A subset of t≤N counted witnesses can be removed from A to give B; reinsert them in an arbitrary order before restoring r,p. Every sublabel has positive Euler excess. If the successive witnesses are s_i, write Q_i for the threshold after the ith insertion and u_i=s_i−Q_(i−1). Exactly

    u_i=s_i(s_i−1)/(s_i+Q_i−1),     e_m/e_B=Δ ∏ u_i.

Uniformly in t≤log P and in the chosen order, every relevant Q_i lies between P^(γ/2) and C P for sufficiently large P. Indeed the not-yet-inserted block contains the final pair and at most t additional witnesses, all at least P^γ up to harmless fixed constants. Its slope y=d/(d−φ(d)) satisfies P^γ/(t+2)≲y≤P, using 1−∏(1−1/l)≤Σ1/l. The inverse formula Q_i=yQ_m/(Q_m+y−1) gives the same scale bounds up to constants because T_m=T_A rp/Δ≫P³ and Q_m≫P³. The power lower bound absorbs the factor log P uniformly. The displayed u_i identity consequently gives

    c P^(2γ−1)≤u_i≤P,
    Q_(i−1)^a ≤u_i≤ Q_(i−1)^b

for all sufficiently large P, where a=(2γ−1)/2>0 and b=3/γ work uniformly. No monotonic ordering of the inserted witnesses was used.

For every real Q≫1 the reciprocal sum over primes s with Q^a≤s−Q≤Q^b is bounded by an absolute constant A_γ depending on γ only. On each dyad Y≤s−Q<2Y, the interval upper bound for primes gives O(Y/log(2Y)) possibilities, uniformly in Q. The reciprocal cost is O(1/log(2Y)); the sum from Q^a through Q^b is O_γ(1). This is the classical interval Brun–Titchmarsh inequality with modulus one (or the elementary upper-bound sieve), with bounded endpoints absorbed.

The cylinder bound log B≫_x log T_B and Q_B≥P^(γ/2) give log m/log B≪_(x,γ)(1+t). As T_B<T_m, the true terminal weight times min(1,Δ) is at most

    C (1+t)^j V_j(B) /∏u_i.

For each fixed ordered list reconstructing from B, the final-pair sum with its factor 1/L(P) costs O(1), by the preceding count. Successive sums of the reciprocal witness offsets cost at most A_γ^t; enlarging prime choices to all admissible offsets is legitimate for positive terms. Unlike a true chronological edge argument, this grouped deletion permits every permutation. Each actual marked witness set gives exactly t! distinct ordered histories, with the same product ∏u_i=e_A/e_B, and every history determines its core, set and terminal pair. Divide the ordered-history upper bound by t!. The actual last-pair ordering guarantees P⁺(B)≤P≤T_B^(3/γ) for all large P, irrespective of t. Also T_B<T_m≤X. The polynomial cutoff comparison in sharp-unrestricted-core-gauge-and-marked-pairs.md now gives, uniformly in t and X,

    Σ_(N≤log P) binom(N,t) V_j(m) min(1,Δ)/L(P)
       ≪ (1+t)^j A_γ^t/t! · (1+S_j(X)).                              (2)

This calculation can take P above a single sufficiently large constant independent of t; the finite initial labels are added separately to (1). Cores below the original fixed starting time cannot occur for large P. On exact N=n take t=n in (2). The resulting scalar series Σ_n (1+n)^j A_γ^n (2+n)^((1−ε)n)/n! converges. This proves (1) on the retained range without passing through any countable family of horizon limsups.

### The complementary large counts are absolutely summable

Since T_m min(1,Δ)≤T_m Δ≪P³ and log T_m≫log P, we have

    V_j(m) min(1,Δ) ≪ P³ [1+log m/log P]^j/m.

On a dyad Y≤P<2Y discard all conditions except squarefreeness, P⁺(m)<2Y, and N>log Y. Let N' count all primes of m between Y^γ and 2Y, so N'≥N. Bound the polynomial in log m/log Y by O_j(exp(log m/log Y)). The unrestricted tilted reciprocal weights factor into (1+w_l), with w_l=exp(log l/log Y)/l. Their product is O(log Y) by Mertens and Σ_(l≤2Y) log l/l≪log Y, since the exponential tilt changes the logarithm of the product by O(1). Their total one-prime weight in [Y^γ,2Y] is O_γ(1). By the elementary symmetric sum bound, the exact count N'=n has weight at most O(log Y)C_γ^n/n!. Drop 1/L≤1. This dyad costs at most

    O(Y³log Y) Σ_(n≥log Y) C_γ^n (n+2)^((1−ε)n)/n!,

which is O_(ε,D)(Y^(−D)) for every fixed D as Y→∞, by log(n!)≥n log n−O(n). The sum over all dyads converges absolutely and independently of X. This proves (1) through arbitrarily small positive Δ.

## Localization of a single witness

There is additional information even with one medium witness. Fix 0<d≤min(1,K) and p−r≤C sqrt P. Take all marked earlier primes s with γ₀≤log s/log P≤γ₁, with 1/2<γ₀≤γ₁≤1. For d≤Δ≤K the total marked V_j weight divided by S_j(X) at a finite positive derivative has limsup

    ≪ d^(−1) log[(2−1/γ₁)/(2−1/γ₀)].                                (3)

Constants may be chosen uniformly when γ₀ stays in a fixed compact subset of (1/2,1]. For a bounded-factor range s≈P^γ, γ>1/2 fixed, its individual core row is O(V_j(B)/(d log(2Q_B))). Thus d may decrease with scale as long as d log P→∞ uniformly (read d in this version as a uniform lower bound for each bounded-factor row). Shrinking exponent intervals or fixed compact null sets in the interior have negligible bounded-defect marked weight as well, by covering with finitely many intervals before letting their combined length tend to zero.

Indeed q=Q_B is comparable with s and Y=s−q is comparable with q²/P. These follow from Q_(Bs)≈P, q=sQ_(Bs)/(s+Q_(Bs)−1) and Y=s(s−1)/(s+Q_(Bs)−1). The true factor is exactly d₀=Y Δ. Each fixed s has O_K(1) near-diagonal terminal pairs by the fixed-A count. Thus the normalized core cost is at most O(d^(−1)) times the reciprocal prime-offset sum for those Y. Uniformly

    log Y/log q = 2−1/(log s/log P)+O(1/log q).

Summing the interval prime upper bounds O(1/log Y) over dyads gives O(log(β₁/β₀)+1/log q), where β_i=2−1/γ_i>0. Endpoints, including a degenerate exponent interval, cost O(1/log q). Summation over polynomial-cutoff cores proves (3).

## A power saving with a smaller witness and specified gaps

For one marked s≈P^γ with 3/4<γ<1 fixed, one reaches deeper defects if the possible gaps b=p−r at each B have cardinality at most P^(θ+o(1)). This includes all gaps b≤C P^θ. Put 3≤τ<2+4γ/3−θ. In P³≤T_m≤P^τ the one-core marked weight is

    O(P^(τ+θ−2−4γ/3+o(1))) V_j(B),                                   (4)

where P in this estimate can equivalently be replaced by Q_B^(1/γ) up to fixed constants. In particular the entire sector is o(S_j(X)). This does not require a third marked prime comparable with P.

Write Q=Q_B≈P^γ and P₀=Q^(1/γ); actual P only ranges between fixed multiples of P₀. In the following estimates use P₀ for the scale denoted by P. At fixed b=O(P), the exact threshold for s is the two-pole function from small-defect-marked-prime-blocks.md,

    F_b(r)=Q+Q(Q−1)[A₊/(r−r₊)+A₋/(r−r₋)],
    r_±=Q−b/2±sqrt(Q(Q−1)+b²/4),
    A_±=1±(2Q−1)/(2sqrt(Q(Q−1)+b²/4)).

Here A₊≥1, both residues are nonnegative, and they sum to 2. On the full fixed-factor interval r≈P, r₊≤2Q≪P and |r₋|≪P. Both pole distances are comparable with P. Thus F'_b increases, with −F'_b comparable with Q²/P², and F''_b is positive and comparable with Q²/P³. All comparison constants are independent of b. Genuine s lie in the one-sided strip 0<s−F_b(r)≤C'Q²/P³, since the offset equals s(s−1)/(s+xT_m).

We bound the integer count in this strip by O(Q^(2/3)). The mean term is O(P·Q²/P³)=O(1). For the absolute, unnormalized interval discrepancy of the values F_b(r) modulo 1 use Erdős–Turán through J=max(1,floor(P/Q^(2/3))). Let J₀=floor(c P²/Q²), with fixed c small enough that |hF'_b|≤1/2 for all h≤J₀ throughout the whole interval. For these harmonics the distance from an integer is ≥c' h Q²/P². The first derivative test therefore gives |Σe(hF_b(r))|≪P²/(hQ²). At h>J₀ the second derivative test gives

    |Σe(hF_b(r))| ≪ Q sqrt(h/P) + P^(3/2)/(Q sqrt h).

These tests hold on any translated interval of consecutive integers; monotonicity and the fixed derivative comparisons were checked above. The sum of the low-harmonic terms divided by h costs O(P²/Q²). If J≤J₀ no higher terms are needed. Otherwise the second high-harmonic component costs O(P^(3/2)/(Q sqrt(1+J₀)))=O(sqrt P) since γ<1 is fixed and J₀ grows. The first high component costs O(Q sqrt(J/P)); the truncation costs O(P/J). In total

    O(P/J+P²/Q²+sqrt P+Q sqrt(J/P)) = O(Q^(2/3))

because Q≈P^γ with γ>3/4. The length is eventually less than one, and the one-sided endpoints are handled by half-open unit intervals; the same discrepancy estimate holds by limits if an endpoint is attained. This proves the uniform count. [First and second derivative tests, I and II](https://people.math.harvard.edu/~elkies/M259.06/vdc.pdf) · [Erdős–Turán interval inequality](https://pure.manchester.ac.uk/ws/portalfiles/portal/224503987/FULL_TEXT.PDF#page=36)

Multiply by the number of assigned gaps. The full block defect is comparable with P²Q²/T_m, by d₀=d(y−1)/(Q_m+y−1), d=srp≈QP² and y≈Q. This yields (4). The moment comparison has bounded logarithmic height ratio since log P≈log Q and only three primes were marked, and polynomial-cutoff cores again sum through X. There is no loss from summing P dyads at fixed B: all are contained in one fixed-factor band about Q^(1/γ).

The damped factorial bound measures a genuine restricted part of the residual. It permits no conclusion that a positive fraction of all remaining labels has enough witnesses, sufficiently small gap cost, or sufficiently large Δ. Bounded numbers of witnesses with arbitrary, very small positive defects remain unresolved; there is no official verdict for the full Erdős target.
