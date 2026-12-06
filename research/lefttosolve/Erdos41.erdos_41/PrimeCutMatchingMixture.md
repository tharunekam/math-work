# Almost-matching arithmetic cuts at a continuum of mesoscopic scales

Written partial theorem, not a kernel certificate. The previous AdaptiveProductMixture.md treats fixed-base digit partitions, with a loss from marginal collisions and the number of adaptive cuts. Here a family of coprime integer radices gives a sharp linear-in-rank strong converse for adaptive product mixtures after a common deletion. The arithmetic input is an exact divisor count on actual differences, coupled to old-prefix signed packing; no independence of residues, or model of the rank gaps, is assumed.

## Finite theorem

Let F be an m-point integer B3 set in [0,N], m>0. Let P be a nonempty disjoint old anchor set in [0,2Q], such that P union F is B3, p=|P|. Let S be any nonempty family of s pairwise coprime integer radices in [Q,2Q], Q>=2. For q in S put

    T_q = #{(x,y) in F^2 : x != y, q | x-y},
    L = #{(x,y) in F^2 : 0 < |x-y| < 2Q},
    e = floor(log N / log Q)   (e=0 if N<Q).

Then

    p L <= 6Q+1,
    sum_(q in S) T_q <= e m(m-1).                           (1)

In particular at least half the radices are good, with T_q <= 2e m(m-1)/s.

Let U be any subfamily of S, with G distinct radices. For each of R components choose a radix q in U, and form a product probability distribution on quotient and remainder coordinates (floor(x/q), x mod q). Its support may include integers outside F, and its two factor laws may be arbitrary. Mix these R laws with nonnegative weights summing to 1, obtaining a probability law V on nonnegative integers. Write eta=sum_x min(V(x), 1_F(x)/m). Then

    eta <= min(1,(L+sum_(q in U) T_q)/m) + sqrt(R/m).       (2)

In particular if every used radix is good,

    eta <= (6Q+1)/(pm) + 2e G(m-1)/s + sqrt(R/m).         (3)

No factor G appears in the square-root term. This is useful even when the selected radices and every component are chosen after seeing the complete integer row.

Proof of (1): every a in P and ordered close pair x,y gives the signed integer a+x-y in [-2Q,4Q]. All such labels are distinct: equality yields a+x+y'=a'+x'+y, and disjointness of P and F forces a=a', after which B2 and x!=y force x=x', y=y'. Thus pL is at most the interval capacity. For the second bound, any fixed nonzero |x-y|<=N is divisible by at most e pairwise coprime members of S, since their product divides the difference and is at least Q to their number. Summing over ordered pairs proves (1); Markov counting gives the good family.

Proof of (2): remove every vertex with a distinct partner within 2Q, and every vertex with a distinct partner congruent modulo any q in U. There are at most B=min(m,L+sum T_q) removed vertices, as each such vertex occurs as the first coordinate of at least one counted ordered pair. On the common retained set E, for *every* used radix both projections are injective. Indeed equal quotients imply distance less than q<=2Q; equal remainders imply congruence. For a component of weight w with factor probability vectors u,v, Cauchy gives

    sum_(x in E) sqrt(u(floor(x/q)) v(x mod q)) <= 1.

Also min(1/m,z)<=sqrt(z/m) for z>=0, and min(a,sum z_i)<=sum min(a,z_i) for nonnegative inputs. Consequently the overlap on E is at most sum_i sqrt(w_i/m) <= sqrt(R/m). On its complement in F the overlap is at most B/m. This proves (2) and (3). The proof uses only the common matching property after deletion, and thus applies to arbitrary factor partitions satisfying that property, not just radices.

## Critical-scale consequence

Suppose an infinite integer B3 set has positive lower cubic density. Let F be any subset of A intersect [gamma N,N] of size m>=c N^(1/3), for fixed gamma,c>0. The elementary triple bound supplies m=O(N^(1/3)). Take P=A intersect [0,2Q], so for Q=o(N), p>=c0 Q^(1/3) and P is disjoint from F eventually.

Fix 1/3<theta<1/2, and take Q=floor(N^theta). The standard prime number theorem gives s asymptotic to Q/log Q for the primes in [Q,2Q], with e bounded. At least half form the good family from (1). Uniformly over mixtures choosing at most G=o(N^(theta-1/3)/log N) distinct good primes, even adaptively,

    eta <= sqrt(R/m) + o(1).                              (4)

The two errors in (3) are O(N^(2theta/3-1/3)) and O(G N^(1/3-theta) log N). Thus at any fixed positive overlap, R>=m(eta-o(1))^2 = Omega(N^(1/3)). In contrast to a fixed balanced base-b split, the arithmetic radices themselves are drawn from a large family of pairwise coprime choices. The common deletion proof gives the full rank exponent with a leading coefficient, rather than the earlier N^(1/4) lower bound at the fixed physical middle cut. This comparison does not improve the fixed-base theorem: its particular radix need not be a good prime.

The almost-middle choice Q=floor(sqrt(N)/(log N)^a), any fixed a>0, gives the same conclusion for G=o(N^(1/6)/(log N)^(a+1)), with the first error O((log N)^(-2a/3)). More generally (3) is valid whenever the two displayed finite errors tend to zero, including arbitrary pairwise coprime families. All estimates are uniform under deletion of arbitrary late vertices preserving critical cardinality; the good family may depend on F. The union bound is over distinct radices, not components.

As a second formulation, for a uniform X on F and any used q, the quotient and remainder each identify X on the common E. The conditional entropy of X given either projection is at most (B/m) log m (only collision vertices can have nonsingleton fibers). Thus their mutual information is at least (1-2B/m) log m, since together they determine X. This bound holds simultaneously on the good family used by the mixture.

The leading sqrt(R/m) is sharp in the abstract matching model. For m a positive square and R dividing m with m/R a square, take R disjoint groups each of k=sqrt(m/R) matching edges. For each group place a component of weight 1/R with both factors uniform on its k endpoint symbols. On each selected matching edge the probability is 1/(R k^2)=1/m; the off-diagonal mass does not meet the matching. The overlap is Rk/m=sqrt(R/m). Thus without more information than common injectivity no improvement is possible.

## Remaining mathematical gap

The root does not imply that a hypothetical critical sequence is generated by a product mixture with sublinear rank complexity at any of these prime cuts. The good primes are adaptive to the actual finite row; nothing here forces the required small number of factors. The theorem provides an exact obstruction to such a representation and a common almost-matching reduction, not a full proof or disproof of Erdos41.erdos_41. It does not replace the existing prefix graft or marked recurrence reductions, and no finite search was repeated.
