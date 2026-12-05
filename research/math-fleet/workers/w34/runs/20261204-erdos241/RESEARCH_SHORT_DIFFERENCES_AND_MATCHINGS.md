# Short differences and nearly perfect matchings for arbitrary interval B3 sets

Worker w34, Erdos 241. The first result applies to every finite integer B3 set, where repeated terms in three-term sums are allowed. It bounds local difference counts on scales strictly larger than the cardinality, independently of the diameter. The subsequent Fejer estimates are necessary consequences of approaching the scalar White upper coefficient. The conjectural coefficient-one upper bound remains open.

## Sparse differences in every translated interval

Let A be a finite integer B3 set of size m, and put D=A-A as a set. Along any sequence of positive integers T with T tending to infinity and m/T tending to zero,

    sup_u |D intersect [u,u+T]| / T -> 0.                                (1)

The supremum is over all real u. The analogous conclusion holds for the set A+A. There is no interval-density assumption on A.

Assume m>=2; m<=1 is immediate. Write r_E(d) for the number of ordered pairs of elements of a finite set E with difference d. Every nonzero ordered A-difference is unique. For any d=a-b in D except zero, the B3 cancellation identity gives D intersect (D+d)=(a-A) union (A-b), of size 2m-2 (see the finite rook development). For d outside D its representation count r_D(d) equals the ordered R4(d) below, since neither difference can be zero and nonzero A-differences have multiplicity one. The finite sharp bound gives R4(d)<=2m-2 on nonzero non-D lags; the easier 2m suffices in all asymptotic claims.

Also let P=A+A be a set of distinct pair sums, whose unordered A-pair is unique by Sidon. For d=a-b in D except zero the higher multiplicity r_P(d) equals m: the relation x+y-u-v=a-b forces the pairs {x,y}={a,c}, {u,v}={b,c} for some c by B3. For d outside D the positive pairs in the representations P-Q=d are disjoint as sets of A-labels for different representations. Indeed fixing one positive a forces a unique second positive b and a unique unordered negative pair {c,e}, since c+e-b=a-d is outside A and the proper signed-triple uniqueness applies. A repeated positive is allowed as a loop. Thus r_P(d)<=m on every nonzero lag.

For ANY finite nonempty integer set X, put n_E=|E intersect X|. Counting ordered unequal pairs of points of E intersect X gives the explicit and location-uniform facts

    n_D(n_D-1) <= (2m-2)(|X-X|-1),
    n_P(n_P-1) <=       m(|X-X|-1).                                      (1a)

Take X to be the lattice sites within a translated interval of diameter T, so |X-X|-1<=2T. This proves (1) with O(sqrt(m/T)+1/T) uniformly and proves the corresponding A+A claim. The same set argument works on progressions and arbitrary small-doubling windows wherever the indicated difference-multiplicity bounds hold. A related further bound, for any finite smoothing set V, is n_E^2 <= |X+V|[n_E/|V|+g], with g=2m-2 for D and g=m for P. It follows by Cauchy-Schwarz on 1_(E intersect X)*1_V and expanding its squared norm. It can save a factor approaching two inside the squared bound when smoothing an interval X by a much shorter but sufficiently long interval V.

There is a complementary ASYMMETRIC consequence of signed uniqueness. In any abelian group, for every B subset of A, and every S subset of the nonzero proper differences of A,

    (|B|-1)|S| <= 2|S+B|.                                                (1b)

Each d in S determines its unique ordered a-b. For c in B except possibly c=b, the value d+c is the nondegenerate signed triple a+c-b. Such an output has at most two ordered positive choices. Counting these maps proves (1b), which can apply even when X-X is large. The same argument with unordered positive pairs gives (|B|-2)|S|<=|S-B| for any S subset of P. Fix the unordered pair for each s and discard its two possible repeated negatives. Distinct remaining canonical signed triples give distinct outputs.

An independent qualitative derivation of (1), useful for identifying where a removal argument would apply, uses B=D intersect [1,2T]. Its ordered Schur triple count is O(mT) by the rook identity. Arithmetic triangle removal on Z/(6T+1) permits deleting o(T) values making B sum-free when T/m tends to infinity. A random offset partition into 2T-length blocks internalizes at least half the positive A-gaps <=T for some offset. Deleting the corresponding o(T) edges (each gap occurs once) leaves a triangle-free graph in each block; Mantel forces at least E/2-m/4 edge deletions for E internal pairs. This yields the centered sparsity, and any block grid or (1a) yields translated sparsity. The explicit estimates above avoid using this theorem. A primary source for the independent removal argument is Kral', Serra and Vena, A combinatorial proof of the Removal Lemma for Groups, https://arxiv.org/abs/0804.4847.

## Fejer normalization at every superlinear scale

Suppose A_j is contained in [1,N_j], with m_j^3/N_j tending to a finite positive lambda along N_j tending to infinity. Put mu_j=m_j^(-1)sum_(a in A_j) delta_(a/N_j) and on a subsequence let mu_j tend weakly to mu. Write F(theta)=sum_(a in A_j) exp(2 pi i a theta), and let R4(t) count all ordered a+b-c-d=t. The exact development gives R4(0)=2m^2-m, R4(t)=4m-4 for t in D except zero, and R4(t)<=2m for t outside D. These last two facts also follow elementarily: a nonzero difference is represented once, so in the difference convolution its two exceptional zero-difference terms add 2(m-1) to the star intersection. Off D, fixing a in a+b-c-d=t forces c+d-b=a-t outside A and the ordered signed-triple fiber is at most two by B3.

For each integer T with T/m tending to infinity and T/N tending to zero, use the probability weight

    K_T(t)=T^(-1)(1-|t|/T)_+,
    K_T-hat(theta)=[sin(pi T theta)/(T sin(pi theta))]^2.

Orthogonality and nonnegativity give

    liminf sum_t K_T(t) R4(t)/m >= lambda I_4(mu),
    I_4(mu)=integral_R |mu-hat(s)|^4 ds.                                (2)

Indeed restrict the circle integral of K_T-hat |F|^4/m to |theta|<=R/N; on changing variables theta=s/N the prefactor is m^3/N. Weak convergence for the compactly supported empirical laws gives uniform Fourier convergence on fixed s intervals, and the window multiplier tends uniformly to one there. Then let R increase. On the other hand the zero term contributes at most 2m/T after division by m. The remaining excess above 2 is at most 2|D intersect [-T,T]|/T by the exact difference-lag counts; (1a) bounds this by O(sqrt(m/T)+1/T).

There is also a direct FINITE lower bound in terms of c, without weak convergence. The real-line Fourier transform of the centered continuous uniform probability on a length-T interval is sinc(pi T xi), where sinc(x)=sin(x)/x. On the integer shifts its autocorrelation is exactly K_T. Consequently

    sum_t K_T(t)R4(t)
      = integral_R |F(xi)|^4 sinc(pi T xi)^2 dxi
      >= integral_R |F(xi)|^4 sinc(pi T xi)^4 dxi
      >= c m^4/(N-1+T).                                                  (2a)

The last step is scalar energy minimality applied to the normalized label probability convolved with this box, supported on an interval of length N-1+T. The absolute Fourier integrals converge because F is bounded and sinc squared is integrable. Thus the weighted mean of (2-R4/m)_+ is at most 2-c m^3/(N-1+T)+O(sqrt(m/T)+m/T+1/T), using the explicitly bounded excess above 2. This holds at every positive integer T.

Let c be the infimum of I_4 over probability measures on [0,1]. At scalar saturation lambda=2/c, (2) forces I_4(mu)=c and sum_t K_T(t) R4(t)/m -> 2 for EVERY such choice of T. Moreover

    (1/(2T+1)) sum_(|t|<=T) |R4(t)/m-2| -> 0.                         (3)

The excess over 2 in the K_(2T) average tends to zero by (1) and the zero-term bound; consequently the deficit also tends to zero. On |t|<=T one has K_(2T)(t)>=1/(4T), giving (3). For arbitrary lambda the same proof bounds the limiting K_T-average deficit above by 2-lambda I_4(mu). This is a centered statement; a nonnegative Fejer multiplier at a translated lag would additionally have a phase.

## Literal matchings at small shifts

When t!=0 is outside D, each ordered representation a+b-c-d=t with distinct labels on each side has disjoint positive and negative labels, since equality of any cross-label would put t in D. Its two unordered pairs give one matched pair of edges on A. For any fixed a and sign, the other positive partner and the unordered negative pair are unique if a representation exists, by signed-triple uniqueness at a-t outside A. Therefore the collection of positive edges forms a matching on A, as does the collection of negative edges. Repeated positives or repeated negatives can be treated as loops; they must be handled before reading (3) as a near-perfect proper matching.

For every t outside D the ordered representations with a repeated positive have total (over t in any integer window I) at most 2m times the maximum, over u, of the number of distinct pair sums in intervals of length |I| (fix a and count c+d=2a-t; there are at most two orders). Apply (1) for A+A to I=[-T,T] to see that their total is o(mT). The same holds for repeated negatives, by reversing signs. On removing these exceptions and the sparse D lags, each proper unordered representation contributes exactly four orders. It follows from (3) that for a 1-o(1) fraction of |t|<=T the two matchings each cover (1-o(1))m labels. More precisely their missing fractions tend to zero in probability. Thus approaching the White coefficient would require nearly perfect proper incidence matchings already in EVERY superlinear lag window m<<T<<N. This conclusion does not assert a common matching across different shifts.

## Pair-sum and difference profiles smoothed at their spacing scale

Let b_j(x)=#{(a,b) in A_j^2:a+b=x}, or analogously the ordered difference multiplicity, and define the step density on normalized unit lattice cells by

    P_j(y)= [N/(m^2 T)] sum_(l=0)^(T-1) b_j(floor(N y)-l).

This is the density of the empirical two-label sum or difference after adding an independent uniform displacement across T/N units, apart from an immaterial convention at cell boundaries. Its integral is one. Expanding the square gives the exact identity

    integral_R |P_j|^2 = (N/m^4) sum_t K_T(t) R4(t).

The densities converge weakly to mu*mu, respectively mu*tilde(mu), because T/N tends to zero. Under saturation their squared norms converge to c by (2)-(3), equal to the squared L2 norm of those two probability densities by Plancherel. Bounded L2 norms plus weak measure convergence on a common compact support imply weak L2 convergence, so convergence is STRONG in L2. For ordered differences one may replace the multiplicity m at zero by zero or one: the lost smoothed atom has squared norm at most N/(m^2 T)=O(m/T)=o(1). Thus even the ordinary set of nonzero differences has this smoothed regularity. The assertion applies down to every window whose width divided by the typical spacing N/m^2 tends to infinity. It gives no rate at a fixed multiple of that spacing and no improvement yet of the leading scalar coefficient.


## Additive smoothing sets and arbitrary progression steps

One may replace the Fejer lag weight by the difference distribution of two independent uniform points of a finite integer set V. Suppose |V|/m tends to infinity, |V-V|<=K|V| and |(V-V)-(V-V)|<=K'|V| for fixed constants, and diam(V)=o(N). The Fourier multiplier is the squared absolute value of the normalized exponential sum of V. It is nonnegative and tends uniformly to one on each principal arc |theta|<=R/N (translation of V has no effect). Its individual lag probabilities are at most 1/|V|. By (1a) the probability of any nonzero D lag is O_K'(sqrt(m/|V|)+1/|V|); the exceptional zero contributes O(m/|V|) to the normalized fourth energy. Thus (2) and the saturation weighted L1 conclusion remain valid with this difference distribution. The same holds for removing repeated positives and negatives, using the local bound on translated sets 2a-(V-V) of size controlled through the same difference-of-differences. In particular for every integer q>=1, including q varying with N, and every L with L/m tending to infinity and qL/N tending to zero, take V={0,q,...,(L-1)q}. The near-perfect proper matching claim then holds in unweighted probability on the lags t=qj, |j|<=L, by doubling L in the Fejer argument. The conclusion gives actual local additive structure simultaneously on all such sequences of scales and steps, while leaving the leading scalar bound unchanged.

## Four local A-labels as an adaptive lag sampler

There is a second extension that need not have small additive doubling. Take B subset of A with k=|B|, k/sqrt(m) tending to infinity and diam(B)/N tending to zero. Let t=b_1+b_2-b_3-b_4 with the four b_i independent uniform in B. Its mass function is R4_B(t)/k^4 and its nonnegative Fourier multiplier is |F_B/k|^4, uniformly tending to one on every principal arc |theta|<=R/N. Its exceptional mass at zero is (2k^2-k)/k^4. The mass on nonzero D is exactly k(k-1)(4k-4)/k^4: if t=a-a' is a nonzero A-difference with any B-quadruple representing it, cancellation by B3 forces a,a' to be members of B, and then the exact difference-lag formula for B applies. Therefore those two exceptional contributions to E[R4_A(t)/m] are O(m/k^2+1/k). The principal lower bound (2) applies unchanged. At saturation R4_A(t)/m tends to 2 in L1 on this four-label sampling law.

Even the repeated-positive exceptions are negligible for these shifts. If L_A(t) denotes the ordered count with first two positive A labels equal, Fourier orthogonality and Cauchy--Schwarz give

    E[L_A(t)]/m <= (E[R4_A(t)]/m)^(1/2)
                   ( integral_0^1 |F_A(2 theta)|^2 |F_B(theta)/k|^4 dtheta / m )^(1/2).

In the last integral the diagonal is at most 2m/k^2. The remaining terms are at most 2m^2/k^3: doubling a nonzero A-difference can never give an A-difference by B3. Indeed 2(x-y)=z-w implies {x,x,w}={y,y,z}, impossible for x!=y. Thus R4_B(2(x-y))<=2k. The same bounds apply to repeated negatives by symmetry. The normalized expected loop contribution tends to zero, so for a typical adaptively sampled lag both proper matchings cover (1-o(1))m labels in probability. All estimates include the exceptional events where some b_i coincide.

The ordered difference law also converges strongly in L2 when smoothed by the discrete pair sums of B as opposed to a box. Recenter the pair-sum sampler by twice any member of B; its diameter is o(N). On cells of width 1/N the normalized density of this convolution has squared norm (N/m^4) E[R4_A(t)]. Its weak limit is mu*tilde(mu), so the same norm argument gives strong L2 convergence at saturation. Removing the diagonal multiplicity in the A-difference distribution costs squared norm O(N/(m^2 k^2))=O(m/k^2). This gives a local label-dependent smoothing test unavailable from translated interval weights alone.

## The intrinsic scale: a sharp half ceiling and close-pair structure

There is an explicit ceiling at EVERY scale T tending to infinity, independent of how m compares with T. Write G_T=D intersect [1,T]. If G_T is not empty take z=max G_T, represented by a-b=z with a,b in A. Both G_T and z-G_T lie in [0,z]. Therefore

    2|G_T| - z - 1 <= |G_T intersect (z-G_T)|
        <= 2(|A intersect [b,a]|-2).                                    (4)

Indeed any two positive D-gaps summing to z must split the A-pair [b,a] at an interior label c, in either order, by the two rook stars. The same prefix estimate holds with T=z at every positive actual A-difference z. In any interval of diameter T, an A-subset of size k has binom(k+2,3) distinct multiset triple sums in at most 3T+1 integer places, hence k=O(T^(1/3)+1). Equation (4) implies |G_T|<=(T+1)/2+O(T^(1/3)) uniformly, also when T is smaller than m.

Moreover G_T can be made sum-free by deleting o(T) of its members as T tends to infinity, uniformly in all finite B3 A. Sum (4)'s upper bound for the actual number of Schur decompositions separately over z in G_T; the same bound applies with G_T in place of the prefix, since positive summands of z automatically lie below z. This gives O(T^(4/3)) ordered triples, and the arithmetic removal lemma on a cyclic group of order 6T+1 applies. More generally the count of x+y=z with x,y,z in three designated translates of length-T windows of D, apart from x=0, is O(T^(4/3)): at fixed x the admissible y lie in an intersection of D and D-x with the given y-window, hitting at most twice the local A-count on the two stars. At x=0 there are only O(T) further triples.

If T=O(m) along any m tending to infinity, delete from A the two endpoints of every deleted gap among G_T. At most o(m) labels are lost and the surviving set has at most two labels in EVERY interval of diameter T. A surviving triple in one such interval would produce an undeleted Schur triple of positive gaps. For T bounded, orienting the argument with a larger diverging window gives the same conclusion. For every fixed constant C this permits deleting o(m) labels so that the graph of positive gaps <=Cm is a matching: use the triple exclusion at diameter 2Cm. Indeed any two edges incident on the same label would have three labels of diameter at most 2Cm. Since the qualitative removal modulus is uniform, a diagonal choice gives some L_m tending to infinity sufficiently slowly such that deleting o(m) labels enforces this matching conclusion for all gaps <=m L_m. In particular a sequence approaching the White leading constant can be trimmed in this way without changing its limiting density.

Short pairs themselves cannot be discarded at negligible cost for every positive cubic-density family. For any prime p>3 write r(t) for the least nonnegative residue of t and let

    U_p = {t in F_p: p/3 < r(t) < 2p/3},
    A_p = { r(t)+(3p)r(t^2)+(3p)^2 r(t^4) : t in U_p }.

Each triple equality of the encoded integers has no base-3p carries, hence determines the three field power sums p_1,p_2,p_4 of the label triple. Their first power sum is nonzero: the actual integer sum of the three least residues is strictly between p and 2p. In the base field the elementary symmetric functions therefore follow from

    e_1=p_1,   e_2=(e_1^2-p_2)/2,
    p_4=e_1^4-4 e_1^2 e_2+2 e_2^2+4 e_1 e_3.

The monic cubic of the three roots is determined, proving B3 with repetitions. Translation by one may be used to fit the usual positive interval; m=|U_p| is asymptotic to p/3 and N<=9p^3+O(p^2), so liminf m^3/N>=1/243. For every positive odd d<p/3 take r(t)=(p-d)/2. The pair t,-t is in U_p, shares both higher digits, and gives exactly the integer difference d. These pairs are disjoint and cover the labels. Thus G_T attains asymptotic density at least 1/2 at T=floor(p/3), and (4) gives the matching upper density. A hypothesis stronger than merely positive cubic density would be needed to rule out these intrinsic-scale pairs.
