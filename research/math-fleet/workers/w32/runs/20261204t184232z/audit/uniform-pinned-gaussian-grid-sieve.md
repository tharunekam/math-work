# Uniform pinned distances from a complete square grid

Erdos661 / w32. Ordinary mathematical deduction; not a Lean-checked theorem or an Erdos661 root solution. No claim of novelty. This estimates the actual palette uniformly in the point at which distances are pinned: no congruence modulus, translation, or separation from the grid is fixed in the limit.

## Statement

For every integer T≥2, S_T={0,…,T−1}² and every point b∈R²,
    #{|x−b|:x∈S_T} ≥ c T²/√log(2T)
with an absolute c>0. Thus if one color of size n contains a Euclidean similarity of a complete T×T square grid with T²≥ηn, the full bipartite distance palette against any nonempty opposing color has size ≫_η n/√log(2n). The pin may be arbitrarily far away, irrational, or rational of growing denominator. The order of this lower bound cannot improve uniformly: a grid corner has O(T²/√log T) distances by the ordinary Landau bound for sums of two squares. Arbitrary deletion of o(T²/√log T) grid points is harmless by removing at most one pinned value per point. A separate estimate in §5 handles dense *incomplete* masks at large denominator.

## 1. Uniform arithmetic size from any three-way collision

Unless some pinned circle contains three grid points the palette has at least T²/2 values. Otherwise its three distinct grid points x_1,x_2,x_3 are noncollinear. The two equations
    2 b·(x_j−x_1)=|x_j|²−|x_1|²,     j=2,3
give by Cramer's rule a common integer denominator q≠0 with |q|≪T² and b=a/q for a∈Z[i] with |a|≪T³. In particular an irrational pin always has at most two points on any circle. Dividing by a Gaussian greatest common divisor of a and q, the grid's scaled displacements become
    w=d+g x,    (d,g)=1 in O=Z[i],   g≠0,   |w|≪T³.
Their norms are a single fixed positive multiple of the squared distances. Division by a nonzero Gaussian integer of absolute value at least one preserves the size bound. There is at most one x with w=0, which we omit henceforth.

For t>0 a norm, r₂(t)=#{w∈O:Nw=t}=4∏_(p≡1 mod4)(v_p(t)+1), by Gaussian factorization. Hence
    #pinned values ≥ Σ_(x:w≠0) 1/r₂(Nw).                             (1)
It suffices to lower-bound the right side uniformly, even when the denominator and numerator depend on T. The representation formula is for the full Gaussian shell; using it to bound a single progression fiber from above is valid.

## 2. A random sieve for reciprocal shell multiplicity

Let D=T^(1/4), Z=T^η, where the sufficiently small absolute η>0 is fixed in §3. For every split rational prime p<Z fix its distinct Gaussian prime factors π,π̄. Independently for each of these choose an exponent e_π equal to 1 or 2, with probability 1/2 each. Declare x bad at p if π^(e_π) divides w or π̄^(e_π̄) divides w. Let H be the number of x with w≠0 that are not bad at any p<Z. For fixed w with v_π(w)=v, the probability to survive this one test is 1 if v=0, 1/2 if v=1, and 0 if v≥2. It is always at most 2^(−v). Thus
    P(w survives) ≤ 2^(−Σ_{p<Z,split}(v_π(w)+v_π̄(w))).
All large split exponents have bounded total, because
    Σ_{p≥Z,split} v_p(Nw) ≤ log(Nw)/log Z ≪ 1/η
for 1≤Nw≪T⁶. Since 1+v≤2^v for v≥0, we obtain
    1/r₂(Nw) ≥ c_η P(w survives).
This is the required direction: the random sieve counts a nonnegative lower weight, even at small Gaussian square factors where that weight vanishes. Consequently it is enough to prove E H ≫T²/√log T.

## 3. Uniform lower bound for each deterministic choice of tests

At π|g in O the event π|d+gx is impossible by coprimality. For an active π∤g the forbidden divisibility condition is one translated Gaussian ideal coset in x modulo π^(e_π). Its density is p^(−e_π). Thus the density of the bad event at p is
    g_p=1−∏_{λ∈{π,π̄}, λ∤g}(1−p^(−e_λ)).
Put g_p=0 at all other rational primes and extend multiplicatively on squarefree integers. In particular 0≤g_p<1 and g_p≤2/p at all active p≥5.

For a squarefree l supported on the tested primes, let A_l count x bad at every p|l, omitting w=0. Expanding each union as two single events minus their common event uses at most 3^ω(l) terms. Every nonempty intersection of these individual Gaussian divisibility conditions is one Gaussian ideal coset: all the participating prime ideals are distinct and g is invertible locally. For an ideal J the coset has count
    T²/NJ + O(T/√NJ+1)
in the integer square. Indeed J is a rotated square lattice of mesh √NJ; tiles intersecting the boundary contribute O(T/√NJ+1). This also follows by covering the unit-thickened boundary after rotating and scaling cells to unit mesh. The estimate is uniform even if the mesh is larger than the square. Omitting one possible zero costs O(1). The independent CRT densities therefore give
    A_l=T²∏_{p|l}g_p + r_l,        |r_l|≪(T+1)3^ω(l).
For l≤D supported on split primes 3^ω(l)≤l, so
    Σ_{l≤D, l squarefree, l|P(Z)} |r_l| ≪ (T+1)D² ≪ T^(3/2).          (2)
For l containing an untested rational prime the modeled bad event is empty and its error zero. Encode the use of the ordinary integer combinatorial sieve explicitly by assigning to every nonzero-w point the label equal to the product of the tested rational primes at which it is bad. Then A_l is precisely the count of labels divisible by l. Repetitions of a label are counted with its nonnegative multiplicity.

Apply the fundamental lemma, e.g. J. Merikoski [1, Lemma 2.5], derived from Friedlander–Iwaniec, *Opera de Cribro*, Theorem 6.9. The sieve dimension may be taken as κ=2 uniformly over every coin choice and over (d,g). In fact 1−g_p≥(1−1/p)², so for 2≤u<v,
    ∏_{u≤p<v} (1−g_p)⁻¹ ≤ C(log v/log u)²
by ordinary Mertens, with an absolute C. For s=log D/log Z=1/(4η) sufficiently large the lemma guarantees H≥(T²/2)∏_{p<Z}(1−g_p)−O(Σ_{l<D}|r_l|); choose s≥9κ+2 and sufficiently large also for the lemma's O_(κ,C)(exp(−s)) to be <1/2. All the constants and the positive η are absolute. This establishes the desired usable sieve estimate with the power-saving error (2).

Average over the independent exponents. Each active Gaussian prime over p leaves the factor
    (1/2)(1−1/p)+(1/2)(1−1/p²)=1−1/(2p)−1/(2p²).
Omitting inactive factors can only increase the product. Therefore
    E ∏_{p<Z}(1−g_p) ≥ ∏_{p<Z, p≡1 mod4}(1−1/(2p)−1/(2p²))²
                       ≍ 1/√log Z.
The last estimate is the fixed-modulus Mertens theorem Σ_{p≤Z,p≡1 mod4}1/p=(1/2)log log Z+O(1); the prime-square tail is uniformly summable. Now (2) is negligible compared with T²/√log T. Combining with (1) proves the theorem (enlarge the constant range for bounded T).

## 4. Rectangles of polynomially bounded aspect ratio

Exactly the same proof applies to the complete integer rectangle [0,T)×[0,S), T≥S≥T^ε, for any fixed ε>0. The bound is ≫_ε TS/√log(2T), uniformly in the pin. The circumcenter calculation still gives |w|≪T³. Rotated ideal counts have error O((T+S)/√NJ+1). Take D=S^(1/4), Z=S^η; total sieve error is O(TS^(1/2)), negligible against TS/√log S as S→∞. Large-prime exponents now cost O(1/(εη)). This covers complete rectangular grids with either dimension a fixed positive power of their diameter, but not every thin noncontiguous mask.

## 5. Dense incomplete masks at a pin of large denominator: an elementary complement

Let A⊂S_T, |A|=a. For irrational b the two-point circle bound already gives at least a/2. For rational b let q≥1 be the additive order of 2b in R²/Z². The lattice Λ={v∈Z²:2b·v∈Z} has index q (dual congruence with primitive combined numerator). If x≠y have equal distance to b write x−y=h v with h>0 and primitive oriented v∈Z². Expanding that equality gives
    2 b·v=2 y·v+h|v|² ∈Z,
so v∈Λ. For each such v of length R≤√2 T there are O(T/R) possible h, and for each h the allowed y lie on a line perpendicular to v; lattice points on that line have mesh R because v is primitive. Hence there are O(T/R) choices of y in the square. Pinning isosceles ordered-pair energy is bounded by
    a + O(T² Σ_{v primitive in Λ,0<|v|≤√2 T} |v|⁻²).

This sum is O(1+log(2T)/q) uniformly, including highly skew Λ. Choose a shortest nonzero vector w∈Λ of length l; it is primitive as a vector of Λ and extends to a lattice basis. On its real line there are at most two primitive ambient Z² vectors in total. The other parallel rows have separation q/l. In a disk of radius R≥l, at most 2Rl/q noncentral rows are occupied and each contributes ≤1+2R/l≤3R/l points. Thus outside that one line the count is O(R²/q) for every R (zero when R<l). Dyadic summation proves the claim. Cauchy–Schwarz on the multiplicities of the pinned radii gives the actual bound
    #{|x−b|:x∈A} ≫ a²/[T²(1+log(2T)/q)].
In particular if a≥c₀T² and q≥√log(2T), a single such pin suffices for ≫_(c₀) a/√log(2T) distinct distances even without any complete subgrid. If q≥log(2T) the bound becomes linear. This auxiliary bound does not address arbitrary sparse masks or a dense arbitrary mask pinned at a bounded denominator.

## 6. Sparse masks with few contiguous rows: a uniform preasymptotic result

The single-row variant was proposed by claim_audit. The following aggregated version requires no minimum length for any individual segment. Let A⊂Z[i] have n points. After a translation by a Gaussian integer assume its diameter is ≤n^C for some fixed C. Suppose A is a disjoint union of at most n^(1−ε) contiguous horizontal or vertical unit-spaced integer segments, for a fixed ε>0. Then every pin b∈R² yields
    #{|a−b|:a∈A} ≫_(C,ε) n/√log(2n).
This is uniform over the pin, positions of the segments, their lengths, and the mask. In particular |A△(A+1)|/2 equals the number of maximal horizontal row segments (each finite row interval has one left and one right edge), so a polynomially small horizontal shift boundary suffices. The same applies with the axes exchanged, or after a common Euclidean similarity. There is no positive density assumption. On a global scale balanced n-point colors with one such color cannot realize little-o(n/√log n).

To prove this, translate any one point of A to 0 first so all coordinates are O(n^C). If all pinned circles contain at most two points, the result is immediate. A three-way collision gives the same rationalization as §1 with w=d+ga, (d,g)=1, |w|≪n^(3C). Fix D=n^(ε/4) and Z=D^(1/s) for an absolute sufficiently large sieve ratio s as before. For each segment of length L write a=a₀+t u with L consecutive integer indices t and u=1 or i. For a split prime ideal λ above rational p, the ring map from Z/p^e to O/λ^e is an isomorphism for every e≥1 (both have p^e elements, and the kernel from Z is p^e because λ is unramified over p). Thus, when λ∤g, the test λ^(e_λ)|w cuts out exactly one ordinary t-class modulo p^(e_λ), because u is a unit. When λ|g it cuts out none. For π,π̄ over the same p these class conditions may overlap; inclusion–exclusion is necessary and no pointwise independence of the two residues is assumed. The intersected class, if nonempty, is one class modulo p^max(e_π,e_π̄). Conditions from different rational primes combine by CRT.

For any fixed random-test choices, the density h_p of the union of the two p-events on this segment is ≤p^(−e_π)+p^(−e_π̄)≤2/p (dropping impossible events only helps). Thus 1−h_p≥1−2/p at active p≥5; its inverse product satisfies the same uniform dimension-two bound since (1−2/p)⁻¹=(1−1/p)⁻²(1+O(1/p²)). A squarefree l-intersection has count L∏_{p|l} h_p+O(3^ω(l)): each of the at most 3^ω(l) signed congruences in the expansion is either inconsistent or exactly one ordinary residue class in an integer interval, with discrepancy O(1). Excluding the possible w=0 costs at most one. The ordinary sieve on this segment has the same s and κ as in §3 (increase the absolute s once for its altered dimension constant); its lower bound is at least
    (L/2) ∏_{p<Z}(1−h_p) − O(D²).
This lower bound remains valid for short segments even if the right hand side is negative.

Average the product. Coin choices for different rational primes are independent. For each active split p, by the union bound even if the two conjugate progressions intersect,
    E(1−h_p) ≥ 1−1/p−1/p².
The product of these lower bounds over p<Z, p≡1 mod4 is ≫1/√log Z by the same Mertens estimate (the factors are positive for p≥5). Summing over all segments, the main term is ≫n/√log n and the total accumulated error is
    O(n^(1−ε) D²)=O(n^(1−ε/2)).
The large-prime exponent loss remains bounded in terms of C,ε because |w|≪n^(3C) and log Z is a fixed positive multiple of log n. The pointwise reciprocal-multiplicity comparison of §2 therefore finishes the proof. The same common global w is used on all segments: no independent per-row rescaling changes the meaning of equal distances.

This argument does not establish the same result for arbitrary polynomial-diameter n-point Gaussian sets with n^(1−o(1)) unit-spaced runs. Nor does it assume a lattice degree restriction for an opposing color, because any one of its actual points can be the pin.

## Verification and sources

[1] J. Merikoski, *On Gaussian primes in sparse sets*, Compositio Mathematica, §2.3 Lemma 2.5. https://www.cambridge.org/core/journals/compositio-mathematica/article/on-gaussian-primes-in-sparse-sets/A0778B21557539003BAFE5D2908444E6 ; https://arxiv.org/abs/2302.11331 . Only the stated fundamental lemma is used, not the paper's sparse-prime result. The fixed-modulus prime number theorem in progressions (or its partial-summation Mertens consequence) at modulus 4 is standard; e.g. primes in 1 mod4 have count Li(X)/2+O(X exp(−c√log X)) from the fixed-modulus Siegel–Walfisz theorem.

Independent ordinary review by claim_audit checked the direction of the reciprocal multiplicity and sieve probabilities, the Gaussian ideal-coset error, the available sieve dimension and level, and the large-prime bound. The uniform lower bound is an obstruction to one genuinely preasymptotic construction family; no simultaneous-period hypothesis is being invoked.
