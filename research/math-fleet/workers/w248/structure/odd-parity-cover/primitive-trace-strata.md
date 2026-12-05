# Which trace strata can attain the extremal principal word-length scale?

Let A be a hyperbolic integral determinant-one matrix representing ±I at a principal level n≥3, with sign ε chosen so that εA≡I. Write

    (εA−I)/n = g X,      g>0,      gcd(entries X)=1,      m=|det X|≥1.

Let L be any signed registered word length for A, α=((3+√13)/2)^(1/4), and T=log λ(A), where λ(A)>1 is the absolute expanding eigenvalue. The projective metric works as well. Define the set of positive integers

    N = { |u²+3uv−v²| : gcd(u,v)=1 }.

There are absolute c>0,C with the following dichotomy.

* If m∉N, then L log α ≥ T + c T/(1+log(2+m)) − C. Here T=2log(ng)+log m+O(1). In particular a fixed forbidden primitive determinant increases the *leading* logarithmic constant in the smallest attainable length.
* For every m∈N there are infinitely many n and primitive matrices (g=1) with this very determinant m and L ≤ 2log_α n + O_m(1). Both the congruences and the word-length bound have explicit constructions below.

Equivalently, m∈N precisely when 2 does not divide m, every odd prime dividing m except 13 has 13 as a quadratic residue, and the exponent of 13 is at most one. No square of an inert prime is permitted in a primitive norm. An odd registered identity word at odd n necessarily has m even, because its reduction modulo 2 gives rank one for (εA−I)/n and hence forces g odd. The first inequality gives a trace-dependent refinement of the sharp odd-girth square-root correction. These estimates describe the onset of congruence and parity collisions for the actual markings; the unrestricted adjacent-sphere theorem is still open.

## Positive cyclic words and a length that follows both halves

Conjugation by an integral unimodular matrix, inversion and central sign preserve the two Smith invariants g,m (use εA⁻¹−I=−εA⁻¹(εA−I) for inversion). Pass to a positive cyclic representative in the two shears R=[[1,1],[0,1]] and L₀=[[1,0],[1,1]]. This follows from cyclic reduction in PSL₂(ℤ)=C₂*C₃: pairing each C₂ syllable s with the following C₃ syllable b or b² gives R or L₀. A hyperbolic class uses both. Start the cyclic word at an R-run and end with an L₀-run. If its cyclic run lengths are k_i≥1, put l=Σ(k_i+1). The exact positive-chart length is the number of shear letters plus twice the number of L₀-runs. Consequently the j-th power of this aligned positive word has length j l. Stable length is conjugation invariant and bounded above by every representative's word length, including the original signed one. Thus l≤L. For the geometry below write A for the positive representative and λ for its Perron eigenvalue. The congruence still holds with the appropriate central sign. The shear runs satisfy ‖Rᵏ‖=‖L₀ᵏ‖=exp(asinh(k/2))≤α^(k+1) with a strict uniform per-letter gap off k=3. Therefore D=l log α−log λ≥0, and the total number of letters in non-three runs is O(D). We use shear letters for the next construction. A good period comprises six such letters RRRLLL, with original marked cost eight.

Extend the positive shear word periodically, write g_t for its prefix matrices, and choose a strictly positive *row* Perron vector v satisfying vA=λv. Give the integer cut t the real coordinate

    τ_t = log(‖v g_t‖₁/‖v‖₁).

Successive increments are strictly positive and at most log 2, and one full period adds exactly T=log λ. Mark all bad runs on the cyclic word and also a fixed collar, for example twelve shear letters on either side of each bad run. The marked arcs in τ-coordinates have total length O(1+D) and O(1+D) components. This estimate uses only the upper bound on the length of one shear step. At every cut inside a long unmarked run of the periodic pattern, the normalized row v g_t has both coordinates bounded below by an absolute positive constant: the preceding six shears form a positive integral matrix from a fixed finite list, each of whose two row sums is positive in both columns. If there are no bad runs this holds at all cuts, using the cyclic extension. Shrinking a clean interval by a further constant collar does not change the estimates.

If t,s are two such balanced cuts and t<s<t+period, with P=g_t⁻¹g_s and Q=g_s⁻¹g_(t+period), positivity gives

    ‖P‖ ≤ C exp(τ_s−τ_t),        ‖Q‖ ≤ C exp(T−τ_s+τ_t).

Indeed a nonnegative matrix's operator norm is at most the sum of its entries, and the sum after left multiplication by the balanced normalized row bounds that sum from below up to a fixed factor.

On the clock circle delete both the marked arcs and their translates by −T/2. The complement consists of O(1+D) intervals, and the deleted part has measure O(1+D). Fix an undeleted interval of length a. Choose t in the first track and s in the second track just after its left endpoint and the endpoint shifted by T/2 respectively. Both choices overshoot by at most log 2; discard a bounded initial and final margin. Shift both indices successively by six shear letters. Their period matrices U,V are constant, each integrally conjugate to B=[[10,3],[3,1]] by cyclic shifting the six-letter pattern (swapping the two run types is another cyclic shift). For each track the τ increment across j such periods is j log λ(B)+O(1), uniformly in j. To see this directly, the row sums of each fixed positive period matrix's j-th power are comparable above and below to λ(B)^j, by comparison with its strictly positive right eigenvector. There are just six phases. Thus there are at least a/log λ(B)−O(1) successive samples simultaneously inside their clean intervals. At each of them |(τ_s−τ_t)−T/2|≤C. Arcs longer than a period need not be considered. If T is bounded all subsequent inequalities follow by enlarging absolute constants.

## A bounded integral intertwiner

At any of the paired samples define

    Y = g_s⁻¹ X g_t = (ε Q−P⁻¹)/(ng).

It is a primitive integral matrix of absolute determinant m. Balancedness and the common clock estimates give ‖Y‖≤C exp(T/2)/(ng)≤C'√m. The final comparison follows from |tr A|=|2−(ng)²det X| and the trace–eigenvalue relation. Moving by one whole clean period on both tracks gives Y_next=V⁻¹ Y U.

If Y_next=Y at any step, conjugating U and V to B by integral unimodular changes of bases gives a primitive integral matrix Z commuting with B and |det Z|=m. Solving ZB=BZ gives precisely

    Z=[[u+3v,v],[v,u]].

Primitivity is gcd(u,v)=1, so this implies m∈N. For m∉N every successive matrix difference is nonzero. The differences satisfy the integral recurrence D_(j+2)=119 D_(j+1)−D_j, as proved for this action in the companion paper and checked on B by stock Lean. All their entries are bounded by C√m. Each time both ends of a bounded interval are deleted the bound on the remaining entries contracts by 2/119. Since each middle difference is a nonzero integer matrix, the clean overlap has at most C(1+log(2+m)) samples, hence the same bound on its clock length. This works also in the absence of any bad runs, by cutting the whole clock circle at one point.

Adding the lengths of every overlap and of the marked arcs gives

    T ≤ C(1+D)(1+log(2+m)).

Since D≤L log α−T, this proves the forbidden-stratum inequality. In particular for forbidden m, the excess above 2log_α n includes both a term proportional to log m and a term proportional to log n/(1+log(2+m)). Optimizing their sum recovers the square-root scale, while a fixed forbidden m has a larger linear-in-log n penalty.

## Construction on each attainable stratum

For m∈N choose a primitive centralizer Z as above with determinant +m. The sign can be adjusted by multiplying by [[3,1],[1,0]], an integral unimodular centralizer of determinant −1. Put W=S T^m and X_j=Z B^j W. The symmetric matrix Z B^j has shape [[a,b],[b,d]]. Direct multiplication gives tr X_j=md. The numbers n_j=|d| tend to infinity, and log n_j=j log λ(B)+O_m(1): since Z commutes with the positive symmetric B and is invertible, it has a nonzero eigenvalue on B's Perron eigenline, which has a nonzero second coordinate.

The matrices P=Z W Z/m are integral determinant-one matrices. In fact Z S Z=(det Z)S by symmetry, and W≡S modulo m. Hence

    −X_j²/m = − B^j P B^j W ∈ SL₂(ℤ).

By Cayley–Hamilton this is I−d X_j. It is therefore principal at n_j, and dividing its difference from I by n_j gives ±X_j, primitive of determinant m. Both fixed factors P,W have integral words in S,T, and B has a signed word of length eight. The possible central minus costs two. This supplies actual words of length ≤16j+O_m(1)=2log_α n_j+O_m(1). The signed trace is eventually hyperbolic, since the trace of I−dX_j is 2−m d².

## Primitive norm classification

Set ω=(1+√13)/2 and O=ℤ[ω]. The displayed quadratic form is the norm of u+v(1+ω), and primitivity agrees in both integral bases. O is Euclidean in absolute norm. For any real pair of coefficients of an element of ℚ(√13), round each coefficient in the basis 1,ω to its nearest integer. The remainder has coordinates |a|,|b|≤1/2, with norm a²+ab−3b² between −13/16 and 13/48. These bounds follow by completing the square first in a and then in b. Its absolute value is strictly below one, giving the Euclidean division. The norm of a principal ideal is the absolute determinant of multiplication by its generator, hence its absolute field norm.

For a prime inert in O (2 or an odd prime with 13 a nonsquare), O/p is a field, so a norm divisible by p forces both coefficients to be divisible by p. For 13, the element √13 satisfies (√13)²=13 and has norm −13. Its ideal has index 13; no primitive element can be divisible by it twice. At every split prime p≠13 the two distinct roots of ω²−ω−3 mod p give two distinct conjugate ideals of index p. By the Euclidean argument each is principal, with generator of absolute norm p. Choose just one from each pair and raise it to the desired exponent; optionally multiply by √13 once. The product's norm has the prescribed absolute value, and it is primitive: no split p divides both coefficients because that would use both conjugate prime ideals, and two copies of √13 were excluded. This proves the stated arithmetic classification completely.

The proof of the positive word-length input, valid in every phase of the original chart, is archived at 96a6c76d892ddf5db67966e886270fde8032c8bb. The integer midpoint contraction and mod-two case were verified by native Lean in 549ba7a0b098413f5f7fd3b1a4e45b93e9907933.
