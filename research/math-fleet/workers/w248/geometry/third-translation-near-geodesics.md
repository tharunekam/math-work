# The third-translation family has distance within three ranks of 16j

Use the four registered signed marks S,S⁻¹,T,T⁻¹. Put R=T, L=[[1,0],[1,1]], B=R³L³=[[10,3],[3,1]], and write

    Bʲ=[[a,c],[c,a−3c]],   nⱼ=a+c,   kⱼ=(nⱼ−1)/3.

Here nⱼ≡1 mod 3, since B≡I mod 3. For every j≥2 the marked distance to the projective translation t^kⱼ, as well as to **each** actual signed lift ±T^kⱼ, belongs to [16j−2,16j+1]. At the even moduli in this sequence, j≡2 mod 3, the only two possibilities are 16j−1 and 16j+1. The same holds with kⱼ negated, so this treats the exponent (2nⱼ+1)/3 as well. This narrows the former upper bound 16j+7 for this infinite family. It concerns an explicitly prescribed far point of the original metric.

## An integral word of length 16j+1

Take

    Wⱼ = L⁴ B^(j−2) R⁴ L² B^(j−1) R² L⁴ R L S⁻¹.

Let V=[[-1,1],[1,-4]]. Modulo nⱼ one has Bʲ≡cV and 3c²≡1 by det Bʲ=1. Ordinary multiplication of the fixed small matrices gives

    L⁴ V B⁻² R⁴ L² V B⁻¹ R² L⁴ R L S⁻¹ = [[3,−1],[0,3]].

Consequently Wⱼ reduces to [[1,−c²],[0,1]]=T^kⱼ. The positive R,L core has 12j letters, with 2j+1 lower runs, ending in a lower run. The integral positive-core length is the letter total plus twice the number of lower runs. The last rotation cancels one of the two end rotations rewriting a lower run as S R^(−k) S⁻¹. This yields a projective spelling of length 16j+1. It has a rotation, so its signed lifts realise both central signs at that same length by toggling the sign of one rotation. Inversion gives the negative exponent result.

## A uniform spectral lower bound

Set α=((3+√13)/2)^(1/4), λ=α⁸ the large eigenvalue of B. The sequence nⱼ obeys n₀=1,n₁=13,n_(j+1)=11nⱼ−n_(j−1). In the spectral formula nⱼ/λʲ=A+(1−A)λ^(−2j) one has A>1 from n₁>λ; the ratio is increasing. In particular nⱼ≥(13/11)α^(8j) for j≥1.

Suppose a short integral product W projects to t^kⱼ; choose its sign so that W≡T^kⱼ. Multiplying by the rational shear makes K=W T^(1/3). Thus 3(K−I)=nⱼ X with X integral. Indeed the four entries are immediate from a lift of the diagonal, left lower and right upper coefficients, using 3kⱼ+1=nⱼ. Expanding det K=1 shows 3(tr K−2) is divisible by nⱼ²: equivalently write W=[[1+nx,k+nb],[nc,1+ny]]; its determinant gives x+y−kc+n(xy−bc)=0 and then 3(x+y)+c is a multiple of n.

If tr K=2, the nonzero X is an integral traceless nilpotent. It is nonzero because T^(−1/3) is nonintegral. In a primitive oriented kernel basis P one has P⁻¹XP=hE₁₂ with some integer h≠0. Hence P⁻¹ W i = T^(nh/3) P⁻¹(i−1/3). The horizontal displacement between P⁻¹(i−1/3) and P⁻¹i is ≤1/3 for every integral unimodular P: the two complex denominators in the fractional-linear displacement formula each have modulus ≥1. Along a registered word each translated horizontal step at i changes the horizontal coordinate by at most one, and rotations fix i. The projective word length is therefore ≥(nⱼ−1)/3, already >16j+1 for j≥2. The latter starts with n₂=142 and follows from the displayed recurrence.

Otherwise |3 tr K|≥nⱼ²−6. If the projective spelling of W has length d, the absolute value of its trace is independent of its sign. The signed integral norm estimate ||M||≤α^(|M|+1), applied to arbitrarily large powers, gives spectral radius ≤α^d for each represented projective matrix of length d. Thus |tr W|≤αᵈ+α^(−d), and the corresponding bound for WT uses d+1. Exact linearity gives

    3 tr(W T^(1/3))=2 tr W+tr(WT).

If d≤16j−3 it follows that nⱼ²−6 ≤ (2+α)α^(16j−3)+3. This contradicts nⱼ²≥(169/121)α^(16j) already for j≥2: 269/200<α<27/20, ((2+27/20)/(269/200)³)<1.38 and α^(16j)>3⁸ for j≥2. Consequently d≥16j−2. If nⱼ is even then kⱼ is odd. The original sign character through SL₂(𝔽₂) gives odd parity to every generator and to this translation; the projective parity agrees since −I reduces to I modulo 2. This eliminates even distances. The even indices follow from B modulo 2 having order three.

## Many distinct integral lifts at the same cost

In fact **at least 6j−2 distinct signed integral matrices** of integral signed length exactly 16j+1 reduce to +T^kⱼ, for every j≥2. Changing the integral central sign gives as many for the negative finite lift. Each finite spelling exceeds the respective actual minimum by at most three, by the preceding lower bound. For j=3,4,5,6 the full search below finds equality in both the minimum length and the multiplicity. This last statement counts integral representative matrices, not potentially much more numerous literal word spellings.

For 0≤i≤j−1 set v=j−1, u=j−2−i and

    Pᵢ=Bᵘ R⁴L² Bᵛ R²L⁴ Bⁱ,     Wᵢ=L⁴ Pᵢ R L S⁻¹,
    Vᵢᵣ=R^(−r) Wᵢ Rʳ,            τ([[a,b],[c,d]])=[[d,b],[c,a]].

For i≤j−2 take all r=0,1,2 and their τ-images. For i=j−1 take only r=1,2 and their τ-images. The middle sandwich R⁴L² B^(j−1) R²L⁴ reduces to c times the fixed matrix R⁴L² V B⁻¹ R²L⁴=[[−76,−23],[−23,−7]], by the same Bʲ identity above. The displayed fixed matrix commutes with B, so moving powers of B across the sandwich preserves every residue even at u=−1. Translation conjugations preserve T^k. The anti-involution τ(g)=Dg⁻¹D with D=diag(1,−1) fixes each of R,L,S and preserves the marked length and the target.

For u≥0 the positive core Pᵢ starts with an upper run and ends with a lower run. Multiplication at the two ends gives the following positive-core forms, with signs understood projectively:

* Vᵢ₀=(L⁴PᵢRL) S⁻¹.
* S Vᵢ₁ S = −R L³Pᵢ R.
* S Vᵢ₂ = L R L³Pᵢ L.

The first has exact distance 16j+1 by the preceding core count. In the middle row the positive core has 12j−1 letters and 2j lower runs, begins and ends upper, and both outside rotations add one. The third has 12j letters and 2j+1 lower runs (the terminal L merges), starts lower, and the outside left rotation saves one. In the boundary case i=j−1 put Pᵢ=L⁻³P′ with P′=R L² Bᵛ R²L⁴ Bᵛ. Its two positive cores above become R P′ R and L R P′ L. Here P′ has 12j−3 letters and 2j lower runs. The same two core counts and distances follow. Each projective shortest spelling involves a rotation, since none of these nontriangular matrices is a pure translation. Therefore the claimed signed integral lengths agree with their projective lengths.

The diagonal sign patterns of Vᵢ₀, Vᵢ₁, Vᵢ₂ are (−,+),(+,+),(+,−), respectively; τ interchanges the first and third patterns. All cases within one pattern may be conjugated by the same R-power to the middle pattern. The possible middle positive strings are Aᵢ=R L³Pᵢ R, their letterwise reversals, and the boundary A*=R P′ R and its reversal. The generic strings are distinct by the position of their first R⁴ run. After deleting the outside R's, L³Pᵢ has its first non-three run of type R⁴, whereas its reversal has its first non-three run of type L⁴. Thus no generic string equals a generic reversal. Every generic or reversed generic string has first and last upper runs of length one. The boundary A* begins with R² and ends in R, and its reversal begins with R and ends in R². By uniqueness of the positive L,R word these are all distinct. This proves the count 6(j−1)+4.

The standalone verify-third-translation-multiplicity.mjs independently constructs the actual signed matrices, verifies determinant and residue, computes exact projective lengths by the integer Euclidean algorithm, and checks all distinctness. Its default j=2,…,52 checks 8,160 distinct within-level candidates, including arbitrary-precision levels well beyond the finite exhaustions below.

## Exact finite distances

The companion integer-congruence census at verify-third-translation-family.mjs exhausts all integral lifts of these original translations up to the given projective length cutoff. It uses the positive integral Euclidean word metric, the uniform entry and cyclic trace bounds, prime-power quadratic roots and CRT, and the symmetry interchanging the two diagonal entries. Its complete signed numerical records are in borel-census/third-translation-family.json. A rotation in any nonpure shortest spelling gives both central lift signs at the same distance. The j=1 exception is the genuinely pure translation T⁴ at n=13; the displayed signed distance there refers to the positive central sign.

| j | nⱼ | positive exponent | exact distance | minimizing integral lifts | enumerated diagonal-normalized nontriangular candidates |
| --- | --- | --- | --- | --- | --- |
| 1 | 13 | 4 | 4 | 1 | 14 |
| 2 | 142 | 47 | 31 | 2 | 309 |
| 3 | 1549 | 516 | 49 | 16 | 8362 |
| 4 | 16897 | 5632 | 65 | 22 | 103159 |
| 5 | 184318 | 61439 | 81 | 28 | 1764770 |
| 6 | 2010601 | 670200 | 97 | 34 | 14045829 |

At j=6 the four disjoint residue lanes of |W₂₁|/n modulo four examine 3,447,276, 3,875,555, 2,308,393 and 4,414,605 candidates. They find 0,12,0,22 minimizing full matrices respectively. The total is 14,045,829 candidates and 34 minimizers. Source 043a84dee47ee174aaa65ec8bbec90a935d844ab contains the original dyadic Hensel engine. Here each parity of n is allowed and all raw minimizing witnesses are checked by exact BigInt determinant and congruence. Run node verify-third-translation-family.mjs 6 to reproduce all four lanes; a second argument 0,…,3 restricts to one.
