# Every solid interval through 13R/3, and independent signed edits

**Theorem.** For every positive integer R and every integer endpoint R≤U≤⌊13R/3⌋, the exceptional exponent set T=[R,U] cannot satisfy W₁(S)=W₃(T) for any finite set of positive ordinary exponents S. There are no restrictions on the height, cardinality or parity of S. Both interval endpoints vary independently. In particular, when U−R is even and ≥2, this eliminates an odd, adjacent family in the original registered OEIS A359795 remainder (exponent e corresponds to the canonical index i=e−1).

The proof also gives an infinite set of noninterval supports. Let R≥75, M=2^R, T₀=[R,4R], and write ΣE for the sum of the exponents in E. Suppose T agrees with T₀ below 3R and the finite signed mask
Z=Σ_(e∈T minus T₀)2^(e−3R)−Σ_(e∈T₀ minus T)2^(e−3R)
is expressible as J signed powers of two with nonnegative exponents. Then a collision is impossible if

    ΣT−ΣT₀ + 1152 R J + log₂((|T|+2)!) ≤ (3/2)R²−5R.        (1)

For example, for R≥8192 any ⌊R/1024⌋ or fewer independent membership decisions may be changed in [3R,5R]. Supports extending much farther are possible under the same exponent-sum budget, including a single new mark of order R². Signed powers measure complexity of an edit rather than its population: toggling one entire new interval may have thousands of marks but needs only two powers.

The fourth-order and adjacent-moment groundwork and @kamijyojapan's registered predecessor retain their original credit. Earlier narrow single-run results and the [R,4R] case are predecessors; the latter is proved in [SymbolicPeriodicLayers.md](SymbolicPeriodicLayers.md), exact commit b14f1f6790e5e7d758fc1055335b7692ca7783ab. The present paper covers the full two-parameter cone and arbitrary signed edits. It does not close an unrestricted registered statement or claim an official checker verdict.

## 1. The exact prefix and two area bounds

Define W_d(E)=Σ_j (d)^rising_j e_j(2^e:e∈E), where e_j is elementary symmetric. Adding a new ordinary mark e changes W₁ by 2^e W₂(old), and W₂(old) is odd. Thus the congruence to W₃(T) forces a unique ordinary prefix modulo each 2^D, obtained by deciding the bits in order. When T is nonempty the first exponents agree. For n=|T|, the top exceptional term is ((n+2)!/2)2^(ΣT). The full moment is less than twice its top term: in the complementary expansion the jth reciprocal elementary sum is divided by (n+2)↓j≥3^j; the reciprocal weights have sum <1, so the normalized total is ≤exp(1/3)<2. A forced ordinary subset of c marks and area A implies W₁≥c! 2^A even when further marks exist.

Let A₄ and A₆ be the sums of baseline forced ordinary exponents below 4R and 6R. For all R≥75,

    2(A₆−ΣT₀) ≥ 3R²−10R,             2A₄ ≥ 9R²−20R.          (2)

In the three baseline words [3R,4R),[4R,5R),[5R,6R) the maximum zero/one run lengths are 9/10 per word. In [2R,3R),[3R,4R) they are 2/5 per word. Thus joined runs are at most 30, respectively 10; in just the final two words every one-run has length at most 20.

Here is a second, self-contained symbolic certificate of these facts. On R≡r mod60, generate tentative periodic descriptions for the five words at [kR,(k+1)R), k=1,…,5, from a direct raw lift at R=600+r. This last step only proposes words. Their proof uses identities of rational polynomials, with no extrapolation assumption. Each word has a preperiod u≤75 and a period v dividing 60. Its jth power sum in normalized coordinates, for R≥u, is an exact polynomial a+b M^j. If H is the preperiod dyadic j-power sum, C is the single-cycle j-power sum (normalized at its own start), s=(r−u) mod v, and E is the first s places of that cycle, put V=2^(jv)−1. Then

    a = H−2^(ju) C/V,        b = (C/V+E)/2^(js).

Here E also denotes its j-power sum. The formulas sum a finite geometric progression. Both reduced denominators are odd, as the code verifies. Sum after multiplying each word by M^(kj). For the input T₀ the power sum is M^j((2M³)^j−1)/(2^j−1). To evaluate the moment modulo formal M⁶ without any division by 2, use N₀=1 and the integral Newton recurrence
N_k=Σ_(i=1)^k (−1)^(i−1) ((k−1)↓(i−1)) P_i N_(k−i), giving N_k=k!e_k.
The respective multipliers of N_k are 1 and (k+1)(k+2)/2. Terms k≥6 vanish. For each of the 60 phases the verifier proves equality of all six coefficients, 360 exact rational identities. Hence the proposed words are the true uniquely forced prefix for every R in the progression.

The number of marked positions in each word is affine in R on a progression, and their exponent sum is quadratic, by summing the repeated arithmetic progressions. Start each phase at its first s≥75 and write R=s+60t. Evaluation at t=0,1,2 therefore determines the exact binomial-basis coefficients, rather than conjecturing the degree from data. The coefficient minima across all phases for 2(A₆−ΣT₀)−3R²+10R are (1187,1986,960), and for 2A₄−9R²+20R are (7386,15360,8400). They multiply 1,t,binom(t,2), respectively. The word-run bounds follow by scanning each finite preperiod and two full copies of its cycle; each of the relevant cycles has both bits.

## 2. Response to a signed high edit

Suppose changes occur only at e≥H. Modulo 2^(2H), terms with two high exponents vanish. The lower H bits of the two exceptional inputs agree, hence so do those of their forced ordinary outputs. Using the ordinary and exceptional one-mark insertion formulas gives the exact difference of their normalized words on [H,2H):

    Y'−Y ≡ (3 W₄(T₀)/W₂(S₀)) Z_H       (mod 2^H),             (3)

where Z_H is the signed exceptional mask normalized at H and S₀ is the baseline ordinary prefix. The cofactors are initially computed using the low common marks; restoring baseline high marks does not change them modulo 2^H. W₂ is an odd unit.

For H=3R the cofactor equals C=3+6M−12M² modulo M³; for H=2R reduce C modulo M². For R≥2 put x=2M³−1, the normalized baseline input mask, and b=M−3, the first ordinary word. The second elementary sums of their individual dyadic weights are e₂(x)=(4M⁶−6M³+2)/3 and e₂(b)=(M²−9M+20)/3. Consequently W₄(T₀)≡1−4M+(40/3)M². The second ordinary word satisfies Y≡(3x−b)/M+12e₂(x)−2e₂(b)≡−19/3 mod M. Thus W₂(S₀)≡1+2Mb+M²(2Y+6e₂(b))≡1−6M+(88/3)M² mod M³. Division and multiplication by 3 give C.

Two elementary binary carry bounds will be used. For an L-bit baseline word whose constant runs have length ≤A, adding K signed powers modulo 2^L can change at most K(A+2) bits. Merge same-sign powers at the same position, cancel opposite signs, and discard overflow; this leaves at most K nonzero digits a_i∈{−1,1}. The recurrence c_(i+1)=floor((w_i+a_i+c_i)/2) keeps carries in {−1,0,1}. At positions without a digit, positive carry propagates only through original ones and negative carry only through original zeros, changing at most A+1 following positions until it dies. Add the active positions themselves.

For a one-sided lower bound, if the original one-runs have length ≤B, adding p positive and q negative powers loses at most p(B+1)+q marked bits. Perform all positive additions together after merging duplicates. On unaffected original-one positions a carry can persist for at most B positions, and only p active positions can initiate it. Then subtract each remaining negative power: a borrow loses at most one current one, whether or not it wraps. These bounds apply to any suffix when changes below that suffix are zero.

For the general signed case H=3R, C has six signed binary atoms. The number of changed ordinary bits is at most 6J(30+2)=192J; the area loss is at most 1152RJ. Inequality (2) and the strict exceptional upper bound from Section 1 prove (1). For the independent toggles, ΣT−ΣT₀≤5R·⌊R/1024⌋, J≤⌊R/1024⌋ and n+2≤4R.

## 3. All interval endpoints at large R

For T=[R,U] its physical mask differs from that of T₀ by exactly 2^(U+1)−2^(4R+1), regardless of the order of the endpoints. Hence when 2R≤U<3R its forced mask through D=4R is the baseline plus C times this difference modulo 2^D; when U≥3R the same holds through D=6R. For R≥8192 and n+2≤4R, log₂((n+2)!)≤4R log₂(4R)≤R²/64: on [8192·2^k,8192·2^(k+1)] one has log₂(4R)≤16+k≤32·2^k≤R/256.

**2R≤U<3R.** Use D=4R. The multiplier modulo M² has four atoms, and the endpoint difference two. At most 8(10+2)=96 bits change. The forced area is ≥(9/2)R²−394R; ΣT≤4R²+2R. This clears the factorial allowance.

**3R≤U<4R.** Only four positive atoms (from the moving endpoint) and at most six negative atoms remain below 6R; the positive atoms from the fixed endpoint’s −12M² correction are already above the cutoff. With B≤30 at most 130 ones are lost. The area is ≥ΣT₀+(3/2)R²−785R, whereas ΣT≤ΣT₀. This suffices.

**4R≤U≤⌊13R/3⌋.** All changes occur in [4R,6R), with at most four positive and four negative atoms and B≤20, hence at most 88 lost ones and area loss ≤528R. Putting s=U−4R≤R/3, the additional exceptional area is 4Rs+s(s+1)/2≤25R²/18+R/6. The final margin is at least (1/9−1/64)R²−(533+1/6)R, positive for R≥8192.

**R≤U<2R.** This direct bound already works for R≥8. Write n=U−R+1≤R. Every nonlinear term is divisible by 2^(2R+2): two distinct marks give valuation ≥2R+1 before multiplying by the even second factorial coefficient; higher terms also suffice. Therefore the forced ordinary mask below 2R+2 is exactly M·3(2^n−1), which fits there. If n=1 it already contains R and R+1 and overshoots 1+3M. For n≥2 its relative indices are 0,2,…,n−1,n+1, with cardinality n and area gain n. For n≥6, 2^n>(n+2)(n+1), starting at 64>56, so even its top term wins. For n=2,…,5 any further ordinary mark is ≥2R+2 and gives the same contradiction. If exactly n ordinary marks occur, the ratio of the two top terms is 2^(n+1)/((n+1)(n+2)) = 8/12,16/20,32/30,64/42. Each full moment divided by its own top term is in [1,65/64), since the reciprocal mass is <2/M≤1/128. None of these ratios can be corrected to 1.

## 4. Closing the entire finite boundary

The companion standalone JavaScript uses only BigInt and ordinary exact small-integer operations. For R=1,…,8191 there are 111,839,914 endpoint pairs. It partitions them exhaustively:

| Reason for exclusion | Pairs |
|---|---:|
| Direct first-word theorem | 33,550,308 |
| One lower area bound covers the complete endpoint band at that R | 77,875,721 |
| Exact sparse-carry area and cardinality comparison | 413,840 |
| Full integer greedy overshoot | 45 |

For each band and R the code first uses the area/count losses 96, 130, 88 above, with the largest exceptional area and cardinality in the band. When it needs an exact word, first subtract the fixed C·2^(4R+1) and precompute the next one and zero in that word at every position. Visit the at most six moving signed atoms in increasing order, propagating the single carry between atoms: positive carry flips all intervening ones up to the next zero, negative carry flips the zeros up to the next one. A closed sum of consecutive exponents gives every area change. This includes wrap at the cutoff. With c forced marks and area A the integer test is A−ΣT≥max(0,n+2−c)⌈log₂(n+2)⌉, implying c!2^A≥(n+2)!2^(ΣT). The 45 remaining pairs use the full positive integer target, raising the ordinary prefix by 2^e W₂(old) at e=v₂(target−W₁(old)); all strictly overshot, in 426 total additions. The largest R needing this fallback was 38, at U=164. The report lists every such pair.

The verifier additionally rechecks each of the 8,117 baseline word guesses at R=75,…,8191 directly by the integral Newton formula modulo the actual integer 2^(6R), independently of the 360 polynomial identities. Below 75 it performs the literal raw bitwise lift. It compares 1,921 endpoint words and their sparse-oracle counts/areas and 1,088 noninterval multiedits against an independently decoded true moment, and checks 151,544 signed carry perturbations. The unbounded conclusion uses the analytic argument above; these finite rows close all the omitted boundary widths. No separate hosted job or duplicate signed intake was created.
