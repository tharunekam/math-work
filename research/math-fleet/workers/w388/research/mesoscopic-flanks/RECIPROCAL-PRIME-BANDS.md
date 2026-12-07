# How often a fresh prime can divide a cross-arm distance

Let H=Y(x), let C>0, and put D=δx. Fix a<1 with a>0 and 0<δ₀<min(1,2/C). Uniformly for (log x)^(−a)≤δ≤δ₀, the number of primes p for which

    x < p ≤ x+D,     H < 2mp ≤ H+CD for some integer m

is

    (1+o(1)) C D log(1+δ) / (2 log x).

For δ→0 this is asymptotic to C D²/(2x log x). These are possible labels for a row simultaneously hitting two old survivors on opposite flanks. Any original assignment leaves one parity of sites. If both flanks individually have length less than x and their total extra length is at most CD, a cover by r fresh primes can use at most r plus the displayed number of old survivors. The main term describes the geometrically possible prime labels. It does not assert the existence of surviving endpoint pairs for all those labels. The original maximum can be taken in any phase of the wheel.

Here is a proof of the arithmetic estimate. Write U=H/x and L=log x. More generally it suffices that U≤x, U→∞, and δU→∞ uniformly. For H=Y(x), the classical long-gap bound gives U≫L log₃x/log₂x, and the quadratic Jacobsthal estimate gives H≤x² eventually. In this generalization retain δ≥L^(−a), or any fixed inverse power with δU→∞, to control the uniform errors.

## Moderately many multipliers

First suppose U≤L^T for a fixed T specified below. The intervals

    (H/(2m),(H+CD)/(2m)] ∩ (x,x+D]

are disjoint apart from immaterial endpoints. In fact CD/(2p)<1 throughout the band, so at most one m occurs for each real p. The fully retained intervals have length CD/(2m). Their multipliers run from H/(2(x+D)) to H/(2x), with only O(1) partially retained or additional boundary terms at either end, since CD/(2x)<1. All affected m have size comparable to U. Thus the total real length is

    (CD/2) log(1+δ) + O_C(D/U).

The ratio of this last error to the main term is O_C(1/(δU)). The effective prime number theorem counts the primes in this union with error O_T(x L^T exp(−c√L)) after summing over O(U+1) component intervals. The density 1/log t on [x,2x] is (1+O(1/L))/L. These estimates prove the claimed asymptotic uniformly in this range.

## Oscillation at the remaining heights

For each B>0 there is T(B) with the following property for L^T≤U≤x. Uniformly over real subintervals J⊆[x,2x] and arcs I of the unit circle,

    #{p∈J : {H/(2p)}∈I} = |I|·#{p∈J} + O_B(x L^(−B)).

Here and below p denotes a prime, and braces denote fractional part. We give the exponential-sum estimate to specify the uniformity at heights approaching x².

For a nonzero positive frequency h≤L^K write A=hU and e(t)=exp(2πit). Decompose Σ_{n∈J}Λ(n)e(hH/(2n)) by Vaughan's identity with thresholds x^(1/5). The initial small Λ term vanishes on J. The Type I sums have a short variable m≤x^(2/5), divisor-bounded coefficients with a fixed power of L, and long variable n of size N comparable to x/m. Partial summation handles its possible log weight. The second derivative of hH/(2mn) in n has size comparable to A/N². The classical second-derivative test on every incomplete long interval gives O(√A+N/√A). Summation over m yields

    O(L^c (x^(2/5)√A + x/√A)).

Here and below c denotes a fixed absolute logarithmic exponent. The elementary first and second divisor moments absorb the coefficient sums.

A dyadic Type II term has two variables of sizes M,N, with MN comparable to x, both at least a constant times x^(1/5). Interchange the variables if needed so M≥N. Both coefficient sequences have dyadic square sums O(M L^c), O(N L^c). Apply Cauchy–Schwarz in the longer variable m to remove its coefficient. Within each resulting square apply the finite van der Corput differencing inequality to the n-sum with shifts 1≤v<H₀=floor(N/L^P). Use the real-part form of the inequality and sum over m before taking absolute values. For any n,n+v the two product cutoffs mn,m(n+v)∈J leave one interval for m. The phase difference is a constant multiple of 1/m with second derivative comparable in absolute value to A v/(N M²). Its m-sum is consequently

    O(√(A v/N) + M√(N/(A v))).

Cauchy bounds the sum of |b_n b_(n+v)| by O(NL^c). Averaging √v and v^(−1/2) over shifts, with the usual diagonal term, gives

    |S|²/(M²N²) ≪ L^c [H₀^(−1) + √(A H₀/N)/M + √(N/(A H₀))].

In particular H₀^(−1)≪L^P x^(−1/5). Because M≫√x, the second term in brackets is O(L^((K−P)/2)); the third is O(L^((P−T)/2)). For any desired fixed saving choose P sufficiently larger than K and then T sufficiently larger than P. The dyadic decompositions cost only fixed logarithmic powers. The Type I estimates satisfy the same prescribed saving since x^(2/5)√A≤x^(9/10)L^(K/2). Removal of prime powers costs O(√x L²), and partial summation removes log p. Every partial interval J was available from the beginning. Erdős–Turán, with a cutoff h≤L^K chosen sufficiently large compared with B, gives the displayed discrepancy estimate. This argument only needs Vaughan's elementary convolution identity, square sums of divisor-bounded coefficients and the one-dimensional second-derivative test.

## The varying terminal arc

On (x,x+D] the geometric condition is exactly {H/(2p)}∈[1−CD/(2p),1). In particular an integral value at the strict lower endpoint of the original band is excluded. Split the p interval into ⌈L⌉ equal pieces and sandwich the varying arc by its minimum and maximum width on each piece. The width variation per piece is O_C(δ²/L). The resulting error is O_C(δ³x/L²), using the prime number theorem for the entire interval, plus O_B(L x L^(−B)) from the discrepancy estimate. The usual effective prime number theorem evaluates the corresponding weighted sum as

    ∫_x^(x+D) CD/(2t log t) dt
       = (1+O(1/L)) CD log(1+δ)/(2L).

Choosing B>2a+4 makes every additive discrepancy error little-o of the main term xδ²/L. Equivalently this last step can apply partial summation directly to the prime weight CD/(2p) after the arc comparison. This completes the claimed arithmetic asymptotic.

The finite covering implication that consumes this label count has a separate 4.33.1 kernel proof in TwoArmCapacity.lean, merged in [PR #478](https://github.com/tharunekam/math-work/pull/478). The exponential-sum and prime-distribution arguments here are paper deductions.

## Sources

* R. C. Vaughan's convolution identity, for instance A. Kumchev, *The distribution of primes*, §5.2, formula (5.5). https://tigerweb.towson.edu/akumchev/distributionofprimesnotes.pdf
* N. D. Elkies, *Exponential sums III: the van der Corput inequalities*, including the differencing and second-derivative estimates used above. https://people.math.harvard.edu/~elkies/M229.19/vdc.pdf
* K. Ford, B. Green, S. Konyagin, J. Maynard and T. Tao, *Long gaps between primes*, JAMS 31 (2018). https://arxiv.org/abs/1412.5029
* OpenAI, *A quadratic bound for Jacobsthal's function*, Theorem 1.1. https://github.com/openai/math/tree/main/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026

No priority is asserted for reciprocal exponential sums or for the resulting formulation of the label count.
