# The shifted gcd of a prime successor on a long interval

This is a sector estimate for Erdős 50. The short-offset sector is open. Throughout A is squarefree, x is fixed in (0,1), R=φ(A)/A>x, T=(R−x)⁻¹, Q=RT=1+xT, and L=log T. Suppose ω(A)≤3L/log L. Let Z be the product of independent marks on the primes l|A, with probability 1/(l−1) at l. In particular 2 is always marked when it divides A.

For fixed a>7/12, uniformly for T^a≤D≤T and all functions |F|≤1 on divisors of A, the sum of F(gcd(A,p−1)) over Q<p≤Q+D is (E F(Z)+o(1))D/L. In particular the empirical probability law converges in total variation to this moving product law. For any fixed a>0, for 0≤F≤1 the upper bound is (2 E F(Z)+o(1))D/log D. The upper bound also holds for K≤D≤T whenever (log K)/(L/log L)→∞. Both errors are absolute. The model mass at 1 is θ=∏(l−2)/(l−1)=R ∏(1−1/(l−1)²)≤x+1/T.

## Truncation, uniform sieve and short-interval asymptotic

Keep the primes l≤Y=L/√log L. In the K version use Y=√((L/log L)log K). A mark above Y has probability O(ω(A)/Y)=o(1). Its empirical count has the same order relative to D/log D, up to o(1): for Y<l≤√D use Brun–Titchmarsh in the progression 1 mod l. For l>√D the bound D/l+1 costs at most ω(A)(√D+1). The product B of the retained primes satisfies log B=O(Y)=o(log D), by the elementary Chebyshev bound. The interval consists of primes larger than every retained prime for all sufficiently large T. Averaging over reduced residue classes mod B induces precisely the truncated model by CRT. Brun–Titchmarsh gives at most 2D/(φ(B)log(D/B)) per reduced class. Multiplication by the nonnegative test and restoration of the tail prove the upper statement.

For the asymptotic fix a cutoff J in the number of simultaneous marks. For up to J+1 retained primes the joint event has modulus d≤L^(J+1). The short-interval Siegel–Walfisz estimate gives (1+o_J(1))D/(Lφ(d)) for its count uniformly in the tuple, including d=1. Use a smaller fixed exponent strictly between 7/12 and a when comparing D to Q. Prime powers are negligible in this range, even after multiplying the error by a fixed power of log T. The sum of mark probabilities is ≤−2 log x, since 1/(l−1)≤−2log(1−1/l). On the Boolean lattice the multilinear coefficient at U has modulus ≤2^|U| for |F|≤1. The truncated expectation through degree J thus differs by o_J(1) between the two laws after normalization. For N marks the omitted pointwise error vanishes for N≤J. Otherwise it is at most (1+3^(J+1)) binom(N,J+1), by comparing the lower binomial coefficients with binom(N,J+1)binom(J+1,k). The factorial moment bound for either law is (1+o_J(1))(−2log x)^(J+1)/(J+1)!. First let T increase, then J. Restore the omitted large primes. This proves uniformity even for signed tests chosen separately for each A.

The upper estimate uses Montgomery and Vaughan, *The large sieve*, Theorem 2. The asymptotic uses Kanigowski, Lemańczyk and Radziwiłł, *Prime number theorem for analytic skew products*, Proposition 9.4.

https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf  
https://par.nsf.gov/servlets/purl/10557197#page=71

## Weighted genuine successors

Use the cylinder bound and height assumptions of the parent-row notes. Write h=log A/L and V_j(A)=h^j T/(A L²), for a fixed nonnegative integer j. If p=Q+v, T_(Ap)=pT/v. For a genuine successor require p>P⁺(A). If T<X, the horizon T_(Ap)≤X is v≥TQ/(X−T). Fix 7/12<a<b≤1 and take U=max(T^a,P⁺(A)−Q,TQ/(X−T)), V=T^b. Ignore an empty interval. For U<v≤V the ratio of the child weight to V_j(A) is exactly
(1+log p/log A)^j (L/log(pT/v))^(j+2)/v.
The normalized sum with the test F is
(1+1/h)^j E F(Z) ∫_[log U/L,b] (2−u)^(−j−2) du + o(1).
A single endpoint allowed by the horizon changes this by O(1/U) when it is large; the strict largest-prime test still applies. Indeed log p=L+O_x(1) and h is bounded away from zero by the parent cylinder estimate. Replacing the two smooth logarithmic factors has absolute cost o(1) by the sieve bound on total weighted mass. Partial summation against the positive kernel (2−log v/L)^(−j−2)/v gives the formula. Uniform absolute o(D/L) counting errors integrate to o(1), including clipping at U. With 0<a<b≤1 and nonnegative F, the same argument and the sieve upper bound give at most
2(1+1/h)^j E F(Z) ∫_[log U/L,b] du/[u(2−u)^(j+2)] + o(1).
For this upper version the kernel decreases for all sufficiently large T. Partial summation of D/log D also has derivative (1−1/log D)/log D and boundary clipping contributes O(1/L), so the stated upper bound remains uniform. For coprime successors and a>2x the latter main contribution is at most the factor 2x/a of the unmarked continuous comparison, up to an absolute o(1). If x≥1/2 this last choice of a<1 is unavailable.

Under the finite-positive-derivative cylinder hypothesis the existing factorial-tail bound discards the parents of rank above 3L/log L at summable cost. On rank-bounded eligible parents the total parent weight is O(1+S_j), so the uniform errors sum to o(S_j) when S_j diverges. The result preserves the genuine child and horizon restrictions. It does not estimate the remaining short offsets and does not prove the original derivative assertion.
