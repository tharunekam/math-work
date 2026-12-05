# Complete Sidon graphs in consecutive cyclic groups

Let n≥2. There exists a map f : ℤ/(n−1) → ℤ/n whose graph is Sidon in the product group if and only if n is prime or n∈{4,6}. We impose no injectivity assumption on f. The purpose here is to distinguish the exact obstruction from the partial-graph question relevant to the lower estimate in Erdős 30. The even-order proof below is a direct counting argument. No priority claim is made.

## Derivatives and the odd case

Write q=n−1 and Dₐ(x)=f(x+a)−f(x). The graph is Sidon precisely when Dₐ is injective at each a≠0: equality of two derivatives is equality of nonzero directed graph differences with the same first coordinate. Each derivative takes q distinct values and omits one value in ℤ/n. Telescoping over x gives ΣₓDₐ(x)=0. Thus the missing value is always σ=Σ_{b∈ℤ/n} b, equal to zero for odd n and to n/2 for even n.

For odd n, every nonzero-lag derivative excludes zero, so f is injective. Its graph realizes each ordered difference (a,b) with a≠0 and b≠0 exactly once. Jungnickel and de Resmini's theorem on abelian direct-product difference sets forces n to be a prime power and the order-n factor to be elementary abelian. Since that factor is cyclic, n is prime. For each odd prime n choose a primitive element g in the prime field and put f(x)=gˣ. For a≠0 the derivative (gᵃ−1)gˣ takes all nonzero values. [Rubio–Torres, Propositions 15 and 22 and Theorem 23, with the original difference-set theorem cited there](https://arxiv.org/abs/2210.16661)

## Exact multiplicities when n=2m

Write c_y for the number of occurrences of y in the outputs, and C(z)=Σ_y c_y c_{y+z}. For each of the 2m−2 nonzero domain lags, all output differences except m occur once. Adding the 2m−1 diagonal pairs at zero yields

    C(0)=4m−3,     C(m)=0,     C(z)=2m−2 for z≠0,m.

No two occupied outputs are antipodal. If t is the number of occupied outputs, t≤m and Σc_y=2m−1. Moreover Σc_y(c_y−1)=2m−2. For a positive integer c, c(c−1)≥2(c−1), with equality only at 1 or 2. Therefore

    2m−2 ≥ 2(2m−1−t) ≥ 2m−2.

Exactly m outputs occur. One occurs once, all others twice. Translate outputs to make the singleton zero. Their support S is then a transversal for the m antipodal pairs and c=2·1_S−1_{0}. Put I(z)=|{y∈S : y+z∈S}|. Expanding C(z) at z≠0,m gives

    4 I(z) − 2(1_S(z)+1_S(−z)) = 2m−2.                    (1)

## Even m

The right side of (1) is 2 mod 4. Exactly one of z,−z belongs to S, and I(z)=m/2 for all z≠0,m. Define a(x)=1 for x∈S and −1 otherwise, viewed as a function on ℤ/(2m). Then a(x+m)=−a(x).

For any integer r with 1≤r<m, among x=0,…,m−1 the equation a(x+r)=a(x) holds exactly I(r) times. Each such x represents one pair indexed by the unique member of S in {x,x+m}. Thus m/2 of the signs a(x+r)a(x) are negative. Their product is both (−1)^{m/2} and (−1)^r, the latter because shifting a half-period by r gives exactly r sign flips. If m>2, using r=1 and r=2 gives opposite products. Hence the only possible positive even m is 2.

## Odd m

Now (1) says 1_S(z)=1_S(−z). Also 0∈S and m∉S, so S=−S. Write b(x)=Σ_{y≡x mod m}(−1)^y c_y on ℤ/m; parity is well defined modulo 2m. Since m is odd and S is a transversal with singleton zero, b(0)=1. The symmetry of S and of c makes b(−x)=b(x).

For any shift r modulo m, Σₓ b(x)b(x+r) is the signed sum of C(z) over the two lifts z≡r mod m, with coefficient (−1)^z. Their parities are opposite. At nonzero r their C values both equal 2m−2, so the sum is zero. At r=0 the lifts are zero and m; the sum is 4m−3.

Let B be the real m×m circulant matrix Bᵢⱼ=b(j−i). It is symmetric, and its autocorrelations give B²=(4m−3)I. The common row sum s=Σb(x) is an integer, so s²=4m−3. Write t=|s|>0. Every eigenvalue is +t or −t. Since the diagonal entries equal one, tr(B)=m is an integer multiple of t. Hence t divides m and also 4m−t²=3. The possibilities t=1,3 give m=1,3. This excludes every remaining even order except n=2,4,6.

## Witnesses and the partial-graph target

At n=2 use f=(0), at n=4 use f=(0,1,1), and at n=6 use f=(0,1,−1,−1,1). Direct evaluation verifies that the derivatives at all nonzero lags omit precisely n/2 and have distinct values. The finite companion also backtracks over all maps normalized by f(0)=0 through n=10 using only distinct directed differences, and tests all singleton-normalized possible even-order multiplicity profiles through n=28. These are checks of the formulas and boundary cases. [Independent replay](verify_complete_sidon_graph.py) · [Output](complete-sidon-graph-replay.json)

For a partial domain X⊂ℤ/(n−1), derivative injectivity on {x∈X : x+a∈X} at each a≠0 still suffices for a Sidon graph, without any injectivity requirement on f. Take d=(n−1)−|X| and C=(ℤ/(n−1))∖X. At lag a the number of defined derivatives equals (n−1)−2d+|C∩(C−a)|. Thus 1+2d−|C∩(C−a)| values are missing from the full order-n codomain. If f is also injective, zero is always missing, giving exactly 2d−|C∩(C−a)| missing nonzero values and d(2n−3−d) missing pairs among differences with both coordinates nonzero. For general f the total missing among all differences with nonzero first coordinate is (n−2)+d(2n−3−d). These formulas isolate the subpower-defect case from the exact obstruction.

Since n and n−1 are coprime, CRT identifies the product with the cyclic group of order n(n−1). Lifting each point to one period gives |X| distinct integer Sidon marks in [1,n(n−1)]. For each N choose n with n(n−1)≤N<n(n+1); then √N<n+1 and h(N)≥n−1−d>√N−d−2. Therefore a family with d(n)=n^{o(1)} for all sufficiently large n would give the lower half of the registered Erdős 30 estimate for all large N. The exact classification supplies no such partial family.
