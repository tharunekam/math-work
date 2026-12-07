# Coprime abundance at a genuine Jacobsthal length

Write h(k) for the registered signed-interval Jacobsthal function of Erdős 970. For every positive modulus n with at most k prime factors, every interval of h(k+r) positive consecutive sites contains at least r+1 integers coprime to n. This also holds for natural starting point zero. No restriction is placed on the size of n.

To prove it, translate the interval by a multiple of n so its first site is at least 2. If at most r sites survive, choose one prime factor from each of the translated surviving integers. Multiply n by these primes. The enlarged positive modulus has at most k+r distinct prime factors. The translated interval now has no site coprime to that modulus, contradicting attainment of h(k+r). The new primes may repeat, which only reduces their required count. The supplied Lean source proves the finite enlargement, applies the exact signed definition, and calls the previously verified `WheelPrimeCompression.jacobsthal_attained`.

Partitioning a longer interval into full blocks gives the pointwise bound
$$\#\{1\le j\le H:\gcd(a+j,n)=1\}\ge
(r+1)\left\lfloor H/h(k+r)\right\rfloor.$$
The integer inequality holds uniformly in the phase and modulus. The floor eliminates any positivity claim below one block.

In particular, the [accepted signed logarithmic bound](https://github.com/tharunekam/math-work/pull/391) from François Brunel's source and the OpenAI Jacobsthal estimates gives the following paper consequence. There are absolute c,C>0 such that for all sufficiently large k, uniformly in n and a, if
$$H\ge C k^2/(\log k)^{0.157},$$
then at least $cH(\log k)^{0.157}/k$ sites remain. Take r=k, use $h(2k)\le C_0 k^2/(\log k)^{0.157}$ and $\lfloor v\rfloor\ge v/2$ for $v\ge1$. Arbitrary prime residue assignments follow by CRT translation. Taking n to be the primorial through x and using the prime number theorem gives, for $H\gg x^2/(\log x)^{2.157}$, a uniform lower bound $\gg H(\log x)^{1.157}/x$ for the surviving positions after arbitrary residue choices at every prime up to x. The finite Lean gate uses the registered 4.33.1 definitions. The analytic exponent is the separately archived 4.34.1 theorem; their combined asymptotic statement is at paper level here.

A finite refinement explains equality: if there are exactly r+1 survivors with r≥1 and two survivor offsets differ by a positive multiple of a prime p not dividing n, translate the entire original interval by a multiple of n making those two sites divisible by p. Choose a sufficiently large such translate, and assign one prime factor to each of the other r−1 survivors. This contradicts h(k+r). Consequently every pairwise survivor difference is supported only on primes dividing n. In particular every prime at most r must already divide n, since two among r+1 offsets coincide modulo that prime. This last paragraph is a written CRT deduction. Historical priority of the reformulation has not been assessed.
