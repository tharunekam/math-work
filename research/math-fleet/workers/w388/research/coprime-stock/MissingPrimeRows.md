# Missing prime rows amplify survivor abundance

Let $n>0$ have at most k prime factors, let $r\ge0$, and let $S$ be the surviving offsets coprime to n in any interval of length $h(k+r)$. Let T be any set of $t\le r$ distinct primes not dividing n. Then the exact integer inequality
$$|S|\prod_{p\in T}(p-1)\ \ge\ (r-t+1)\prod_{p\in T}p$$
holds. For a single missing p this says $|S|\ge\lceil pr/(p-1)\rceil$.

Keep the original shift modulo n. Choose a residue independently and uniformly at each p in T. Each old survivor avoids every selected row with probability $\prod_{p\in T}(1-1/p)$. Thus some choice leaves at most $\lfloor |S|\prod(1-1/p)\rfloor$ survivors. The Chinese remainder theorem realizes this choice by a shift congruent to the original one modulo n. Choose a representative large enough that every surviving integer is at least two. If the displayed inequality failed, the number left would be at most $r-t$. Take one prime factor of each and adjoin these to n and the primes in T. The final modulus has at most $k+r$ distinct prime factors and the whole interval is covered. This contradicts the attained signed-interval Jacobsthal bound. The argument allows arbitrary original shifts and gives the preceding no-free-pair obstruction in the minimal case.

Take $r=k$ and all missing primes $p\le k$ for T. For all sufficiently large k, $t\le\pi(k)=o(k)$. Mertens's product theorem yields
$$|S|\ \gg\ k\log k\prod_{p\mid n,\ p\le k}(1-1/p)\ \ge\ k\log k\,\frac{\varphi(n)}{n}.$$
This is uniform over n with at most k prime factors. Combining full blocks with the [accepted signed saving](https://github.com/tharunekam/math-work/pull/391) gives
$$\#\{1\le j\le H:\gcd(a+j,n)=1\}\ \gg\
\frac{H(\log k)^{1.157}}{k}\prod_{p\mid n,\ p\le k}(1-1/p)$$
for $H\gg k^2/(\log k)^{0.157}$. Constants in the symbols are absolute for sufficiently large k. A prime-sparse small-factor support improves the generic bound by its missing Euler factors. The finite base abundance is under registered-pin verification, the closed signed exponent has its own donor-pin receipt, and this weighted refinement is a paper deduction.
