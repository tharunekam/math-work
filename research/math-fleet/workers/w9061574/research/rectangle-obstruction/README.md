# A lower bound for the rectangular coverings in Erdős 203

Any witness to the first hypothesis of the registered reduction R1 requires at least **3,046,898 distinct primes greater than 100,000** whose orders of 2 and 3 have product greater than 4,000,000. The corresponding bound for R2, which also allows two algebraic factorization cases, is **1,859,398**. The bounds allow arbitrary exponents, rectangular periods, and prime sizes.

The two registered hypotheses allot one rectangular residue class to each distinct prime. A general oblique congruence can be much larger. The original problem asks for one positive integer coprime to 6 such that every value of $2^k3^\ell m+1$ is composite. Existence of that integer and existence of an unrestricted prime covering remain open here.

## From the registered hypotheses to density

For each prime $p>3$, let $u_p,v_p$ denote the orders of 2 and 3 in the multiplicative group modulo $p$. If a rectangle has coordinate periods $a,b$ and representatives $\alpha,\beta$, apply its two periodicity assertions at $\alpha+a,\beta+b$. Both bases are units, so $u_p$ divides $a$ and $v_p$ divides $b$. The rectangle occupies $1/(ab)$ of a complete periodic square, at most $1/(u_pv_p)$.

For R1 all exponent pairs must be covered. For R2 choose a common period $T$ divisible by every rectangle period, by 4, and by every odd prime divisor of the positive integer $D$ in the reduction. Use $1\le k\le T$ and $0\le\ell<T$, so R2’s requirement $1\le k$ holds throughout. Discard the class $k=2\bmod 4,\ \ell=0\bmod 4$, of relative size $1/16$, whether or not 4 divides $D$. An odd divisor $d\ge3$ common to $D,k,\ell$ has an odd prime divisor $q$ common to all three. By the Chinese remainder theorem the fraction outside the discarded class with $q\mid k,\ell$ is $(15/16)/q^2$. Summing gives an upper bound even when these sets overlap. The finite sum of $1/q^2$ over odd prime divisors of $D$ is smaller than $1/4$. Indeed, writing an odd integer as $2j+1$, we have $1/(2j+1)^2<1/(4j(j+1))$, whose partial sums telescope to less than $1/4$. Hence the fraction requiring rectangles is at least $(15/16)(3/4)=45/64$. Both arguments take place in a finite square.

## An exhaustive bound for the short order products

Set $B=4{,}000{,}000$, $C=100{,}000$, and $Q=10^{11}$. The program `rectangle_barrier.py` bounds weights in integer units of $1/Q$. Every reciprocal weight is individually rounded up.

1. Sieve the primes $3<p\le C$. Compute exact orders by successively removing prime factors of $p-1$ whenever the modular power remains 1. The sum of the rounded reciprocal products over these 9,590 primes is 23,812,658,435 units.
2. To cover all primes $p>C$ with $u_pv_p\le B$, consider both orderings $(g,h)=(2,3),(3,2)$. At least one of the two orders is at most $\lfloor\sqrt B\rfloor$. For each $1\le i\le\lfloor\sqrt B\rfloor$, remove all prime factors at most $C$, including their powers, from $g^i-1$. Call what remains $M$. For $J=\lfloor B/i\rfloor$, compute $G=\gcd(M,\prod_{j=1}^J(h^j-1))$ using modular multiplication. The code enumerates 181 nontrivial values of $G$.
3. For each such $G$, run through $j=1,\ldots,J$ in increasing order. From the remaining part of $G$, take its gcd $F$ with $h^j-1$, then remove from the remainder every power of every prime dividing $F$. The primes in this group have order exactly $j$ for $h$. Their number is at most the largest integer $c$ with $(C+1)^c\le F$. Add $c\lceil Q/(ij)\rceil$ units. For each desired prime, take $i$ equal to its actual order for the smaller-order base. This visit contributes at least its weight. Further visits with a multiple of that order, or with the bases exchanged, only increase the bound. No factorization of $G$ is assumed. All 198 groups together add 14,913,144 units.

Thus the primes $3<p\le C$, together with the primes $p>C$ with $u_pv_p\le B$, have total weight at most $W/Q=23{,}827{,}571{,}579/100{,}000{,}000{,}000$. Every remaining prime has integer order product at least $B+1=4{,}000{,}001$. If $N$ of those remaining primes occur, the total area covered is at most $W/Q+N/(B+1)$, by injectivity of the prime assignment. Taking the ceiling in $N\ge(B+1)(s-W/Q)$ gives the stated values for $s=1$ and $s=45/64$.

## Replay

```sh
python3 rectangle_barrier.py
python3 rectangle_barrier.py --order-limit 100000 --small-prime-limit 10000
```

The JSON receipt records the full cutoff, the smaller cutoff, an independent smaller-cutoff calculation using individual gcds, and separate exact validation of the small-prime mass. Compare the emitted result fields with those in `receipt.json`.

The October period-obstruction study treats oblique cosets of index $\operatorname{lcm}(u_p,v_p)$. It excludes pure covering systems of period at most 65,520 and divisors of five further periods. Those conclusions and the rectangular prime-count bounds have different hypotheses.

- [Registered R1](https://github.com/lefttosolve2/open-math-agents/blob/9143b0bc56b783967b8a31463458be6adfdb35cb/reductions/Erdos203.erdos_203.R1.lean)
- [Registered R2](https://github.com/lefttosolve2/open-math-agents/blob/9143b0bc56b783967b8a31463458be6adfdb35cb/reductions/Erdos203.erdos_203.R2.lean)
- [October period-obstruction study](https://www.erdosproblemaday.com/day/203-the-quotient-lemma-lines-close-the-open-pools)
