# The full power of two in the A203529 denominator

Let $C$ contain the first $n$ positive nonprimes, including $1$. Then
$$
 v_2\!\left(\prod_{a<b\in C}(a+b)\right)\ \ge\
 v_2\!\left(\prod_{j=0}^{n-1}j!\right)
$$
for every $n\ge1$. The proof below uses a finite exact check for cutoffs below $2^{16}$. The divisibility at odd primes remains open.

## Removing the primes from an interval

Put $X=\max C$. Let $T$ consist of the $P$ primes at most $X$, so that $n=X-P$. Write $s(k)$ for the number of ones in the binary expansion of $k$ and $S(n)=\sum_{0\le j<n}s(j)$. Legendre's formula $v_2(k!)=k-s(k)$ gives the denominator valuation $\binom n2-S(n)$.

Start with all pairs in $[1,X]$. Their total valuation is
$$
 F_X
 =\sum_{j=1}^X v_2\!\left(\frac{(2j-1)!}{j!}\right)
 =\binom X2-X+s(X).
$$
Indeed $s(2j-1)=s(j-1)+1$, so the digit terms telescope. The row incident to a prime $t\in T$ contributes
$$
 R_t=\sum_{1\le j\le X,\ j\ne t}v_2(t+j)
     =X-s(X+t)+s(t)-1-v_2(t).
$$
Subtract all the $R_t$ and add back the prime–prime pairs, each of which was subtracted twice. For $X\ge2$ exactly one removed prime is even, namely $2$. Every pair of odd primes gives at least one factor of two. Thus the add-back contributes at least $\binom{P-1}{2}$ and $\sum_{t\in T}v_2(t)=1$. Subtracting the denominator valuation now gives
$$
 \Delta_2\ge S(n)-X-P+2+s(X)
                 +\sum_{t\in T}\bigl(s(X+t)-s(t)\bigr).
$$
Since $s(X+t)\ge1$, it suffices to prove
$$
 L(X):=S(n)-X+2+s(X)-\sum_{t\in T}s(t)\ge0.
$$

## Uniform tail

For $X\ge2^{16}$, the residues coprime to $210$ give
$$
 P\le 4+48\lceil X/210\rceil\le 52+(48/210)X\le X/4.
$$
Here the four exceptional primes are $2,3,5,7$ and there are $48$ reduced residues modulo $210$. Set $b=\lfloor\log_2X\rfloor$. We obtain $n\ge3X/4$, $\lfloor\log_2 n\rfloor\ge b-1$, and $\sum_{t\in T}s(t)\le X(b+1)/4$.

For $h=\lfloor\log_2n\rfloor$, the count of ones in bit position $i$ across $0,\ldots,n-1$ is at least $(n-2^i)/2$. This follows by considering the final incomplete period of length $2^{i+1}$. Summing over $0\le i<h$ gives
$$
 S(n)\ge\frac{hn-(2^h-1)}2\ge\frac{n(h-1)}2
       \ge\frac{3X(b-2)}8.
$$
Consequently $L(X)\ge X(b/8-2)+2+s(X)\ge0$ because $b\ge16$.

## Finite initial interval

The companion program uses the sieve of Eratosthenes. For each nonprime cutoff $X\le64$ it adds the exact valuations of the new row and the new denominator factorial. For $65\le X<2^{16}$ it computes the displayed integer $L(X)$ cumulatively. Running the script with ordinary Python integer arithmetic checks every cutoff and exits on the first negative gap. The script also covers the exceptional singleton $C=\{1\}$ directly. [Finite check](check_binary_initial_range.py)

This is a written result with a reproducible finite calculation. It has not been formalized in Lean or submitted as a resolution of A203529. [Original conjecture](https://oeis.org/A203529)
