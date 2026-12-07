# Exact exponents for unrestricted images of rational polynomial targets

Let $D$ be the absolute adjacent-decimal-difference map. For every $Q\in\mathbb Q[X]$, the set
$$
\{k\ge0: Q(10^k)\in\mathbb N,\quad D(m)=Q(10^k)\text{ for some }m\in\mathbb N\}
$$
is effectively ultimately periodic. The algorithm returns a finite list of isolated exponents and a finite list of arithmetic progressions whose union is the complete set. For an integer-coefficient target polynomial of positive leading coefficient, the more specific argument in the [integer polynomial note](./leading-coefficient-density.md) gives eventual constancy.

In the A087597 application $Q=T(S)$ for a rational polynomial index $S$, where $T(x)=x(x+1)/2$. A rational $m/n$ in lowest terms can have integral $T(m/n)$ only when $n=1$: the numerator $m(m+n)$ has no prime factor in common with $n$. Hence the accepted exponents necessarily have integral index.

## Numerator words of stable shape

A constant target is directly decidable. A polynomial with negative leading coefficient takes negative values at all sufficiently large exponents and has only finitely many nonnegative cases to test, using an ordinary coefficient bound. Otherwise write $Q=P/M$, where $P\in\mathbb Z[X]$ has positive leading coefficient and $M>0$. For large $k$, the ordinary decimal expansion of $P(10^k)$ consists of a fixed leading word followed by finitely many groups
$$
c_i^{\,k-\ell_i}\,w_i,\qquad c_i\in\{0,9\},\qquad |w_i|=\ell_i.
$$
Here $k$ denotes the group width, and the superscript means repetition of the digit. Borrow from low to high. For an interior coefficient $p_i$ with incoming borrow $\beta_{i-1}\in\{0,1\}$ let $z_i=p_i-\beta_{i-1}$. If $z_i\ge0$, use its ordinary spelling $w_i$, pad with zeros and set $\beta_i=0$. If $z_i<0$, take the digitwise nine-complement of the spelling of $-z_i-1$, pad with nines and set $\beta_i=1$. This gives the width-$k$ block $z_i\bmod10^k$ by direct subtraction. The top coefficient after the last borrow is nonnegative; omit it if zero. Taking $k\ge1+\max_i\ell_i$ suffices. Earlier exponents are evaluated literally.

## One finite state reads numerator and quotient

After reading a numerator prefix, keep its long-division remainder $r\bmod M$ and the set $A\subseteq\{0,\ldots,9\}$ of possible last input digits for the quotient digits emitted thus far. Initially $r=0$ and $A$ contains every digit. Upon reading numerator digit $d$, compute
$$
e=\lfloor(10r+d)/M\rfloor,\qquad r'=(10r+d)\bmod M,\qquad
A'=\{b\in\{0,\ldots,9\}:\exists a\in A,\ |b-a|=e\}.
$$
This is ordinary long division together with physical-word recognition. Both conditions are exact. Leading zero quotient digits preserve the full initial digit set. If a path begins at zero, reflecting every input digit by $x\mapsto9-x$ gives a path beginning at nine with identical differences. At the end, the target is a genuine nonnegative integer $D$-output exactly when $r=0$ and $A\ne\varnothing$. Every reachable $A$ is symmetric under reflection, so the number of states is at most $32M$.

For each fixed digit, its transition is a map on this finite state space. Simultaneous powers of the transitions for zero and nine are therefore eventually periodic: each deterministic map has a finite set of transient vertices followed by cycles. On each sufficiently large residue class of $k$, all the variable powers $k-\ell_i$ in the group decomposition are fixed as maps. The acceptance verdict is fixed on that class. This proves eventual periodicity without a restriction on the denominator.

The [executable classifier](./rational-polynomial-output.mjs) computes exact progressions without first materializing the common period of every state. Before a group, suppose the current state is fixed on the progression $k=k_0+pt$. Starting from that state after its first $k_0-\ell_i$ copies of the padding digit, repeatedly apply the transition for $p$ more copies. The new states have a finite transient and a cycle. Evaluate transient exponents exactly; each index on the cycle produces a new arithmetic progression, with a fixed state after the group's fixed suffix. Induct across the remaining groups. The subprogressions, transient exceptions and the finite initial group-width exceptions are disjoint. The code uses integer arithmetic for numerator evaluation, remainders, progression origins and periods. The running time and output size can grow with the denominator and degree.

## A uniform period bound for all degrees

Write \(M=2^i5^jm\) with \(\gcd(m,10)=1\), put \(a=\max(i,j)\), and let \(L=\operatorname{ord}_m(10)\), with \(L=1\) if \(m=1\). Let \(w\) be the largest fixed lower-block suffix width in the stable spelling above. For every positive-degree polynomial with positive leading coefficient, **acceptance has period \(6L\) for all \(k\ge w+a+11L\)**. Every eventual least period therefore divides \(6L\). Direct evaluation through \(w+a+17L-1\) suffices to determine all exponents.

For a repeated numerator digit zero or nine, the long-division transition multiplies \(r\) or \(r+1\), respectively, by ten modulo \(M\). After \(a\) copies the remainder repeats after \(L\) more copies, for any starting remainder. The subsequent quotient digits therefore repeat a word of length \(L\). Let \(R\) denote the relation for the entire word on the five digit pairs \(\{0,9\},\ldots,\{4,5\}\). A relation takes a set to the union of the images of its elements. Reflection of a decimal path makes this quotient exact on symmetric starting sets. Every such relation satisfies \(R^{11}=R^{17}\). Consequently increasing a run of length at least \(a+11L\) by \(6L\) preserves the remainder and reachable set after that run. Its final incomplete cycle acts identically in both cases. This applies simultaneously to every variable run of length \(k-\ell_i\) at the stated lower bound.

The power identity has a finite exhaustive certificate. Pack the five rows of a relation, each a five-bit set, in a 25-bit integer. Start with the identity, append all ten one-gap relations and enqueue each new result once. Induction on word length proves completeness. For each result iterate powers from the identity to the first repetition. The 1,903,044 distinct relations comprise 1,836,743 of period one, 64,865 of period two, and 1,436 of period three. The maximum index of the first periodic power is eleven. A second implementation indexed the pairs by even digits, prepended generators, and tested \(R^{11}=R^{17}\) by repeated squaring. It independently found the same count in each period. The [enumerator](./decimal-gap-monoid.mjs) outputs the full index and period histogram and the following witnesses.

Six is the least possible universal integer multiplier of \(L\). For \(Q(X)=(740X+52)/9\), the output word is \(8\,2^k\,8\) with \(k\) copies of the digit two. It is accepted exactly for even \(k\), including zero, and \(L=1\). For \(Q(X)=(290780X+5857)/3333\), the leading numerator coefficient is prime to 3333 and \(Q(1)\) is integral. Hence \(Q(10^k)\) is integral exactly when \(4\mid k\), with \(L=4\). At \(k=4j\) its word is \(8(7242)^j9\), accepted precisely when \(j\equiv0,1\pmod3\). Its least period is twelve. The required integer multiplier is divisible by both two and three. The exact verdicts in both examples follow by direct word evaluation through the transient and one full cycle using the proved power identity. The universal index eleven for word relations is also necessary, as \(8(566262)^j9\) fails at \(j=10\) and succeeds at \(j=16\).

## Sharper bounds at index denominators three, eleven and thirty-three

For fixed \(m\), the length-\(L\) quotient cycles after the terminating part are precisely among the repetends of \(h/m\), for \(0\le h\le m\). Use all zeros at \(h=0\) and all nines at \(h=m\). For zero padding this follows by writing the remaining fraction \(r/M=h/m\). For nine padding use \((r+1)/M=h/m\), and the repeating-nine convention at the upper endpoint. At an interior fraction, \(10h/m\) is never integral unless \(m\mid h\), so the ordinary long-division digit coincides with the digit emitted by nine padding. Varying \(h\) includes every rotation. Compute the largest power index \(I\) and the least common multiple \(J\) of the matrix periods for just these \(m+1\) words. The same proof gives period \(JL\) for all \(k\ge w+a+IL\).

For a rational output index \(S\) with coefficient denominators dividing \(q\), use \(Q=T(S)\) with denominator \(M=2q^2\). The following figures hold uniformly in the degree and all coefficients. The width \(w\) is computed from the chosen integer numerator \(2q^2Q\).

| \(q\) | \(m\) | \(L\) | \(I\) | \(J\) | Acceptance period | Valid from |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 9 | 1 | 8 | 2 | 2 | \(w+9\) |
| 11 | 121 | 22 | 1 | 1 | 22 | \(w+23\) |
| 33 | 1089 | 22 | 2 | 2 | 44 | \(w+45\) |

For \(m=121\), the identity occurs once and the remaining 121 matrices are idempotent. For \(m=1089\), the counts by \((\mathrm{index},\mathrm{period})\) are \((0,1):2\), \((1,1):975\), \((2,1):89\), \((0,2):2\), and \((1,2):22\). These counts include multiple occurrences of a relation at different numerators. The enumerator accepts arguments **--denominator 9 121 1089** to return the three full histograms.

The denominator-three triangular-output period two occurs for \(S(X)=(X-7)/3\). Its target is \(Q(X)=(X^2-11X+28)/18\), with \(w=2\). Direct evaluation through \(k=12\) followed by the table's periodicity proves that, for nonnegative index, exactly \(k=1\) and the even \(k\ge2\) admit an arbitrary integer preimage. If only \(Q(10^k)\) is tested, \(k=0\) also succeeds because \(S(1)=-2\) and \(T(-2)=1\). The denominator-eleven example below attains period 22.

## Denominator 33 distinguishes binomial from quadratic indices

For \(S(X)=(aX^e+b)/33\) with \(e\ge1\), the exponent period divides 22. First use the parameter \(Y=10^n\), where eventually \(n=ek\). If \(11\mid a\), integral indices require \(11\mid b\), reducing the index denominator to three. Otherwise only classes with \(aY+b\equiv0\bmod11\) need consideration. They have \(11\nmid b\), and integrality itself is unchanged by \(n\mapsto n+22\), since \(10^{22}\equiv1\bmod33\).

The integer numerator \(P\) of \(T((aY+b)/33)\) at denominator 2178 has high coefficients \(a^2\) and \(a(2b+33)\). Just before the two long padding runs its unborrowed prefixes are \(H_1=a^2\) and \(H_0=a^2Y+a(2b+33)\). The actual prefix integer before run \(i\) is \(H_i-\beta_i\), where \(\beta_i\) is the borrow out of its width-\(n\) block. When \(\beta_i=1\) the padding digit is nine, so the relevant remainder coordinate is \(r+1\). When \(\beta_i=0\) the padding digit is zero and the coordinate is \(r\). In both cases the effective incoming coordinate is \(H_i\bmod2178\). After one padding digit and cancellation of the terminating denominator factor two, the numerator of the recurrent fraction modulo 1089 is \(5H_i\bmod1089\). On an integral-index class, \(H_0\equiv ab\bmod11\), so neither recurrent numerator is divisible by eleven.

Among the 990 length-22 repetends of \(h/1089\) with \(11\nmid h\), 901 have index one and 89 have index two. All have period one. This restricted histogram is computed by the enumerator with arguments **--denominator 1089 --coprime-to 11**. It follows that \(T((a10^n+b)/33)\) has unrestricted-preimage exponent period 22 from \(n\ge w+45\). Substituting \(n=ek\) gives a period of \(22/\gcd(22,e)\). The restrictions to nonnegative indices, or to coefficients which make the polynomial constant, are settled directly by eventual sign and integrality.

The bound 44 for general quadratic indices is attained even when the reduced leading denominator is 33. Take
\[
 S(X)=\frac{7X^2-73X+66}{33}.
\]
Its numerator \(2178T(S(X))\), in ascending powers, has coefficients \(6534,-12045,6484,-1022,49\), so \(w\le5\). Direct ten-digit enumeration through the cutoff and one period gives exactly
\[
 k=2,4 \quad\text{or}\quad k\equiv0,12,20,28,32,36 \pmod{44}.
\]
The general exponent classifier independently returned isolated exponents \(0,2,4\) and six progressions of step 44 with first terms \(12,20,28,32,36,44\). The shifted residues by 4 or 22 differ, excluding every proper divisor of 44 as an eventual period. The index polynomial has a nonnegative integral value at each displayed exponent. Run the classifier with arguments **33 66 -73 7**.

For a second example, \(S(X)=(6X^2-5X+32)/33\) has common coefficient denominator 33 and reduced leading denominator 11. Its unrestricted exponents are the isolated additions \(0,4\) together with \(k\equiv 2,6,12,24,34\bmod44\). The same two independent checks give this result, and the classifier arguments are **33 32 -5 6**.

## Complete denominator-eleven example

For $S(X)=(2X-2)/11$ an unrestricted integer input with $D(m)=T(S(10^k))$ exists exactly when
$$
k\equiv0,2,4,6,8,16,\text{ or }18\pmod{22}.
$$
The executable returned isolated exponents $0,2,4,6$ and the progressions of step 22 beginning at $8,16,18,22,24,26,28$. Their union is the displayed residue description. It provides the full unrestricted-input complement to the separate [triangular-preimage analysis for denominator eleven](./DENOMINATOR_ELEVEN_INDICES.md). The [rational leading-denominator census](./RATIONAL_OUTPUT_LEADING.md) concerns constraints across many different polynomials.

Run the classifier with arguments `11 -2 2` for this example, using coefficients in ascending order. The `--self-test` mode compared 7,594 exponent decisions for 154 rational index polynomials to direct rational evaluation and an independent ten-digit path search. For the denominator-eleven test polynomials it checked every exponent through 300. The general conclusion follows from the finite-state proof, independently of the finite regression.
