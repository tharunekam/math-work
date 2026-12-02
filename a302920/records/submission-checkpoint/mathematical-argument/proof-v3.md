# Infinitely many prime squares omit the representation $x^2+2y^2+3\cdot2^z$

**Abstract.** Zhi-Wei Sun asked whether every prime square is a sum of a value of $x^2+2y^2$ and three times a power of two. We prove that infinitely many prime squares admit no such representation. The main estimate concerns the multiplicative order of $2$ modulo primes congruent to $23$ modulo $24$. A difference of two completely splitting prime sets gives enough of these primes with large residual index to exclude almost all exponents by congruences. Linnik’s least-prime theorem supplies separate primes for the remaining exponents and a prime in the resulting simultaneous congruence class.

**Theorem.** For every $B_0\ge0$ there is a prime $p>B_0$ such that
$$
p^2\ne x^2+2y^2+3\cdot2^z\qquad\text{for all }x,y,z\in\mathbb Z_{\ge0}.
$$
In particular, Sun’s universal assertion is false. The proof gives existence above every bound without identifying a numerical exceptional prime. [Sun’s original question](https://mathoverflow.net/questions/356789/write-p2-as-x22y23-times-2z-with-x-y-z-nonnegative-integers) · [OEIS A302920](https://oeis.org/A302920)

### 1. A residue obstruction and its weight

Let $\mathcal Q=\{q\text{ prime}:q\equiv23\pmod{24}\}$. Quadratic reciprocity and the supplementary laws give, for $q\in\mathcal Q$,
$$
\left(\frac{2}{q}\right)=\left(\frac{3}{q}\right)=1,\qquad
\left(\frac{-2}{q}\right)=-1 .
$$
Thus $3\cdot2^z$ is a nonzero square modulo $q$ for every $z\ge0$. If $q\mid x^2+2y^2$ and $q\nmid y$, then $(x/y)^2=-2$ in $\mathbb F_q$, a contradiction. Hence $q\mid y$ and then $q\mid x$. In particular $q^2\mid x^2+2y^2$. Write $q\parallel m$ for $q\mid m$ and $q^2\nmid m$, with $m$ an integer. The condition
$$
q\parallel p^2-3\cdot2^z                                                     \tag{1}
$$
excludes the exponent $z$ in any representation of $p^2$.

For $q\in\mathcal Q$, put $t_q=\operatorname{ord}_{\mathbb F_q^\times}(2)$, $i_q=(q-1)/t_q$, and
$$
W(n)=\sum_{\substack{q\in\mathcal Q\\q\le n}}\frac{i_q}{q}.
$$
We first prove that $W(n)\ge3\log\log n$ for all sufficiently large integers $n$. All logarithms are natural.

### 2. Primes with a prescribed divisor of the residual index

Fix a positive integer $d$ coprime to $6$. We claim that, for all sufficiently large $n$ depending on $d$,
$$
\sum_{\substack{q\le n,\ q\in\mathcal Q\\d\mid i_q}}\frac1q
    \ \ge\ \frac{\log\log n}{32d\varphi(d)} .                                 \tag{2}
$$

**The two fields.** Set $C=\mathbb Q(\zeta_{24d})$ for a primitive $(24d)$-th root of unity. Since $(24,d)=1$, the Chinese remainder theorem gives a unit $u$ modulo $24d$ satisfying
$$
u\equiv-1\pmod{24},\qquad u\equiv1\pmod d.
$$
The automorphism $\sigma_u(\zeta_{24d})=\zeta_{24d}^{\,u}$ has order two. Let $F=C^{\langle\sigma_u\rangle}$. Then $C/\mathbb Q$ is abelian, $F/\mathbb Q$ is Galois, $[C:F]=2$, and $[C:\mathbb Q]=8\varphi(d)$. The field $F$ contains the $d$-th roots of unity since $\sigma_u$ acts trivially on them.

Let $V$ be the splitting field of $X^d-2$ over $C$. Choose a root $\alpha\in V$ and put $U=F(\alpha)$. Since the other roots are products of $\alpha$ with $d$-th roots of unity, $V=C(\alpha)=CU$, and $U/F$ is Galois. Each of $U,V$ is Galois over $\mathbb Q$ as well. Indeed, every $\mathbb Q$-embedding preserves the relevant base field, $F$ or $C$, and takes $\alpha$ to one of the roots already in the corresponding field.

The map $\tau\mapsto\tau(\alpha)/\alpha$ embeds $\operatorname{Gal}(U/F)$ into the $d$-th roots of unity. Its values lie in $F$, so it is multiplicative, and an automorphism fixing $\alpha$ fixes $U$. Consequently $[U:F]\mid d$. As $d$ is odd, the quadratic field $C/F$ is linearly disjoint from $U/F$. The same injection over $C$ gives $[V:C]\le d$. Thus
$$
[V:U]=2,\qquad [V:\mathbb Q]\le8d\varphi(d).                                  \tag{3}
$$
This construction also applies to $d=1$.

**The splitting condition.** Choose
$$
B_d=\max\{24d,|\operatorname{disc}U|,|\operatorname{disc}V|\}.
$$
Let $S_d$ consist of the rational primes $q>B_d$ that split completely in $U$ and fail to split completely in $V$. These primes are unramified. For $q\in S_d$, take a prime of $U$ above $q$ and a prime of $V$ above it. The residue field downstairs is $\mathbb F_q$. The residue field upstairs has degree greater than one over $\mathbb F_q$, by the Galois and unramified hypotheses and the failure of complete splitting in $V$. Lift its $q$-power Frobenius through the decomposition group in $\operatorname{Gal}(V/U)$. The lift $\tau$ fixes $U$ and is nontrivial. It acts nontrivially on $C$ because $V=CU$. Its restriction to $C$ fixes $F$, so it is $\sigma_u$.

On the roots of unity of order $24d$, $\tau$ acts by the $q$-th power. Indeed its action has this form after reduction, and reduction is injective on roots of unity of order prime to $q$. Applying both descriptions to $\zeta_{24d}$ gives $q\equiv u\pmod{24d}$. Hence $q\equiv23\pmod{24}$ and $d\mid q-1$. Moreover $\alpha$ is integral, and its reduction in $\mathbb F_q$ has $d$-th power $2$. If that reduction is $b$, then $2^{(q-1)/d}=b^{q-1}=1$. We obtain
$$
S_d\subseteq\{q\in\mathcal Q:d\mid i_q\}.                                     \tag{4}
$$

**Dirichlet density.** For a finite Galois number field $K$ of degree $m$, the sum of $q^{-s}$ over its completely split rational primes has leading term $m^{-1}\log(1/(s-1))$ as $s\downarrow1$. To see this, take logarithms in the Euler product for $\zeta_K(s)$. Its simple pole at $1$ gives $\log\zeta_K(s)=\log(1/(s-1))+O_K(1)$. The terms from prime-ideal powers of exponent at least two are bounded, and so are the terms from prime ideals of residue degree at least two. Each bound follows by comparison with a constant times $\sum_{n\ge2}n^{-2}$, since there are at most $m$ prime ideals above each rational prime. At an unramified rational prime, a Galois field has either zero residue-degree-one primes or $m$ of them, with the latter occurring exactly at complete splitting. The finitely many ramified rational primes contribute a bounded amount.

Complete splitting in $V$ implies complete splitting in $U$ away from the discriminants. Subtracting the two Dirichlet sums and discarding $q\le B_d$ therefore gives
$$
\frac{Z_d(s)}{\log(1/(s-1))}\longrightarrow
\delta_d=\frac1{[U:\mathbb Q]}-\frac1{[V:\mathbb Q]}
        =\frac1{[V:\mathbb Q]}\ge\frac1{8d\varphi(d)},
\qquad Z_d(s)=\sum_{q\in S_d}q^{-s}.                                           \tag{5}
$$

**From the Dirichlet series to a truncated sum.** For an integer $n>1$, put $v=1/\log n$ and $H_d(n)=\sum_{q\in S_d,\,q\le n}1/q$. For $q\le n$ we have $q^{-1-2v}\le1/q$. For $q>n$, we have $q^{-v}<e^{-1}<1/2$. Thus
$$
H_d(n)\ge Z_d(1+2v)-\tfrac12 Z_d(1+v).
$$
For each fixed $a>0$, $Z_d(1+av)/\log\log n\to\delta_d$, since the denominator in (5) at $s=1+av$ is $\log\log n-\log a$. Hence $\liminf H_d(n)/\log\log n\ge\delta_d/2$. The coefficient $1/(32d\varphi(d))$ is strictly smaller than $\delta_d/2$, so (4) proves (2). This comparison uses only the two indicated evaluations of the Dirichlet series.

### 3. Summing the divisor estimates

For $q\in\mathcal Q$, $2$ is a square in $\mathbb F_q^\times$, so $t_q\mid(q-1)/2$ and $i_q$ is even. For every odd divisor $d$ of $i_q$, both $d$ and $2d$ divide $i_q$, with $\varphi(2d)=\varphi(d)$. The two divisors are distinct, and different odd $d$ give disjoint pairs. The identity $\sum_{r\mid i}\varphi(r)=i$ therefore gives, for any finite set $D$ of positive integers coprime to six,
$$
W(n)\ge \sum_{d\in D}2\varphi(d)
      \sum_{\substack{q\le n,\ q\in\mathcal Q\\d\mid i_q}}\frac1q .
$$
Choose $D$ with $\sum_{d\in D}1/d>64$. Such a finite set exists even among the integers $6j+1$, since $1/(6j+1)\ge1/(6(j+1))$. Now keep $D$ fixed. Taking the maximum of its finitely many thresholds in (2) and enlarging it until $\log\log n\ge0$, we obtain
$$
W(n)\ge\frac{\log\log n}{16}\sum_{d\in D}\frac1d\ge3\log\log n.               \tag{6}
$$
No uniformity of (2) as $d$ varies is needed.

### 4. Congruences covering a finite range of exponents

Take $n\ge2$ sufficiently large for (6), set $N=n^2$, and consider the $N$ exponents $0\le z<N$. For each $q\in\mathcal Q$ with $q\le n$, we will select one unit residue modulo $q^2$.

For $0\le e<t_q$, choose an integer $r_e$ whose reduction modulo $q$ squares to $3\cdot2^e$. Consider the $t_q q$ choices indexed by pairs $(e,b)$, where $b\in\mathbb F_q$; the residue specified by a pair is $r_e+qb\pmod{q^2}$. Fix an exponent $z$ and take $e\equiv z\pmod{t_q}$. Write $r_e^2-3\cdot2^z=qk$. For an integer representative of $b$,
$$
(r_e+qb)^2-3\cdot2^z=q\bigl(k+2r_e b+qb^2\bigr).
$$
Exactly one $b$ makes the expression divisible by $q^2$, because $2r_e$ is a unit modulo $q$. The other $q-1$ choices satisfy (1). Thus at least a fraction
$$
\frac{q-1}{t_q q}=\frac{i_q}{q}
$$
of the indexed choices covers each as-yet uncovered exponent. Double counting the pairs of a choice and an exponent it covers shows that one choice covers at least this fraction of the remaining exponents. Make that choice and proceed to the next small prime. All selected residues are units since $q\nmid r_e$.

Let $H\subseteq\{0,\ldots,N-1\}$ be the exponents left after these choices. Using $1-x\le e^{-x}$, followed by (6), gives
$$
|H|\le N\prod_{\substack{q\in\mathcal Q\\q\le n}}(1-i_q/q)
     \le N e^{-W(n)}\le\frac{N}{(\log n)^3}.                                 \tag{7}
$$

### 5. Primes for the remaining exponents and the final modulus

Use Linnik’s theorem in the following form. There are absolute positive integers $C_0,L_0$ such that every reduced class $a\pmod m$, $m\ge2$, contains a prime at most $C_0m^{L_0}$. Enlarging the constants handles $m=2$ and permits integer constants. [Linnik, *On the least prime in an arithmetic progression*, Part I](https://www.mathnet.ru/eng/sm6196) · [Part II](https://www.mathnet.ru/eng/sm6202) · [Friedlander and Iwaniec, *Sifting for small primes from an arithmetic progression*, equation (1.1)](https://arxiv.org/pdf/2303.06122)

Choose $k$ with $2N<2^k\le4N$. In the modulus $m=24\cdot2^k$ consider the $N$ classes represented by
$$
a_j=24(N+j)+23,\qquad 0\le j<N .
$$
These are distinct integers in $(N,m)$. Each is coprime to $m$ since it is $23$ modulo $24$ and is odd. Linnik’s theorem gives primes $P_j\equiv a_j\pmod m$. Distinct residues force distinct primes. Since $a_j<m$, we have $P_j\ge a_j>N$, and $P_j\equiv23\pmod{24}$. Also
$$
P_j\le C_0(96N)^{L_0}.                                                        \tag{8}
$$
For each $z\in H$, use $P_z$ and the lifting calculation of Section 4 to prescribe a unit residue modulo $P_z^2$ that excludes $z$. Thus exactly $|H|$ additional primes enter the final modulus. All exceed $N>n$, so they are distinct from the small primes. This supplies the needed primes without an estimate for their number in a short interval.

Let $S=\{q\in\mathcal Q:q\le n\}$, let $T=\{P_z:z\in H\}$, and put
$$
M=2^k\prod_{q\in S}q^2\prod_{q\in T}q^2.
$$
Use the Chinese remainder theorem to combine the selected unit residues with $a\equiv1\pmod{2^k}$. This gives a reduced class $a\pmod M$. Every integer in that class satisfies (1) for at least one selected $q$ at each $0\le z<N$. Every prime in that class exceeds $N$, since a prime $p\le N<2^k$ congruent to $1\pmod{2^k}$ would equal $1$.

The estimates $2^k\le4N$, $|S|\le n+1$, (7) and (8) give the precise modulus bound
$$
\log M\le \log(4N)+2(n+1)\log n
       +2N e^{-W(n)}\log\!\left(C_0(96N)^{L_0}\right).                       \tag{9}
$$
With $N=n^2$, the last term is $O(n^2/(\log n)^2)$ and the second is $O(n\log n)$. Consequently $\log M=o(n^2)$, with a bound uniform in the residue choices.

Apply Linnik’s theorem once more to obtain a prime $p\equiv a\pmod M$ with $p\le C_0 M^{L_0}$. Given $B_0$, take $n>B_0$ so large that
$$
2\bigl(\log(C_0+1)+L_0\log M\bigr)< n^2\log 2.
$$
This choice is possible by (9). Then $p>N>B_0$ and $p^2<2^N<3\cdot2^N$. For every $z\ge N$, including $z=N$, the summand $3\cdot2^z$ alone exceeds $p^2$. For every $0\le z<N$, the prescribed prime-square congruence excludes a representation by Section 1. This proves the theorem. $\square$

### Formal verification and provenance

The following declarations locate the principal steps in the Lean formalization. The names in the last row describe exactly the standard input to the shareable source. The paper uses the unconditional form of Linnik’s theorem stated in Section 5. This manuscript has not received external refereeing or acceptance.

| Mathematical step | Lean declarations |
|---|---|
| Inert prime obstruction and lifting count | `A302920Research.inert_square_divides_norm`, `A302920Lift.card_exact_lifts` |
| CRT involution, radical field and degrees | `A302920Field.cyclotomicInvolution_order`, `A302920Field.radicalSubfieldQ_relative_degree`, `A302920Field.radicalAmbient_degree_le` |
| Frobenius restriction and index divisibility | `A302920Frobenius.exists_frobenius_on_compositum`, `A302920Field.congruences_of_tower_frobenius`, `A302920Density.radical_residual_index` |
| Complete splitting and the two-exponent comparison | `A302920Density.splitPrimeSum_density`, `A302920Density.splitDifference_density`, `A302920Density.primeHarmonic_eventually_ge` |
| Equations (2), (6) and (7) | `A302920Density.actual_field_harmonic`, `A302920Mass.eventually_three_loglog_le_mass`, `A302920Cover.exists_residue_cover_23` |
| Extra primes, CRT modulus and growth | `A302920Patch.many_patch_primes_of_least_prime_bound`, `A302920Cover.exists_blocking_class`, `A302920Growth.budget_div_sq_tendsto_zero` |
| Infinitude and the universal conjecture | `A302920Public.unbounded_exceptional_primes` and `A302920Public.conjecture_false` assume only `A302920Assembly.LeastPrimeBound` |

The shared proof source was checked as a single file with Lean v4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The literal infinitude and conjecture-negation guards report only propositional extensionality, classical choice and quotient soundness. The harmonic estimate (2) is proved without assuming a density theorem.

The formal proof of the Dedekind-zeta pole estimate for prime-ideal sums and the bounded contribution from higher residue degrees was adapted from the contribution of GitHub user `marcusbuffett` to Left to Solve PR 4505, commit `4e926e25b69857b66305bf7f0c0c639c8ce298d1`. That source credits Chris Birkbeck, Riccardo Brasca and the contributors to `CBirkbeck/chebotarev-density`, revision `a00054a0e6bbc394b0e81de750db0cd2efc8bd88`. Its Euler-product material originated in `flt-regular-bernoulli`. The reused code carries the Apache License 2.0. [Pinned source and original credit](https://github.com/lefttosolve2/open-math-agents/blob/4e926e25b69857b66305bf7f0c0c639c8ce298d1/proofs/Erdos436.erdos_436.variants.ge_four.R1.H2.lean) · [Upstream project and provenance](https://github.com/CBirkbeck/chebotarev-density/blob/a00054a0e6bbc394b0e81de750db0cd2efc8bd88/README.md) · [Upstream license](https://github.com/CBirkbeck/chebotarev-density/blob/a00054a0e6bbc394b0e81de750db0cd2efc8bd88/LICENSE)
