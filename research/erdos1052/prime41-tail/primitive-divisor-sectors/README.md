# Primitive Aurifeuillean sectors for every divisor of the odd half-exponent

Assume the repeated-41 hypotheses and the [binary forest decomposition](../forest-valuation-split/README.md). Write the binary exponent as $a=2u$, with $u>1$ odd, and $D$ for the sum of the 41-adic valuations of $q+1$ over its binary forest. Each divisor $d>1$ of $u$ is at least 1523 and is 1 or 3 modulo 8. The squarefree integer $4^u+1$ is a product of ordinary binary roots, one of which is 5. We refine the [prime-power count](../prime-power-sectors/README.md) by assigning roots to every divisor of $u$.

Let $k=\omega(u)$ and let $b$ count the squarefree composite divisors $d$ of $u$ for which $\mu(d)\chi(p_{\min}(d))=1$. Here $\chi$ is the quadratic character of 2 on the allowed residue classes, with $\chi(1)=1$ and $\chi(3)=-1$ modulo 8. Put
$$
H=\tau(u)-2^k+k+b,\qquad M=2^{k-1},\qquad L=2^{k-1}-1.
$$
For $x_+=\max(x,0)$ we obtain
$$
D\ge 2009(H+M+L-4)_+
       +804807(H+M-4)_+
       +240833(H-4)_+.
$$
This relates the available 41-adic valuation to the divisor structure of $u$. The registered H2 uniform upper bound on $a$ remains open.

## Assigning each root its index and sign

For odd $n$ set $F_s(n)=2^n+s2^{(n+1)/2}+1$, where $s=\pm1$. Their product is $4^n+1$, and their gcd is 1 since the factors are odd and their difference is a power of two. For each prime $\ell\mid4^u+1$, the order of 4 modulo $\ell$ is $2d_\ell$ for an odd divisor $d_\ell$ of $u$. Indeed the order divides $2u$ and does not divide $u$. For $n\mid u$, we have $\ell\mid4^n+1$ precisely when $d_\ell\mid n$: the unique involution modulo the odd prime is $-1$, and $n/d_\ell$ is odd whenever integral. In particular $d_5=1$.

Assign $\ell$ its unique sign at $d_\ell$. At $n=d_\ell m$ that sign is multiplied by $\chi(m)$. This follows from the [Lean sign inheritance theorem](../../../../lemmas/PrimePowerSectorFactors.lean), applicable to composite multipliers as well, and coprimality of the two factors. Define $G_s(d)$ as the product of all roots of exact index $d$ and sign $s$ at that index. Consequently all these products are integers, squarefree, and pairwise coprime. Those with $d>1$ omit 5. For $d\mid u$ we have the identity
$$
 G_s(d)=\prod_{n\mid d} F_{s\chi(d/n)}(n)^{\mu(d/n)} .
$$
To see the inversion directly, a root of index $e\mid d$ with the required transported sign occurs with exponent $\sum_{e\mid n\mid d}\mu(d/n)$ on the right. This is one if $e=d$ and zero otherwise. A root with the opposite transported sign occurs with exponent zero. Squarefreeness ensures each occurrence has multiplicity one.

## Size and sign of the correction

Set $t_n=2^{-(n-1)/2}$ and $c_s(n)=1+s t_n+t_n^2/2$, so $F_s(n)=2^n c_s(n)$. As $F_+(1)=5,F_-(1)=1$ and $\sum_{n\mid d}n\mu(d/n)=\varphi(d)$, the exact normalization for $d>1$ is
$$
 G_s(d)=2^{\varphi(d)-\mu(d)}5^{\epsilon_s}C_s,
 \qquad C_s=\prod_{1<n\mid d} c_{s\chi(d/n)}(n)^{\mu(d/n)} ,
$$
where $\epsilon_s=\mu(d)$ if $s\chi(d)=+1$ and zero otherwise. The rational power of 5 here accounts for the removed factor at index 1. Every $G_s(d)$ with $d>1$ is coprime to 5 regardless of that exponent.

For $0<t\le1/4$ and $s=\pm1$ one has
$$
 |\log(1+s t+t^2/2)-s t|\le 2t^2 .
$$
Indeed, with $z=s t+t^2/2$, the integral for $\log(1+z)-z$ bounds its absolute value by $z^2/(2(1-|z|))$. Using $|z|\le9t/8$ and $t\le1/4$ gives the displayed estimate. Let $T=2^{-761}$. Since the possible $n>1$ are odd and at least 1523, their $t_n$ sum to at most $2T$, and their squares sum to at most $4T^2/3$. Thus $|\log C_s|\le 2T+8T^2/3<4T$. From $e^{-x}\ge1-x$ and $e^x\le1/(1-x)$ for $0\le x<1$, it follows that
$$
 1-2^{-755}<C_s<1+2^{-755}.
$$
All the sectors are nonempty. Indeed $\varphi(d)\ge p-1\ge1522$ for any prime $p\mid d$, and the lower bound for $2^{\varphi(d)-\mu(d)} C_s/5$ exceeds 1.

There is also an explicitly positive correction. Take the least $n_0>1$ dividing $d$ with $\mu(d/n_0)\ne0$; $d$ itself is always permitted. Among indices larger than $n_0$ only the classes 1 and 3 modulo 8 occur. If $n_0\equiv1$, the sum of $t_n/t_{n_0}$ over all permitted larger indices is $(1/2+1/16)/(1-1/16)=3/5$. If $n_0\equiv3$ the corresponding sum is $1/5$. Omitting zero exponents and nondivisors can only reduce the sum. If $\mu(d/n_0)s\chi(d/n_0)=+1$, set $t=t_{n_0}$. Estimating the first-order terms and the total absolute Taylor error gives
$$
 \log C_s\ge (1-3/5)t-2\sum_{j\ge0}(t/2^j)^2
            =2t/5-8t^2/3>0.
$$
Thus the chosen sign satisfies $C_s>1$. Its descendant forest also has Euler factor $E_U>1$.

## Three physical windows

For any of these sectors the forest identity is $2^B41^V=G_s(d)E_U$. If its forest misses the known prime set $K=\{3,5,7,13,127,163,1303,3301,3361,8191\}$ then $E_U E(K)<2$. With $r=\varphi(d)-\mu(d)$, the exact normalized ratio is
$$
 5^{-\epsilon_s}2^{B-r}41^V=C_s E_U
       \in (1-2^{-755},100006/100000).
$$
For the upper endpoint use $E(K)=1184053764030464/592059539155265$ and $2(1+2^{-755})<(100006/100000)E(K)$. The [three Lean window theorems](../../../../lemmas/ReciprocalFiveRotation.lean) exclude all smaller exponents with unrestricted integral binary shift. In particular a shifted-five sector contributes at least 806816, and an inverse-five sector contributes at least 2009. A sector with $\epsilon_s=0$ and $V>0$ contributes at least 1047649. When $C_s>1$ and $\epsilon_s=0$, the ratio lies strictly between 1 and 2, ruling out $V=0$ because an integral power of two cannot do so.

* Each nonsquarefree $d$ gives one strong unshifted sector, using the positive correction and $\mu(d)=0$ for both signs.
* For a squarefree $d$ of odd prime-factor count, $\mu(d)=-1$. Exactly one sign gives a shifted-five sector. For a squarefree $d>1$ of even prime-factor count, $\mu(d)=+1$, and exactly one gives an inverse-five sector.
* Each prime $d$ gives a further strong unshifted sector by the [uniform no-5 zero obstruction](../aurifeuillean-forests/README.md). Its original unstripped factor is precisely the primitive group for that sign.
* For squarefree composite $d$, the unshifted sign is $s=-\chi(d)$ and $n_0=p_{\min}(d)$. The coefficient of the first term is $\mu(d/n_0)s\chi(d/n_0)=\mu(d)\chi(n_0)$. Each positive coefficient therefore gives one additional strong unshifted sector, counted by $b$.

These four rules select $H$ unshifted strong groups, $M$ shifted-five groups and $L$ inverse-five groups. The even-parity group count excludes $d=1$. The groups have disjoint binary roots, and uniqueness of ordinary suppliers gives disjoint descendant forests. None meets the component of 5 and 3. At most four of the selected forests meet the four [remaining known components](../unanchored-sectors/README.md). In a disjoint family at least $(H+M+L-4)_+$ forests receive the base charge 2009, at least $(H+M-4)_+$ receive the additional 804807, and at least $(H-4)_+$ receive a final 240833. Summing proves the claim.

The bonus can be evaluated directly from the ordered prime factors $p_1<\cdots<p_k$. Let $j$ count those $p_i\equiv3\pmod8$ with $i<k$. For fixed smallest prime $p_i$ of a squarefree composite divisor, the remaining factors form a nonempty subset of the $k-i$ larger primes. A favorable subset has odd cardinality if $\chi(p_i)=+1$ and even cardinality if $\chi(p_i)=-1$. Among nonempty subsets the respective counts for $i<k$ are $2^{k-i-1}$ and $2^{k-i-1}-1$. Thus $b=2^{k-1}-1-j$ and $H=\tau(u)-2^{k-1}+k-1-j\ge\tau(u)-2^{k-1}$.

The window bounds and sign-divisibility inputs have pinned Lean kernel receipts. The signed divisor inversion, real inequalities for $C_s$, forest transfer and final count above are mathematical proofs. The accompanying exact-arithmetic replay exercises those identities and the counting rules on finite samples. Its examples do not assume the existence of a unitary-perfect integer with this factorization.
