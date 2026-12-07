# The optimal upper-half constant for Erdős 13

Let $r\ge3$ and $m\ge0$ be integers, and put $N=(r+1)m$. A set $A\subseteq\{1,\ldots,N\}$ is *admissible* if no $a\in A$ divides a sum of $r$ elements of $A$ strictly greater than $a$. Summands may repeat. Write $C_r$ for the least nonnegative integer such that every $m,A$ satisfy

$$
(r+1)|A\cap(N/2,N]|\le rm+|A\cap(rm,N]|+C_r .
$$

Write $C_r^{(1)}$ for the maximum of the corresponding deficit with $m=1$. The catalog reduction assumes $r<2^{2^{102}}$. The unrestricted definition above gives the sequence whose asymptotic behavior we determine.

For each prime $p$, put $w_r(p)=p^{v_p(r)+1}$. For real $x\ge1$ define
$$
K_r(x)=\max\{|B|: B\text{ is a finite set of primes},\
                  \prod_{p\in B}w_r(p)\le x\}.
$$
The empty product is 1. Equivalently, sort the prime powers $w_r(p)$ in increasing order and take the longest initial segment whose product is at most $x$.

**Theorem 1.** For $r\ge7$, put $X=\lfloor r/2\rfloor$ and $Y=\lfloor(r+1)/2\rfloor$. Then
$$
 (r+1)K_r(X)-r\ \le C_r^{(1)}\ \le C_r\
 \le (r+1)(K_r(Y)+4)\ \le (r+1)(K_r(X)+5).
$$
In particular $0\le C_r-C_r^{(1)}\le 6r+5$. The upper-half estimate for arbitrary interval length is determined to within $O(r)$ by the single length $m=1$.

**Theorem 2.** All logarithms are natural. Put $R=\log r$ and $\lambda=\log R$. Then
$$
 C_r=\frac{rR}{\lambda}+O\left(\frac{rR}{\lambda^2}\right).
$$
Both endpoints of the second-order oscillation are attained:
$$
 \limsup_{r\to\infty}\frac{\lambda^2}{R}
       \left(\frac{C_r}{r}-\frac R\lambda\right)=1,\qquad
 \liminf_{r\to\infty}\frac{\lambda^2}{R}
       \left(\frac{C_r}{r}-\frac R\lambda\right)=1-2\log2 .
$$
Prime $r$ attain the upper limit. Primorial $r$ attain the lower limit. The same two statements hold for $C_r^{(1)}$.

## 1. The quotient supplied by Kneser's addition theorem

Take a nonempty admissible suffix $S\subseteq(N/2,N]$, its minimum $a$, and $T=S\setminus\{a\}$. Assume $T\ne\varnothing$. In $G=\mathbb Z/a\mathbb Z$ let $D$ be the residues of $T$. The sumset $rD$ omits zero by admissibility. Let $H$ be its stabilizer. The image of $rD$ in $G/H$ also omits zero: if $x\in rD\cap H$, translating $rD$ by $-x$ would put zero in $rD$.

The quotient $G/H$ is cyclic, with order $q$ dividing $a$, and we identify it with $\mathbb Z/q\mathbb Z$ by sending the image of 1 to 1. Write $h=a/q$ and $C=T\bmod q$, with $c=|C|$. The stabilizer of $rC$ is trivial. The stabilizer of every $jC$, $1\le j\le r$, is contained in that of $rC$, by adding $(r-j)C$. Applying the aperiodic case of Kneser's theorem to each successive sum gives $r(c-1)+1\le |rC|\le q-1$. Consequently,
$$
 rc\le q+r-2,\qquad q\nmid rb\quad\hbox{for every } b\in T. \tag{1}
$$
The second statement uses the repeated sum of $r$ copies of the residue of $b$. Merely excluding zero from $C$ would lose the dependence on $v_p(r)$.

The form of Kneser's theorem used here is stated in [Matt DeVos, *A short proof of Kneser's addition theorem for abelian groups*](https://arxiv.org/abs/1303.3539).

## 2. Weighted counts at the end of the deletion sequence

For each suffix write
$$
 W(S)=(r+1)|S|-|S\cap(rm,N]|=r|S|+|S\cap(N/2,rm]|.
$$
Removing an element decreases $W$ by at most $r+1$. It suffices to treat $A\cap(N/2,N]$, which remains admissible. Empty sets give $W=0$, and singletons have $W\le r+1$. If $a>rm$, then $W(S)=r|S|\le rm$ since the top interval has $m$ integer points.

Suppose now $a\le rm$ and $q\ge r+2$. We show that
$$
 W(S)\le rm+4(r+1)\qquad(r\ge7). \tag{2}
$$
By (1), $q\ge r(c-1)+2$. Therefore $c/q\le2/(r+2)$ when $c\ge2$, since $c/(r(c-1)+2)$ decreases with $c$. For $c=1$ the same bound follows from $q\ge r+2$.

* If $c\le3$, an interval $(u,v]$ contains at most $c((v-u)/q+1)$ elements of the occupied classes. Applying this to $(a,N]$ and $(a,rm]$ gives
  $$
  W(T)\le\frac cq\bigl(rN+rm-(r+1)a\bigr)+(r+1)c.
  $$
  As $a>N/2$, the factor in parentheses is at most $(r^2+2r-1)m/2$. The main term is at most $rm-m/(r+2)$. Restoring $a$ costs at most $r+1$, giving (2).
* If $h\le3$, then $N-a<a=qh$. There are at most $h$ representatives of any one residue in $(a,N]$, so $r|T|\le rch\le a+(r-2)h$. Since $|S\cap(N/2,rm]|\le rm-a+1$, we get $W(S)\le rm+(r+1)+(r-2)h$.
* If $c,h\ge4$, then $c/q\le4/(3r+2)$, and
  $$
  N-a+q=N-(1-1/h)a\le5N/8.
  $$
  Counting the classes in $(a,N]$ gives $(r+1)|T|\le 5(r+1)^2m/(2(3r+2))\le rm$. The last inequality is $r^2-6r-5\ge0$, valid for $r\ge7$. Restoring $a$ yields (2).

There is another way to end the argument. If all elements of $S$ occupy a single residue modulo $L$ and $2L\ge r+2$, count the two intervals $(N/2,N]$ and $(N/2,rm]$ directly:
$$
 W(S)\le\frac{(r^2+2r-1)m}{2L}+(r+1)\le rm+(r+1). \tag{3}
$$
Actual interval lengths are used here, so this calculation applies to either parity of $N$.

## 3. Prime powers assigned to the deletions

Start with $L=1$; the current suffix is contained in a single class modulo $L$. Stop if (2), (3), or one of the elementary terminal estimates applies. Otherwise $q\le r+1$, and (1) forces $c=1$. Fix $b\in T$. Every survivor has its residue modulo $q$. Choose a prime $p$ with
$$
 e=v_p(q)>v_p(rb)=v_p(r)+v_p(b).
$$
Such a prime exists by (1). Then $p^e\mid a$, $p^e\nmid b$, and $p^e\nmid L$, as $a\equiv b\pmod L$. Delete $a$, replace $L$ by $\operatorname{lcm}(L,q)$, and continue. The surviving suffix lies in a single class modulo the updated $L$. Every surviving integer has the same $p$-valuation as $b$, strictly below $e$.

No later deletion can select the same $p$. Indeed, its new modulus divides its pivot, which is one of those surviving integers. Its $p$-exponent is therefore smaller than $e$, while the running $L$ already contains $p^e$. It cannot supply a prime power absent from the running $L$. Also $e\ge v_p(r)+1$. Since the selected primes are distinct, the product of their weights $w_r(p)$ divides the current $L$.

Immediately before every deletion, $2L<r+2$, hence $L\le Y$. If a terminal estimate is applied with $L\le Y$, all previous deletions number at most $K_r(Y)$, and the terminal cost is at most $4(r+1)$. If a deletion first puts $L>Y$, there were at most $K_r(Y)$ preceding deletions. This last deletion and (3) cost at most $2(r+1)$ together. The suffix is finite, which proves the upper bound in Theorem 1. Finally $Y\le X+1$, and deleting one prime of weight at least 2 from any nonempty product at most $X+1$ leaves a product at most $X$. Thus $K_r(Y)\le K_r(X)+1$.

## 4. The matching Chinese remainder construction

Choose $k=K_r(X)$ primes $p_i$ whose weights $u_i=w_r(p_i)$ have product $P\le X$. The interval $((r+1)/2,r]$ contains exactly $X$ consecutive integers. For each $i$, choose in this interval a representative $x_i$ with
$$
 x_i\equiv0\pmod{u_i},\qquad x_i\equiv1\pmod{u_j}\quad(j\ne i).
$$
The moduli are pairwise coprime, so every specified residue has a representative in any block of $P$ consecutive integers. The $x_i$ are distinct. At pivot $x_i$, every larger selected point is 1 modulo $u_i$, hence every sum of $r$ such points is $r$ modulo $u_i$, including sums with repetitions. Since $u_i\nmid r$ and $u_i\mid x_i$, no such sum can be divisible by $x_i$. For $m=1$ all selected points lie in the upper half and none lies above $r$. Their deficit is $(r+1)k-r$, which completes Theorem 1.

For this same $m=1$, if a suffix has at least three members then its minimum is at most $r$, so every modulus $q\mid a$ has $q\le r$. We may continue singleton-class deletions until just two elements remain, regardless of the current $L$. Their positive difference is a multiple of $L$ and is at most $X$. Consequently every admissible upper-half set at $m=1$ has at most $K_r(X)+2$ elements.

## 5. Comparison with ordinary primorials

Let $p_j$ be the $j$-th prime, $P_0=1$, $P_j=\prod_{i=1}^jp_i$, and $K(x)=\max\{j:P_j\le x\}$. For each $r\ge3$,
$$
 K(r^2)-K(r)-2\ \le K_r(\lfloor r/2\rfloor)\ \le K(r). \tag{4}
$$
The upper bound follows from $w_r(p)\ge p$. For the lower bound write $n=K(r)$, $J=K(r^2)$. At most $n$ distinct primes divide $r$, so the $i$-th prime coprime to $r$ is at most $p_{n+i}$. If $J\ge n+2$, take the first $J-n-2$ primes coprime to $r$. Their weights equal the primes themselves, and their product is at most
$$
 \frac{P_{J-2}}{P_n}\le\frac{r^2}{p_{n+1}^2P_n}<\frac{r}{p_{n+1}}\le\frac r2.
$$
We used $r<P_np_{n+1}$. If $J<n+2$ the lower bound is immediate.

For prime $r$, every prime in the ordinary optimal product $P_{K(r/2)}$ is smaller than $r$. Hence $K_r(\lfloor r/2\rfloor)=K(r/2)$, and $K(r)-1\le K(r/2)\le K(r)$.

For primorial $r=P_n$, put $y=p_n$ and $\theta(x)=\sum_{p\le x}\log p$. Then $R=\theta(y)\sim y$. Each prime at most $y$ has weight $p^2$, and every larger prime has weight $p$. By the prime number theorem, $\theta(3y)-\theta(y)>R$ for all sufficiently large $n$. Thus the product of the ordinary primes in $(y,3y]$ already exceeds $r$. In an optimal initial segment of the sorted weights for budget $X$, the largest selected weight is at most $3y$; otherwise that segment would include this whole interval of primes. Any selected prime at most $y$ therefore satisfies $p\le\sqrt{3y}$. If $j$ selected primes exceed $y$, their product is at least $P_{n+j}/P_n$ and at most $r/2$, giving $j\le K(r^2/2)-n$. Combining this with (4),
$$
 K(r^2)-K(r)-2 \le K_r(\lfloor r/2\rfloor)
 \le K(r^2/2)-K(r)+\pi(\sqrt{3y}). \tag{5}
$$
The last error is $O(\sqrt R)$, which is $o(R/\lambda^2)$.

## 6. Evaluation of the two limits

The quantitative prime number theorem gives $\theta(t)=t+O(t/\log^3t)$ and
$$
 \pi(t)=\frac t{\log t}+\frac t{\log^2t}
            +O\left(\frac{t}{\log^3t}\right).
$$
For $j=K(e^s)$ we have $\theta(p_j)\le s<\theta(p_{j+1})$, so $\theta(p_j)=s+O(\log s)$. Here the prime number theorem first gives $p_j\sim s$, and $p_{j+1}\le 2p_j$ for large $j$. Substitution in the preceding estimates gives
$$
 K(e^s)=\frac{s}{\log s}+\frac{s}{\log^2s}
                 +O\left(\frac{s}{\log^3s}\right). \tag{6}
$$
For the quantitative prime number theorem and the logarithmic integral expansion, see Alex Kontorovich, *Levels of distribution and the affine sieve*, §2.1, equation (2.2), [Annales de la Faculté des Sciences de Toulouse (2014)](https://www.numdam.org/item/AFST_2014_6_23_5_933_0/). The stated bound for $\theta$ also follows by partial summation.

At $s=R$ the coefficient of $R/\lambda^2$ in (6) is 1. At $s=2R$, expansion of $\log(2R)=\lambda+\log2$ gives
$$
 K(r^2)-K(r)=\frac R\lambda+
      (1-2\log2)\frac R{\lambda^2}
      +O\left(\frac R{\lambda^3}\right).
$$
Equation (4) bounds the normalized second-order term for all $r$. For prime $r$ the upper comparison loses at most one. For primorial $r$ equation (5) differs from the lower comparison by $o(R/\lambda^2)$. Finally Theorem 1 allows replacement of $K_r(X)$ by either $C_r/r$ or $C_r^{(1)}/r$ with $O(1)$ error, since $K_r(X)=O(\log r)$. This proves Theorem 2.

## 7. Every intermediate second-order coefficient occurs

Fix $0<t<1$. For each $n$ take
$$
 r_n=P_n\,2^{\left\lfloor(1/t-1)\log P_n/\log2\right\rfloor}.
$$
With $r=r_n$, $y=p_n$ and $R=\log r$ one has $\log P_n=tR+O(1)$, and the prime divisors of $r$ are exactly the first $n$ primes. Every prime exceeding $y$ has its ordinary weight. Therefore
$$
 K((r/2)P_n)-n\ \le K_r(\lfloor r/2\rfloor)
 \le K((r/2)P_n)-n+O(\sqrt R).
$$
For the first inequality take the consecutive primes immediately after $p_n$ as long as their product is at most $r/2$. For the second, $\theta(y)\sim y$ gives $y\sim tR$. The ordinary primes in $(y,y+2R]$ have product exceeding $r$ for all large $n$, by the prime number theorem. The optimal sorted segment thus has largest weight $O(R)$. Every selected prime dividing $r$ has weight at least $p^2$, so only $O(\sqrt R)$ of these primes can occur. All the remaining selected primes exceed $p_n$, and their number is bounded by the first term on the right.

Since $n=K(P_n)$, formula (6) now applies at $s=(1+t)R+O(1)$ and $s=tR+O(1)$. After subtraction, the normalized coefficient converges to
$$
 f(t)=1-(1+t)\log(1+t)+t\log t .
$$
Its derivative is $\log(t/(1+t))<0$, and its endpoint values by continuity are $f(0)=1$, $f(1)=1-2\log2$. The endpoint subsequences in Theorem 2 and the universal bounds (4) show that the set of all subsequential limits is exactly $[1-2\log2,1]$, for both $C_r$ and $C_r^{(1)}$.

**Verification scope.** This note gives mathematical proofs for the optimal-constant estimates. The associated Lean companion establishes the prime-power construction for a deletion, its persistence across the surviving residue class, the impossibility of selecting its prime twice, and multiplication of the lcm gains. The second-order limit theorems are proved in the note.


## Source and verification records

The least-element stabilizer method for this problem follows Yi Yu’s interval estimates. The weighted count, the arithmetic dependence on the arity, and the subsequence analysis are developed above. The accompanying H1 proof uses the Kneser formalization of Mantas Bakšys and Yaël Dillies. [Yi Yu’s paper](https://zenodo.org/records/24752966) · [Kneser source](https://github.com/YaelDillies/misc-yd/tree/8bf8e09b1d7f5175b4e7ac17d5db59176752eb7b/MiscYD/AddCombi/Kneser) · [Quantitative Chebyshev estimate, Axler (2024), equation (2)](https://math.colgate.edu/~integers/y34/y34.pdf)

The prime-power CRT lower bound for general coprime moduli passed an independent Lean 4.36.0 kernel replay. The complete first- and second-order asymptotic results currently have mathematical proofs in this note. [General CRT proof](verification/lean436/CRTWitness.lean) · [Prime-power and rounding lemmas](verification/lean436/SharpCompanion.lean) · [Six-point witness forcing $C_{649}\ge3251$](verification/lean436/SixPointWitness.lean)
