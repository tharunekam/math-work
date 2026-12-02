# Four divisibility properties of the unrelated-factorial numbers

**Abstract.** The unrelated factorial of a positive integer $n$ is the product of the positive integers below $n$ that share a factor greater than one with $n$ and fail to divide it. We prove four conjectures of Michael De Vlieger about this product. Its only squarefree value greater than one is six. For $n>9$, it is divisible by $n$ exactly when $n$ is composite and is not twice an odd prime. Its prime divisors form an initial segment of the primes. Finally, when $n=2p$ for a prime $p>3$, the input and output have a common prime divisor, yet each has a prime divisor absent from the other. All four results have been checked in Lean.

## 1. The defining product

Amarnath Murthy introduced the unrelated-factorial numbers in May 2002 as sequence A070251 of the *On-Line Encyclopedia of Integer Sequences*. De Vlieger stated the conjectures considered here in his comments of 15 January 2025. For positive $n$, put

$$
 S(n)=\{k:1\le k\le n,\ \gcd(k,n)>1,\ k\nmid n\},
 \qquad A(n)=\prod_{k\in S(n)}k .
$$

We give an empty product the value 1. The source uses $k<n$ and $1<\gcd(k,n)<k$. The two definitions agree because $k=n$ divides $n$, and, for positive $k$, the equality $\gcd(k,n)=k$ holds precisely when $k\mid n$. [OEIS A070251](https://oeis.org/A070251)

For instance, $S(12)=\{8,9,10\}$. The positive proper divisors $1,2,3,4,6$ are excluded, as are the numbers $5,7,11$ coprime to 12. Thus $A(12)=720$. At the other extreme, a prime input $p$ has $A(p)=1$. Indeed, a positive integer $k\le p$ sharing a nontrivial common factor with $p$ must be a multiple of $p$. The only possibility is $p$ itself, which is excluded. Also $S(1)$ is empty.

Two facts about the product will be used repeatedly. If $x\in S(n)$, separating that factor shows $x\mid A(n)$. If $x,y\in S(n)$ are distinct, separating both shows $xy\mid A(n)$. This conclusion holds even when $x$ and $y$ have a common divisor, since each occupies its own position in the product. Conversely, if a prime $p$ divides $A(n)$, it divides at least one member of $S(n)$, by successive applications of Euclid's lemma to the finite product.

**Lemma 1.** If $n/2<x<n$ and some integer $d\ge2$ divides both $x$ and $n$, then $x\in S(n)$.

**Proof.** The common factor ensures $\gcd(x,n)\ge d>1$. If $x\mid n$, then $n=tx$ for an integer $t\ge2$, since $x<n$. That would give $n\ge2x$, contrary to $x>n/2$. These two conditions establish membership. $\square$

## 2. Squarefree values

An integer is squarefree if no square of a prime divides it. The case where a divisor has at least five positive multiples up to $n$ supplies two distinct factors of the product.

**Lemma 2.** If $n=dm$ with integers $d\ge2$ and $m\ge5$, then $d^2\mid A(n)$.

**Proof.** Take $x=d(m-1)$ and $y=d(m-2)$. They are distinct positive multiples of $d$ below $n$. Since $m>4$, we have $2(m-2)>m$, so $y>n/2$, and $x>y$. Lemma 1 puts both in $S(n)$. Their product $d^2(m-1)(m-2)$ divides $A(n)$. $\square$

**Theorem 1.** The only squarefree value of $A(n)$ greater than 1 is 6. Both $A(8)$ and $A(9)$ equal 6.

**Proof.** Suppose $n>16$ is composite. Choose a factorization $n=dm$ with $2\le d\le m$. If $m\le4$, then $n\le4^2=16$, a contradiction. Lemma 2 therefore gives $d^2\mid A(n)$. Any prime factor of $d$ has its square dividing $A(n)$. This excludes all composite inputs above 16. At prime inputs the value is 1.

For the remaining inputs it suffices to examine the composites up to 16, since $A(1)=1$. The middle column lists the positive multiples below $n$ of the prime divisors of $n$, after removing the divisors of $n$. It therefore gives the entire defining set for each row.

| $n$ | Members of $S(n)$ | $A(n)$ |
|---:|:---|---:|
| 4 | $\varnothing$ | 1 |
| 6 | $4$ | 4 |
| 8 | $6$ | 6 |
| 9 | $6$ | 6 |
| 10 | $4,6,8$ | 192 |
| 12 | $8,9,10$ | 720 |
| 14 | $4,6,8,10,12$ | 23,040 |
| 15 | $6,9,10,12$ | 6,480 |
| 16 | $6,10,12,14$ | 10,080 |

Every displayed value greater than 1 other than 6 is divisible by 4. The factorization $6=2\cdot3$ gives two distinct primes, each with exponent one. This verifies both the uniqueness of the value and its attainment. $\square$

The strict inequality in Lemma 1 explains the small inputs 8 and 9. At $n=8$ the two largest multiples of 2 below the input are 6 and 4. The second is exactly half the input and is excluded because it divides 8. At $n=9$ the two largest multiples of 3 below the input are 6 and 3, and again the smaller one divides the input. In both cases the single surviving factor happens to be the same squarefree integer.

## 3. When does the input divide the output?

**Theorem 2.** For $n>9$, $n\mid A(n)$ if and only if $n$ is composite and is not of the form $2p$ for an odd prime $p$.

**Proof.** First let $n$ satisfy the two conditions on the right. We claim there is a factorization $n=dm$ with $d,m\ge3$. For odd composite $n$, both members of any nontrivial factorization are odd and at least 3. For even $n=2s$, we have $s\ge5$. If $s$ were prime, it would be an odd prime, contrary to hypothesis. Thus $s=ij$ with $2\le i\le j$. Since $s>4$, $j\ge3$, and we may use $d=2i$, $m=j$.

If $d\ne m$, consider $x=n-d=d(m-1)$ and $y=n-m=m(d-1)$. Since $d,m\ge3$, both $d$ and $m$ are at most $n/3$. Hence $x,y$ are strictly between $n/2$ and $n$. They share with $n$ the divisors $d$ and $m$, respectively. By Lemma 1 they are two distinct members of $S(n)$, and

$$
 xy=dm(m-1)(d-1)=n(m-1)(d-1).
$$

It follows that $n\mid A(n)$. The argument allows $d$ and $m$ to share prime factors.

If $d=m\ge5$, Lemma 2 gives precisely $n=d^2\mid A(n)$. The case $d=m=3$ is excluded by $n>9$. For $d=m=4$, the last row of the table gives $A(16)=16\cdot630$.

For the converse, a prime input $n>9$ cannot divide 1. For any prime $p$, the only positive multiples of $p$ up to $2p$ are $p$ and $2p$, both divisors of $2p$. Thus $S(2p)$ contains no multiple of $p$. Euclid's lemma now gives $p\nmid A(2p)$, which excludes $2p\mid A(2p)$ as well. The strict threshold in the theorem matters. Indeed, $9$ is composite and is not twice a prime, but $A(9)=6$. $\square$

The witnesses also explain how a repeated prime factor of the input can be recovered from the output. At $n=25$ the equal-factor construction chooses $25-5=20$ and $25-10=15$. Their product is divisible by 25 even though neither member is. At $n=12=3\cdot4$ the unequal-factor construction instead chooses $12-3=9$ and $12-4=8$, and $9\cdot8=6\cdot12$. In each instance just two entries of $S(n)$ suffice to establish divisibility by the entire input.

## 4. The prime divisors have no gaps

**Lemma 3.** If $p$ is a prime divisor of $A(n)$, there is a divisor $d\ge2$ of $n$ such that $pd\le n$.

**Proof.** Choose $k\in S(n)$ divisible by $p$. If $p\mid n$, set $d=n/p$. The case $d=1$ would give $n=p$, for which $S(n)$ is empty. Thus $d\ge2$ and $pd=n$.

If $p\nmid n$, set $d=\gcd(k,n)>1$. No prime divisor common to $p$ and $d$ is possible, since it would be $p$ and $d\mid n$. Write $k=dt$. Then $p\mid dt$ and $p\nmid d$, so $p\mid t$. Consequently $pd\mid k$, hence $pd\le k\le n$. $\square$

**Theorem 3.** For every $n\ge1$, the prime divisors of $A(n)$ form a finite initial segment of the primes, with the empty segment allowed.

**Proof.** Let $p\mid A(n)$ be prime, let $q<p$ also be prime, and choose $d$ as in Lemma 3. If $q\mid n$, then $2q<2p\le pd\le n$. Thus $n-q$ lies strictly between $n/2$ and $n$ and has the common divisor $q$ with $n$. Lemma 1 gives $n-q\in S(n)$. Since $q\mid n-q$, this supplies $q\mid A(n)$.

If $q\nmid n$, take $x=dq$. We have $x<dp\le n$, and $d\ge2$ divides both $x$ and $n$. Moreover $x\mid n$ would give $q\mid n$. Hence $x\in S(n)$, again supplying $q\mid A(n)$. Every factor in the defining product is positive, so $A(n)>0$ and it has only finitely many prime divisors. Downward closure among primes gives the claimed initial segment. $\square$

For example, the factor 14 in $S(16)$ supplies the prime 7, which does not divide the input. In Lemma 3 one can take $d=\gcd(14,16)=2$. For the smaller prime $q=5$, the second construction supplies $dq=10$, and for $q=3$ it supplies 6. For $q=2$, which divides 16, the first construction gives $16-2=14$. Thus the actual factors in the last row of the table account for the entire segment $2,3,5,7$.

The theorem gives exactly membership in A055932, including 1. It imposes a condition on which primes appear. The separate source observation about how often the sequence meets A025487 does not specify a frequency to be proved. [OEIS A055932](https://oeis.org/A055932)

## 5. Twice an odd prime

For a positive integer $t$, let $\operatorname{rad}(t)$ be the product of its distinct prime divisors, with $\operatorname{rad}(1)=1$.

**Theorem 4.** Let $n=2p$ with $p>3$ prime. Then

$$
 \gcd(n,A(n))>1,\qquad
 \operatorname{rad}(n)\nmid A(n),\qquad
 \operatorname{rad}(A(n))\nmid n .
$$

**Proof.** The integer 6 is smaller than $2p$ and has common divisor 2 with it. Since 3 divides neither 2 nor $p$, it does not divide $2p$, and neither does 6. Hence $6\in S(2p)$, and both 2 and 3 divide $A(2p)$. The prime 2 supplies the common divisor of input and output. The converse argument of Theorem 2 showed directly that $p\nmid A(2p)$, whereas $p\mid\operatorname{rad}(2p)$. This proves the first radical nondivisibility. The prime 3 divides $\operatorname{rad}(A(2p))$ and does not divide $2p$, proving the second. At $p=3$, one has $A(6)=4$, whose radical divides 6, illustrating the role of $p>3$. $\square$

## Appendix. Formal verification and attribution

The public proof packet credits the four positive certificates to **@tharunekam**, assisted by ChatGPT. The Lean proof development and independent local review used GPT-6.2-astra agents.

The portable certificate uses the declarations `squarefree_clause`, `divisibility_iff`, `prime_support_initial_segment` and `twice_prime_conjectures` in the namespace `A070251`. The first is accompanied by `a_eight`, `a_nine` and `six_squarefree`. The definition extends to the natural input 0 by the empty product, giving $A(0)=1$. The code checks the finite squarefree cases by kernel reduction. Six additional checks compare the defining product with the unchanged repository definition and express the positive conclusions directly for that product.

The certificate compiled with Lean 4.33.1. An independent local replay checked the same bytes and audited nine declarations. Their axiom dependencies were contained in `propext`, `Classical.choice` and `Quot.sound`. The revisions and certificate digest are as follows.

- Lean compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`
- Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`
- Formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Local official checker commit `36a1e5b04e2f550804d200ac54ec3d9ad97cba93`

Certificate SHA-256

`f04d82248c27f7294f0d877ec67094ab416e6cd1a225a9e991cd9a36a70b7682`

A separate conjecture in the source proposed that 4 was the only powerful value above 1. In a powerful number every prime divisor occurs at least twice. The earlier counterexample at input 35 gives $A(35)=18{,}522{,}000{,}000=2^7 3^3 5^6 7^3$. Its canonical proof is credited to **@rexmhall09**. The local official checker accepted a compatibility proof that refutes the existing conjunction using this counterexample. The positive theorems above have their own direct checks. [Prior canonical proof, PR #30401](https://github.com/lefttosolve2/open-math-agents/pull/30401)

The full certificate and verification records were published on 2 December 2026 at 09:58:37 UTC in canonical repository issue #182985 for source review and registration of the positive statements. At the recorded status check that issue was open, with no new proof pull request or canonical acceptance of these four results. [Public review issue and proof packet](https://github.com/lefttosolve2/open-math-agents/issues/182985)
