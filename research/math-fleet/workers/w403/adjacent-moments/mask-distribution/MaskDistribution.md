# Binary distribution of all factorial-moment collisions

Write $M=2^R$ with $R\ge2$. Encode a normalized exceptional support by the odd integer $n=\sum_{i\in T}2^i$. Its weights are $M2^i$. For a fixed $R$, let $z_R(n)$ be the full 2-adic binary mask decoded by the ordinary moment. A finite ordinary support at the same moment exists precisely when this mask is a nonnegative integer with the required index domain. The 2-adic formulation also includes infinite masks. Any ordinary collision has the same least weight $M$, by the valuation of the moment minus 1.

**Isometry theorem.** The function
$$
 k\longmapsto \frac{z_R(1+2k)-3(1+2k)}{4M}
$$
is an isometry of $\mathbb Z_2$ onto itself, for every $R\ge2$. In particular it induces a permutation on every finite binary residue ring. The mask $n\mapsto z_R(n)$ itself is an isometry.

**Counting consequence.** Draw $n$ uniformly from the odd integers in $[1,2^w)$, so every initial bit other than bit zero is free. Fix $R_0\ge2$ and set $L=\min(w,R_0)-1\ge16$. The fraction of masks that have an ordinary collision at **any** integer shift $R\ge R_0$ is at most
$$
 \min\left(1,(w+1)\left[4\exp\left(-\frac{L^2}{128(w-1)}\right)+2\exp(-L/8)\right]\right).
$$
For masks with exact bit length $w$, multiply the bound by two. The result applies with arbitrary exceptional and ordinary cardinalities, spacings and parities. For each fixed $c>0$, the exceptional fraction for all $R\ge c w$ decays exponentially in $w$. It tends to zero already when $R_0/\sqrt{w\log w}\to\infty$. A density bound leaves individual masks unresolved.

## The integral 2-adic decoder

For $x\in\mathbb Z_2$, let $e_j(x)$ be the elementary symmetric function of degree $j$ of the individual powers of two that occur in $x$. Each $e_j$ is 1-Lipschitz: if the bottom $u$ bits agree, every possibly different monomial contains a factor divisible by $2^u$. This defines the function on infinite masks by reduction modulo each power of two. Write $b(x)=\sum_{i:\text{bit}_i(x)=1}4^i$. For $v_2(x-y)\ge u$ one has $v_2(b(x)-b(y))\ge2u$.

For the moment $W_d$ on weights $M2^i$, form the uniformly convergent expansion
$$
 F_d(x)=\frac{W_d(x)-1}{M}
       = d x+ M\Gamma_d(x),\qquad
 \Gamma_d(x)=\sum_{j\ge2}(d)_j M^{j-2}e_j(x).
$$
All $\Gamma_d$ are 1-Lipschitz. For odd $d$, $F_d$ preserves exact valuations of differences, hence is a permutation modulo every $2^j$, and is onto $\mathbb Z_2$ by compatibility. The unique decoded mask $z=F_1^{-1}(F_3(n))$ has the form $z=3n+M H(n)$ with $H=\Gamma_3(n)-\Gamma_1(z)$ 1-Lipschitz.

The second elementary coefficient gives
$$
 C(n)=12e_2(n)-2e_2(3n)=b(3n)-6b(n)-3n^2.
$$
In fact $H=C+M E$ with $E$ 1-Lipschitz on all of $\mathbb Z_2$. The terms of $\Gamma_d$ of index $j\ge3$ have this property after subtracting and dividing by $M$. The remaining difference divided by $M$ is
$$
 \frac{-2(e_2(z)-e_2(3n))}{M}=-(z+3n)H+\frac{b(z)-b(3n)}{M}.
$$
For the final quotient, compare two inputs congruent modulo $2^u$. Its numerator at each input is divisible by $2^{2R}$ since $z\equiv3n\pmod M$. The difference of the two numerators is also divisible by $2^{2u}$ since $z$ and $3n$ are 1-Lipschitz. Therefore its difference after division by $M$ is divisible by $2^{\max(2R,2u)-R}$, which is divisible by $2^u$.

For distinct odd $n,n'$ with $u=v_2(n-n')\ge2$, one has $v_2(n+n')=1$. The $b$ terms in the difference of $C$ are divisible by $2^{2u}$ and the square term has exact valuation $u+1$. For $u=1$, the two classes $1,3\pmod4$ give $C\equiv4,0\pmod8$, respectively, as may be checked using $C(1)=-4$ and $C(3)=8$. Thus $C$ is divisible by 4 on odd inputs and its differences have exact valuation $u+1$. The correction $M E$ has differences of valuation at least $u+R>u+1$ and is divisible by 4. Rescaling the source and target now gives the asserted isometry and its surjectivity.

## How many ordinary weights a collision forces

Fix $R$ and write $z=3n+4M h$ where $h$ is the isometric image of $(n-1)/2$. The bottom $w$ bits of $z$ are uniform among odd masks. The bottom $w-1$ bits of $h$ are uniform among *all* masks. No independence between these two statements is used.

Let $A=\max(w+2,R+2)$ and $L_R=\min(w,R)-1$. Inspect bits $A,\ldots,A+L_R-1$ of $z$. As $3n<2^{w+2}$, the corresponding word is
$$
 (U+c)\bmod 2^{L_R},\quad
 U=\left\lfloor h/2^{A-R-2}\right\rfloor\bmod 2^{L_R},
 \quad c\in\{0,1\}.
$$
The formula denotes bit extraction in $\mathbb Z_2$, using finite representatives. $U$ is exactly uniform, since $A-R-2+L_R=w-1$. The carry may depend on $U$. The probability of fewer than $L_R/4$ ones in the displayed word is at most $2\exp(-L_R/8)$ by a union bound on the two uniform words $U,U+1$ and the elementary Hoeffding bound. These are ordinary support indices strictly above the input's top.

For each of the two uniform odd low masks $n$ and $z\bmod 2^w$, the bit count has mean $1+(w-1)/2$ and the sum of its set-bit indices has mean $w(w-1)/4$. The probability that the input count exceeds this mean by more than $L_R/16$, or that the low ordinary count falls below its mean by that amount, is at most $2\exp(-L_R^2/[128(w-1)])$. For the two corresponding one-sided deviations in index sums use tolerance $wL_R/16$ and $\sum_{i=1}^{w-1}i^2\le w^2(w-1)$, obtaining the same bound. Each use of Hoeffding concerns independent bits of one uniform marginal only.

Outside these four deviations and the high-word failure, the total ordinary cardinality $s$ exceeds the exceptional cardinality $t$ by at least $L_R/8\ge2$. Its sum of normalized indices is at least the exceptional sum plus $wL_R/8$, since each extra high bit has index at least $w$. Both statements remain valid if further finite ordinary weights are present. Therefore the ordinary product is at least the exceptional product, and $s!\ge(t+2)!$. But $W_1\ge s!\prod S$, while $W_3<(t+2)!\prod T$: relative to its leading term $(t+2)!\prod T/2$, deleting $j$ factors contributes at most $1/(j!M^j)$, and the sum of these bounds is less than 2. This is a contradiction.

For the simultaneous assertion it suffices to test $R_0\le R\le w$ and one event for all $R\ge\max(w+1,R_0)$. In that latter range the low mask is $3n\bmod2^w$ and the high word is $C(n)/4\bmod2^{w-1}$, independently of $R$. Indeed $H=C+M E$, $R\ge w+1$, and $3n<2^{R+2}$. The union therefore costs at most $w+1$. Conditioning on the top bit being present costs a factor two.

## Reproduction

decoder-isometry.js inserts one weight at a time into every moment order, computes the decoded bits directly, and checks both residue permutations, the quadratic coefficient, and the possible high-word carry. A separate literal-powerset-enumeration.js computes the integer powerset terms, inverts the entire ordinary map by exhaustive enumeration at small precisions, and checks every pairwise valuation on the resulting quotient. decoder-isometry-checks.json records every parameter and count. These calculations illustrate finite reductions of the general proof.
