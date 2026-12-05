# The direct union of the two complementary square-shift bases

The earlier W59 note `complementary-bases.md` defines two sparse sets whose mixed representation function is asymptotic to a positive multiple of the logarithm. Here we take their union in the ordinary nonnegative integers. Its ordered representation count attains the mixed baseline up to one on every row, and agrees with it exactly on a set of natural density one. The exceptional rows nevertheless account for three different positive limiting fractions of all representations at three cutoffs. All counts below use ordered pairs and strict cumulative cutoffs.

## The representation function

Let $U$ consist of the nonnegative integers whose base-four digits are 0 or 1, and let $V=2U$. Every nonnegative integer has a unique expression $u+v$ with $u\in U,v\in V$, by splitting its binary digits into even and odd positions. Set

$$
E=\{4^{j^2}: j\ge0\},\qquad D=2E,\qquad
X=U+D,\quad Y=V+E,\quad A=X\cup Y.
$$

Write $r_S(n)=\#\{(s,t)\in S^2:s+t=n\}$, $I=X\cap Y$, and $P(n)=\#\{(d,e)\in D\times E:d+e\le n\}$. The even and odd binary digits recover the two summands in each of $X,Y$. In particular $I=E+D$, and $(1_X*1_Y)(n)=P(n)$. Indeed, each eligible shift pair leaves one representation of $n-d-e$ in $U+V$.

For $4^m\le n<4^{m+1}$, every pair with both exponents less than $m$ fits, since the sum of its shifts is at most $3\cdot4^{m-1}$. No exponent greater than $m$ fits. The count of square exponents below $m$ is $s_m=\lceil\sqrt m\rceil$, so $P(n)=m+O(\sqrt m)$. On the exact interval $[0,4^m)$, $X,Y,I$ have sizes $2^m s_m,2^m s_m,s_m^2$. These follow from uniqueness and the upper bounds $(4^m-1)/3$ and $2(4^m-1)/3$ on the two finite word sets. Hence $A$ has exactly $2^{m+1}s_m-s_m^2$ elements on that interval and order $\sqrt{N\log N}$ below arbitrary $N$.

**Pointwise bound.** For every $n$,

$$
r_A(n)\ge 2P(n)-\mathbf 1_{\{n\in2\cdot I\}},
$$

where $2\cdot I=\{2z:z\in I\}$. To prove this, the indicator identity for the union gives

$$
r_A+r_I=2P+r_{X\setminus Y}+r_{Y\setminus X}.
$$

Consider an ordered pair $(e_1+d_1,e_2+d_2)\in I^2$. If $d_1\ne d_2$, move both distinct odd-position bits to the first operand when $d_1<d_2$ and to the second otherwise. Keep each $e_i$ in its original operand. The outputs both lie in $Y\setminus X$, since their odd parts have zero or two bits. Their digit decompositions and the side holding both bits recover the input and its order. If $d_1=d_2$ but $e_1\ne e_2$, perform the same operation on the even bits while retaining each $d_i$. These outputs lie in $X\setminus Y$. This injects all off-diagonal intersection pairs into two disjoint self-representation families. There is at most one diagonal pair in each row.

The loss of one occurs at $n=6$, and infinitely often at $n=6Q$ for $Q=4^{j^2}$, $j\ge2$. Write $k=j^2$. Every usable shift exponent is $k$ or at most $k-3$. For an $X+X$ representation with any smaller shift, the residual $U+U$ target is a multiple of $Q/4$ minus an integer in $[1,Q/16]$. Its base-four digit at position $k-2$ is 3, impossible for $U+U$. For $Y+Y$, first subtract the two shifts and divide by two. When the result is integral, any smaller shift again gives a positive subtraction of at most $Q/16$ from a multiple of $Q/4$. With both top shifts the residual $U+U$ target is $2Q$ in either calculation. Its unique representation is $Q+Q$. Consequently the only self-pair in either family is $(3Q,3Q)$, which lies in $I^2$; the identity yields $r_A(6Q)=2P(6Q)-1$.

Adjoining 0 removes every deficit: every positive diagonal row $2(e+d)$ already belongs to $X$, since its odd-position part is $2e\in D$ and its even-position part is $2d\in U$. The two new ordered pairs cover the possible loss. Thus $r_{A\cup\{0\}}\ge 2P$ everywhere. The addition changes at most $2|A\cap[0,N)|+1$ ordered representations below $N$.

## Ordinary rows and exceptional mass

More generally take arbitrary subsets $D\subseteq\{2\cdot4^k:k\ge0\}$ and $E\subseteq\{4^k:k\ge0\}$. Assume their exponent counts below $m$ satisfy $d_m\sim a\sqrt m$ and $e_m\sim b\sqrt m$ for positive constants $a,b$. Retain the definitions of $A,X,Y,I,P$. For $4^m\le n<4^{m+1}$ the same sandwich proves $P(n)\sim abm$, uniformly in the row. The off-diagonal injection still applies.

Let $F=\{n:r_A(n)\ne2P(n)\}$ and $T=(X+X)\cup(Y+Y)$. Outside $T$ only mixed pairs occur, and the two orientations are disjoint, so $F\subseteq T$. Below $3\cdot4^m$, at most $O(m3^{m+1})$ rows lie in $T$: for each ordered pair of shifts, an unshifted $U+U$ sum has base-four digits 0, 1, 2, and $V+V$ is its double. Thus $F$ has natural density zero, and the total mixed baseline on it is $O(m^2 3^{m+1})=o(m4^m)$.

In particular the matched square-shift construction has

$$
\liminf_{n\to\infty}\frac{r_A(n)}{\log n}=\frac{2}{\log 4},
\qquad
\limsup_{n\to\infty}\frac{r_A(n)}{\log n}=+\infty.
$$

The lower limit follows from the pointwise bound and equality outside $F$. For the upper limit, reflect each of the $2^m$ words below $4^m$ about half of $(4^m-1)/3$. Their reflected words also lie in $U$, so the fixed translate $2+U\subseteq X$ gives at least $2^m$ representations at row $4+(4^m-1)/3$. Erdős 66 asks for an ordinary positive logarithmic limit, which remains open.

## Three cumulative limits

Set $M=4^m$, $N=qM$, and take $q=1,2,3$. The entries below are exact for $m\ge1$. The first two columns count unshifted ordered representations below $N$, divided by $M$. The last two columns give limiting values for the matched square shifts $a=b=1$.

| $q$ | $u_q\$, from $U+U$ | $v_q\$, from $V+V$ | total mass divided by $Nm$ | mass fraction on $F$ |
|---:|---:|---:|---:|---:|
| 1 | 1 | 3/4 | 15/4 | 7/15 |
| 2 | 3 | 1 | 4 | 1/2 |
| 3 | 4 | 5/2 | 25/6 | 13/25 |

In $U+U$ the digit at position $m$ has ordered multiplicities $1,2,1$; the sum of all lower digits is less than $2M/3$. Keeping the top digit below $q$ gives $u_q$. Double the words to obtain $V+V$. At $q=1$ only three of four choices at position $m-1$ fit. At $q=2$ every lower pair fits. At $q=3$ the high digit is zero with every lower pair allowed, or one with two choices and three quarters of all lower pairs. These counts give $v_q$.

Translations by two shifts whose exponents are at most $m-2$ preserve each cumulative count exactly. The largest admitted sum lies at least $M/3$ below the cutoff in $U+U$, and at least $M/6$ below the cutoff in $V+V$, by the same digit calculation. The maximum retained translation sizes are $M/4$ and $M/8$, respectively. Only $O(1)$ exponents per family up to $N$ lie outside the retained range. A single translated cumulative count is $O(M)$. Thus the cumulative self-masses of $X,Y$ are $Mu_q d_m^2$ and $Mv_q e_m^2$, each with additive error $O(M(d_m+e_m+1))$. Each translated mixed count is exactly $(N-d-e)_+$. Summing the individual shifts costs $O(M)$ per family by the geometric series, so the cumulative mixed count in one orientation is $Nd_m e_m+O(M(d_m+e_m+1))$.

Passing from the weighted indicator $1_X+1_Y$ to $1_A$ costs at most $2|I\cap[0,N)|(|X\cap[0,N)|+|Y\cap[0,N)|)$ ordered representations, by removing pairs with an intersection operand. The digit formulas bound this by $O(2^m m^{3/2})$. Hence

$$
\lim_{m\to\infty}\frac{1}{q4^m m}\sum_{n<q4^m}r_A(n)
=2ab+\frac{u_q a^2+v_q b^2}{q}.
$$

For every positive $a,b$, the third limit exceeds the first by $a^2/3+b^2/12$. A finite ordinary limit of $r_A(n)/\log n$ would force these cumulative limits to coincide by summation.

Since $r_A-2P$ vanishes off $F$ and the baseline mass on $F$ is $o(mM)$, the limiting mass fraction on the actual disagreement set is

$$
\lim_{m\to\infty}
\frac{\sum_{n<q4^m,\ n\in F}r_A(n)}{\sum_{n<q4^m}r_A(n)}
=\frac{u_q a^2+v_q b^2}{u_q a^2+v_q b^2+2qab}.
$$

At $q=1$ its minimum over all positive $a,b$ is $2\sqrt3-3$, attained at $a/b=\sqrt3/2$ by minimizing $a/b+3b/(4a)$. For example retain the exponents $j^2$ for $E$ and take $\lfloor 4j^2/3\rfloor$ for $D$. Adjoining 0 in the matched case preserves all three fractions. The modified disagreement set is contained in $T\cup A\cup\{0\}$, where the total baseline remains $o(mM)$. The change in total mass is only $O(2^m\sqrt m)$. Applying the same subtraction of the baseline proves the claim.

## Finite cross-checks

`python3 check_balanced.py` checks every row below $4^m$ for $1\le m\le9$, including an independent direct ordered-pair enumeration for $m\le5$. `python3 check_phases.py` checks every row below $q4^m$ for all three cutoffs and $1\le m\le8$. Both use exact integer arithmetic. The corresponding outputs are `balanced-rows.json` and `balanced-phases.json`. The limits and the pointwise theorem above are mathematical proofs; the numeric programs exercise their finite identities.
