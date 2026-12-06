# One power of saving for arbitrary adjacent exceptional supports

For every fixed odd $n\ge3$, among all $n$-element exceptional supports with an adjacent pair and largest exponent at most $X$, at most $O_n(X^{n-2})$ permit equality with any ordinary support. This removes one full power from the unrestricted count $\Theta_n(X^{n-1})$. The proof below permits both cardinalities to grow in comparable ranges and also gives a logarithmic bound for specified translated tails.

The registered reduction is due to @kamijyojapan and uses @RoaringRagnar’s weighted-subset representation. This result uses the existing W403 ordinary-prefix decoder. Use positive exponents, so registered index $i$ has weight $2^{i+1}$. For a finite set $A$ write
$$
 W_d(A)=\sum_{I\subseteq A}d^{\overline{|I|}}2^{\sum_{e\in I}e}.
$$
Fix a finite exceptional base $B$ for which $N_0=W_3(B)$ is not $W_1(A)$ for any finite ordinary support $A$. This condition is decidable by the positive greedy decoder below. Examples include every singleton $\{a\}$ and every adjacent pair $\{a,a+1\}$. There is no hypothesis on the cardinality, diameter, or position of an ordinary support producing a collision.

**Independent remote positions.** Fix $r\ge1$ and $C>1$. Among the $r$-element subsets $T'$ of $[H,CH]$, at most $O_{B,r,C}(H^{r-1})$ can satisfy $W_1(S)=W_3(B\cup T')$ for some finite $S$. In each such box all the candidate tuples lie on a bounded number of affine hyperplanes, each fixing a nonempty subset sum of the high exponents. The constant is uniform in $H$. With the high positions allowed anywhere above $\max B$ through $X$, the count is $O_{B,r}(X^r/\log\log X)$ as $X\to\infty$.

When $C=2$ and $0<\epsilon<1/2$, the exceptional proportion is at most $H^{-1+o(1)}$, uniformly even for
$$
 1\le r\le(\tfrac12-\epsilon)\log_2\log H .
$$
Taking $B=\{a,a+1\}$ and $r$ odd puts the theorem directly in the registered adjacent-support problem with a fixed minimum and unbounded cardinalities. If $B$ is a singleton, one may instead prescribe an adjacent pair among the high exponents and impose odd total cardinality. Within that lower-dimensional family the same one-power saving holds relative to its own size.

**Translated tails.** For any fixed nonempty offset set $U$ of nonnegative integers, at most $O_{B,U}(\log X)$ integers $h\le X$ permit a collision with $B\cup(h+U)$. There are at most $O_{B,U}(1)$ such $h$ in every dyadic shell. More generally the conclusion holds for any fixed tail of distinct affine-linear exponents $a_i h+d_i$ with positive integral slopes, once all exponents are distinct and exceed $\max B$. Thus the result also applies to arbitrarily many independent gaps that grow at different fixed rates. It gives quantitative exceptional sets; the general registered inequality remains open.

## One ordinary prefix per shell

On inserting an ordinary weight $2^e$ the ordinary moment increases by $2^eW_2(A)$, whose coefficient is odd. Therefore the ordinary prefix below $H$ is uniquely determined by the moment modulo $2^H$. Starting at the empty set, at a current prefix of ordinary moment $V$ the next mark below $H$ must have exponent $\nu_2(N_0-V)$ when that valuation is less than $H$. Stop when the two moments agree modulo $2^H$. At each step the valuation strictly rises. For an exact positive target the unrestricted decoder may stop and reject as soon as its moment exceeds the target, since every further insertion increases it. This is the existing W403 decoder. [Decoder and kernel-checked insertion rule](../Decoder.md)

Every high exceptional exponent in the shell is at least $H$, so every candidate has the same low ordinary prefix $L$. For $2^H>N_0$, its moment exceeds $N_0$ and indeed $D=W_1(L)-N_0\ge2^H$, by congruence, positivity, and the assumed lack of an exact ordinary representation. If $V$ is the set of high ordinary exponents, then the contribution of all terms containing $V$ is at least $2^{\sum V}W_1(L)$. On the other hand,
$$
 W_3(B\cup T')\le \tfrac12(|B|+r+2)!\,2^{\sum B+\sum T'}
                 \prod_{e\in B\cup T'}(1+2^{-e})
 \le \tfrac e2(|B|+r+2)!\,2^{\sum B+rCH}.
$$
The product estimate uses distinct positive exponents. Thus $|V|\le rC+O_{B,r}(1/H)$. In the growing-cardinality dyadic range, the explicit additive correction to the logarithm is $O_B(r\log(r+2))=o(H)$, so $|V|\le 2r$ for all sufficiently large $H$ uniformly.

For $B=\{a\}$ put $M=2^a$. Its target $1+3M$ forces marks $a,a+1$, after which the ordinary moment is $1+3M+4M^2$. For $B=\{a,a+1\}$ the target $1+9M+24M^2$ first forces $a,a+3$, giving $1+9M+16M^2$. The difference $8M^2$ forces a mark at $2a+3$ and the positive odd coefficient of its insertion is greater than one. Both base configurations have no exact ordinary representation, including when $a=1$.

## A uniform finite list of subset sums

A nondegenerate relation $\sum_{i=1}^m c_i2^{u_i}=0$ with fixed nonzero integer coefficients has at most $\prod_{j=2}^m\binom j2$ possible profiles of exponents relative to the first exponent. Here nondegenerate means that no proper nonempty subcollection sums to zero. Two terms tie for the least 2-adic valuation, fixing their exponent difference. Factor out the smaller of these exponents and merge the pair into one term with a fixed integer coefficient. For more than two terms the merged coefficient is nonzero and the shorter relation is still nondegenerate. Induction proves the bound. The proof allows negative relative exponents and gives an effective enumeration. Its count is uniform in the coefficient magnitudes.

Write the high exceptional exponents as $e_1,\ldots,e_r$. Expanding first in just the high variables gives the integer relation
$$
 D+\sum_{\varnothing\ne I\subseteq V}
 |I|!\,W_{|I|+1}(L)\,2^{\sum_{v\in I}v}
 = \sum_{\varnothing\ne J\subseteq\{1,\ldots,r\}}
  3^{\overline{|J|}} W_{3+|J|}(B)\,2^{\sum_{i\in J}e_i}.
$$
Choose a minimal zero subcollection containing the positive constant $D$. Such a nondegenerate block exists by partitioning any zero relation into minimal zero relations. It must contain at least one right-hand term. The valuation-merger lemma fixes that term’s exponent relative to the exponent zero of $D$. Thus at least one nonempty subset sum $\sum_{i\in J}e_i$ belongs to a finite list. Given $B,r,C$, the list’s size is bounded independently of $H$ and $L$; its entries can depend on them. A single specified subset sum leaves at most $O_C((CH)^{r-1})$ tuples for fixed $r$, by choosing all but one participating coordinate. This proves the shell assertion.

For a designated adjacent pair, combine its two exponents as $e,e+1$. A nonempty subset sum remains nonconstant as a linear form on the independent positions, with coefficients 1 or 2. It therefore saves one full coordinate. One can also take the union over the possible locations of a high adjacent pair. For fixed affine functions of $h$ with positive slopes, every nonempty subset sum has strictly positive slope, so each fixed value allows at most one $h$. Apply the shell argument at a common high cutoff comparable to the current dyadic shell in $h$; finitely many initial overlaps and positions account for only a constant.

## When the base has an exact ordinary representation

Suppose instead $W_1(A)=W_3(B)$. The positive decoder gives this unique $A$ explicitly. For sufficiently large translations of a fixed tail $h+U$, the entire low prefix below $h$ is exactly $A$, and the target bound allows at most $r=|U|$ high ordinary marks. After cancellation of the equal constant terms, partition the expansion into nondegenerate zero blocks. Every positive singleton high-ordinary term $W_2(A)2^{v_i}$ lies in a block with a negative right-hand term of exponent $j h+d$. For each block and each of its possible relative profiles the merger lemma therefore fixes
$v_i=j_i h+c_i,\qquad 1\le j_i\le r,$
with finitely many computable choices for all the $j_i,c_i$. The high-ordinary cardinality is bounded and all coefficients are fixed independently of $h$. Substituting one such simultaneous profile gives a univariate polynomial equation in $2^h$ with explicitly rational coefficients. If it is nonzero there are only finitely many computable choices of $h$. If it is the zero polynomial, ordering, distinctness and the inequalities $v_i\ge h$ are ultimately constant conditions on $h$. One obtains an eventual parametric equality or no sufficiently large solution. The finite initial interval is decidable by greedy reconstruction. This proves an effective finite-or-eventual dichotomy for exact bases.

For $r=1,2$, eventual equality is impossible for every exact base. With one translated exceptional mark an identity would require one high ordinary mark of slope one. The coefficient of $2^h$ forces its exponent offset to be the same as the exceptional offset by oddness, and then requires $W_2(A)=3W_4(B)$, contradicting $1\equiv3\bmod4$. With two exceptional marks the polynomial has both nonzero linear and quadratic coefficients. Its degree and positivity force two high ordinary marks both of slope one. With their offsets $c_1,c_2$ and the exceptional offsets $d_1,d_2$, comparison at degree two gives
$2 W_3(A)2^{c_1+c_2}=12 W_5(B)2^{d_1+d_2}.$
The two moments are odd, forcing $c_1+c_2=1+d_1+d_2$ and hence $W_3(A)=3W_5(B)$. But $W_3(A)\equiv W_1(A)=W_3(B)\equiv W_5(B)\pmod4$ since all weights are even. This contradicts oddness. Thus for tails with one or two marks, the $O(\log X)$ translation bound holds for **every finite base**, and exact bases have only finitely many computable candidates.

## All scales and every base

The low-base assumption can be removed when the high coordinates vary independently. Fix any finite $B$, including $B=\varnothing$. Introduce $d$ independent integer parameters $e_i>\max B$ through height $X$. Each contributes either a single exceptional mark $e_i$ or a prescribed adjacent pair $e_i,e_i+1$. Require all resulting marks to be distinct. Let $n$ be the total number of exceptional marks, including $B$. All constants in this paragraph may depend on $n$ and $B$. The number of parameter tuples permitting any finite ordinary solution is
$
 O_{B,n}(X^{d-1})\quad(d\ge2),\qquad
 O_{B,n}(\log(2X))\quad(d=1).
$
In particular, for **every fixed odd $n\ge3$**, the number of $n$-element exceptional supports through $X$ containing an adjacent pair and permitting a collision is **$O_n(X^{n-2})$**. There are $\Theta_n(X^{n-1})$ such supports before the exclusion. Represent each set by choosing any one of its adjacent pairs and treating all remaining marks as singletons. Conversely, the expected order of the denominator follows, for instance, by placing the pair and remaining marks in disjoint ordered subintervals, which gives a positive constant multiple of $X^{n-1}$. The ordinary support in this result is fully unrestricted.

To prove the claim, sort the independent parameters and take the top cluster formed by working downward from the largest until successive parameters have ratio greater than $K=16(n+1)$. Let $h$ be the smallest parameter in that cluster and choose dyadic $H$ with $H\le h<2H$. All lower parameters are less than $2H/K$; all parameters in the cluster are between $H$ and $2K^nH$. Let $B'$ include the lower marks and the original base. For $H$ above a threshold depending only on $n$ and the original $B$, the low moment $N'=W_3(B')<2^H$: use the earlier factorial upper bound and $\sum B'\le\sum B+n(2H/K+1)$. All of $B'$ lies below $H$. The box imposes a unique low ordinary prefix $L$, and $D=W_1(L)-N'\ge0$. The number of high ordinary marks is bounded just in terms of $n$, by positivity and $\log_2 W_3(T)\le 2nK^nH+O_{B,n}(1)+O(H)$.

If $D>0$, the fixed-subset-sum argument already puts the top parameters on a bounded number of proper hyperplanes. If $D=0$, partition the whole relation after cancelling constants into minimal zero blocks. In each block every positive ordinary singleton has some negative exceptional subset term, so for a fixed merger profile its exponent has the form
$
 v_i=c_i+\sum_{j\in J_i} e_j
$
when summing over individual exceptional marks, absorbing the offsets of adjacent upper members into the integer $c_i$. Consequently each ordinary high weight is a fixed rational power of two times a nonconstant monomial in the independent variables $Z_j=2^{e_j}$. The exponents of those monomials are nonnegative. Substitute this finite list of monomials into the two exact moment polynomials.

Their difference cannot be the zero polynomial. Set all but one independent $Z_j$ equal to zero. The constant terms agree by $D=0$. The remaining exceptional factors correspond to either one high weight or an adjacent pair; the ordinary factors with a surviving positive power of $Z_j$ have positive dyadic coefficients. For one exceptional weight, degree one forces one ordinary weight, and comparison of the coefficient gives $W_2(L)=3W_4(B')$ after cancelling the uniquely determined power of two. This is impossible modulo four. For a pair, the positive linear and quadratic terms force two ordinary weights of degree one. Comparison of the quadratic coefficient gives $W_3(L)=3W_5(B')$ after cancelling powers of two, contrary to $W_3(L)\equiv W_1(L)=W_3(B')\equiv W_5(B')\bmod4$. These arguments allow negative offsets $c_i$ since comparison uses the ordinary valuation of a nonzero rational dyadic coefficient. They are also valid when some of the substituted ordinary weights disappear on the chosen coordinate axis.

After collecting coincident monomials, a nonzero polynomial vanishing on a dyadic tuple must have at least two distinct monomials tied for least 2-adic valuation. Their exponents differ as vectors, so this imposes a **proper affine hyperplane** on the top parameters. The number of possible partitions, relative merger profiles and pairs of terms is bounded entirely in terms of $n$, even though the coefficients vary with the lower tuple. The hyperplanes and their constants may depend on that tuple.

If the top cluster has $t$ parameters, each lower tuple therefore allows $O_n(H^{t-1})$ top choices. For the $d-t$ lower entries there are $O_n(H^{d-t})$ choices. There are only a bounded number of choices of ordering, designated pair and top cluster. The contribution of this dyadic shell is $O_{B,n}(H^{d-1})$. Summation over $H\le X$ gives the claimed bound. Bounded $H$ is harmless because every parameter is then at most $2K^n H$. This argument treats widely separated and comparable supports alike.

## Uniform counting

When $C=2$, take $m\le2r$ high ordinary marks. The displayed relation has at most $N=2^{2r}+2^r$ terms. Choosing $m$, a minimal block and a distinguished right-hand term, then all profile mergers, costs at most
$$
 (2r+1)\,2^N N\,N^{2N}=\exp(O(r4^r)).
$$
Each hyperplane contains at most $(H+1)^{r-1}$ ordered high tuples. The number of unordered $r$-subsets is at least $(H/r)^r$, so the exceptional proportion is at most $H^{-1}\exp(O(r4^r+r\log(r+2)))$ in the claimed growing range. For a designated high pair, the analogous parametrization uses $r-1$ independent coordinates. For example, placing its lower member and the remaining $r-2$ marks in separate ordered subintervals of lengths comparable to $H/r$ gives at least $(cH/r)^{r-1}$ distinct supports for an absolute $c>0$. The upper bound loses at most an additional factor polynomial in $r$ when taking the union over the pair locations. This proves the asserted proportion with or without that condition.

For fixed $r$ and freely positioned high marks through $X$, set $H=\lfloor X/A\rfloor$, $A=\max(2,\log_2\log X/(4r))$. The configurations with any high mark below $H$ number $O_r(X^r/A)$. In the remaining box the number of high ordinary marks is at most $rA+O_{B,r}(1)$. Therefore the logarithm of the profile count is $O_{B,r}(rA\,2^{rA})=o(\log X)$. The candidate hyperplanes account for at most $X^{r-1+o(1)}$ tuples. This proves the fully unrestricted-position estimate.

The program checks all four coefficient congruences on 4,096 fixed supports and the large-gap decomposition on 23 additional clustered examples, including five exact low bases. It checks the valuation-merger enumeration against all 3,234 sampled exponent profiles, including each of their nondegenerate relations. It also checks the unique ordinary prefix and exact ordinary decoder on 14,436 independent-tail sets, plus 1,248 translated configurations. [Verifier](verify-sparse-remote.cjs) · [Replay](sparse-remote-check.json)
