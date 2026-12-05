# Quadratic digits for adjacent factorial moments

Use the notation and the leading-term exclusion proved in RunSeparation.md. The ordinary support is arbitrary. An exceptional shape is normalized to minimum weight 1 with actual scaling $M=2^R$ and normalized mask $n$. Write $P$ for the normalized support of $3n$ and $b(a)=\sum_{j:\operatorname{bit}_j(a)=1}4^j$. Assume the width of the exceptional shape is at most $R-1$. The first binary block forces every weight of $MP$ in the ordinary support. Any extra ordinary weight is at least $4M^2$.

There is a second forced block. If $e_2$ denotes the sum of pairwise products of the weights, the difference between the exceptional moment and the ordinary moment of $MP$ is congruent modulo $M^3$ to $M^2C(n)$, where
$$
 C(n)=12e_2(T)-2e_2(P)=b(3n)-6b(n)-3n^2.
$$
Here $T$ and $P$ have normalized weights and $2e_2(T)=n^2-b(n)$. Every further ordinary weight $x$ changes the moment by $xW_2$, with $W_2\equiv1\bmod M$. Therefore in a collision the binary pattern of the extra ordinary weights in $[M^2,M^3)$ is exactly the least nonnegative residue of $C(n)$ modulo $M$, scaled by $M^2$. In particular each 1-bit forces a distinct extra weight.

## Three carry positions

Retain the no-singleton hypothesis and let there be exactly three one-index gaps, with latter normalized run starts $v_1,v_2,v_3$. All other gaps have at least two missing indices. Then the preceding proof extends to this case without changing the window or bounding the cardinality.

The initial run has at least two indices, so $n\equiv3\bmod4$. We have $n\ne7$ and $C(7)=0$. Set $u=v_2(n-7)\ge2$. The lowest $u$ bits of $n$ and 7 agree, and so do those of $3n$ and 21. Each difference $b(n)-b(7)$ and $b(3n)-b(21)$ is a multiple of $2^{2u}$. Since $n+7\equiv2\bmod4$, the valuation of $3(n-7)(n+7)$ is $u+1<2u$. Thus $v_2(C(n))=u+1$ exactly. If the first run has length two then $u=2$, if its length is at least four then $u=3$, and otherwise $u$ is the start of the next run. Every $v_j$ is at least $u$, and $u$ is at most the width minus one because each run has at least two weights. Consequently $R>u+1$.

If there are at least three extra ordinary weights the leading-factor contradiction in RunSeparation.md applies. Otherwise parity forces exactly one. The quadratic digits force its value to be $2^{u+1}M^2$. Hence the ordinary cardinality is $m-2$ and its product relative to the exceptional product is
$$
 2^{m+u+1-R-\sum_j(v_j-1)}\le1
$$
since $m\le R$ and $u+1\le3(u-1)\le\sum_j(v_j-1)$. The upper ordinary leading-factor bound lies strictly below the exceptional leading term, as in the two-carry proof.

## An unbounded number of adjacent runs

Let $q\ge1$. Start the exceptional shape with a run of length three and append $q$ runs of length two, always leaving precisely one missing index between successive runs. Its normalized mask, cardinality, and width are
$$
 n_q=7+48(8^q-1)/7=(1+48\cdot8^q)/7,\quad m=2q+3,\quad w=3q+2.
$$
At every absolute translation satisfying $R\ge w+1$ this shape is excluded, for **every** ordinary support, including even cardinality. Both the number of close gaps and the size of the exceptional support can be arbitrarily large.

The low $L=3q+3$ digits of $n_q$ and $3n_q$ equal those of $1/7$ and $3/7$, respectively. Fractions with odd denominator denote their inverses modulo $2^L$; the following geometric series can equivalently be truncated modulo that power. The bits of $1/7$ are at positions $0,1,2$ and at $4+3j,5+3j$ for $j\ge0$. The bits of $3/7$ are at $0,2$ and at $5+3j$. Thus
$$
 b(1/7)=21+1280/(1-64)=43/63,\qquad b(3/7)=17+1024/(1-64)=47/63 .
$$
The low $L$ digits of $C(n_q)$ coincide with those of $-1504/441=-32\cdot47/441$. After five zero bits this fraction has a repeating 42-bit word, the low-to-high digits of
$$
 A=47(2^{42}-1)/441=468726045401 .
$$
Indeed $-47/441=A/(1-2^{42})$. There are 23 set bits in this word. For $q=1,\ldots,14$ the popcounts in the first $3q+3$ digits are $1,2,4,6,8,10,13,16,16,17,18,19,21,23$. Advancing $q$ by 14 appends 42 periodic bits and adds 23 ones, since $3q+3\ge6$. Hence there are at least $q$ mandatory extra weights for all $q$.

The first forced block loses exactly $q$ bits through the carries at the $q$ close gaps. The second block supplies at least $q$ extra weights. The mask product formula and the fact that each extra contributes at least $4M^2$ give ordinary cardinality at least $m$ and ordinary product at least $2^m$ times the exceptional product. The verified leading comparison proves the contradiction. The accompanying finite program checks the exact integer identities, base popcounts and repeat count. The unbounded conclusion uses the displayed periodicity argument.
