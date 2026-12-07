# A 22/49 lower slope for the two nonsquare prime classes modulo five

Let P consist of primes congruent to 2 or 3 modulo 5. Write Y_P(x) for the greatest number of consecutive integer sites covered by choosing one residue class for every p in P up to x. Then

$$\liminf_{x\to\infty}Y_P(x)/x\ \ge\ 22/49.$$

The earlier proof gave 11/25 by matching interior prime sites. The same prime-forms counts support targets outside the cutoff. Such a target need never supply a row. This strengthens the 264077/600000 bound in the ten-program construction. The result concerns fixed restricted prime support and gives no upper estimate on the unrestricted catalog Y. The proof here is a paper deduction from the cited unconditional prime-counting and matching theorems.

## A matching of signed prime sites

Fix $1<b<55/49$, put $y=bx$, and write $L=\log x$. For $N=\lfloor(y-2)/5\rfloor$, use the affine integers $5(j-N)+2$, $0\le j\le2N$. They range from at least $-y$ to at most $y$. Every absolute value is positive and nonsquare modulo 5, so it has a prime factor in P. For $s\in P$, call its site the unique signed prime congruent to 2 modulo 5, when this site is present. For exterior targets keep a fixed positive margin from $y$ so both signs occur. The original p-row contains all sites at which p divides the affine integer.

For every fixed small $\tau>0$, use payers in P in $(y/11+\tau x,y/5-\tau x)$. For a sufficiently small fixed $h>0$, use prime pairs $q,r$ satisfying $q+r=10p$, $q\equiv2$, $r\equiv3\pmod5$, and $|q-5p|<hx$. For example take $h=\tau$. Both signed sites $+q,-r$ lie within the interval with room at both ends. Their positive magnitudes always exceed every payer, so all three roles are distinct. The prime forms and the five-form systems sharing each possible role are exactly those in the [degree-concentration proof archived in math-work #390](https://github.com/tharunekam/math-work/pull/390). For a fixed payer the normalized cross-sectional width is $2h$. At a fixed recipient it is at most $2h/5$, independent of b. The prime densities in the three roles are $1/2,1/4,1/4$. The fixed payer degree prediction is D, and the recipient maximum prediction is $2D/5$. The same second moments show that after $o(x/L)$ exceptional payers are removed every remaining payer has degree at least $.90D$ and the maximum recipient degree is $.43D$. For each set of payers A, bipartite edge coloring produces a matching of size at least $(.90/.43)|A|>2(|A|-1)$ in the union of their links. Aharoni–Haxell gives one pair per payer, jointly vertex-disjoint. The number T of payers so served is

$$T=\left(\frac b2\left(\frac15-\frac1{11}\right)-\tau+o(1)\right)x/L.$$

The word "recipient" here describes a signed prime *site*. The first- and second-moment estimates count the same systems even when these primes exceed x. All three primes remain in compact positive multiples of x. The arithmetic forms and their local factors are unchanged. [Green and Tao, Corollary 1.7](https://arxiv.org/pdf/math/0606088) · [Aharoni and Haxell, Corollary 1.2](https://doi.org/10.1002/1097-0118%28200010%2935%3A2%3C83%3A%3AAID-JGT2%3E3.0.CO%3B2-V)

## Accounting for rows and holes

Move each matched payer to the common class of its two sites: their index difference is $(q+r)/5=2p$. An internal recipient $s\le x$ now releases one old row, and an external one already fills one hole. The rows 2,3,7 stay fixed. Every moved or released old prime exceeds $y/11$. Thus any of its sites except the signed prime itself has cofactor between 2 and 10. This cofactor has a factor in 2,3,7 since the affine integers are coprime to 5. All composite sites are consequently safe.

Let E be the actual number of prime holes above x, so $E\le((b-1)/2+o(1))x/L$. If J of the matched targets are internal, $2T-J$ are external. There are exactly J free internal rows. The only sites requiring repairs are the T old payer sites and at most $E-(2T-J)$ unmatched exterior sites. Their total is $E-T+J$. Therefore $T\ge E$ suffices, regardless of how pairs straddle the cutoff. All selected and reassigned rows are primes at most x.

The strict inequality $b(1/5-1/11)>b-1$ is equivalent to $49b<55$. Choose fixed $\tau$ small compared with that margin and then let x grow. The covered length is $2N+1=(2b/5)x+O(1)$. Letting $b$ tend upward to $55/49$ gives $22/49$. The finite 45,571-site certificate has its own direct arithmetic proof.
