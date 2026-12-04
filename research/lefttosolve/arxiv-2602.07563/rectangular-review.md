# Independent review of the normalized queue proof

The rectangular estimate and the separate obstruction to a pathwise common-half-plane argument pass this mathematical review. The former proves zero-freeness for every integer $1\le k\le\min(m,n)$ with $\max(m,n)\ge18k^{5/2}$. The public problem brief already attributed the broader sufficient condition $\max(m,n)\ge k+12k^{5/2}$ to IbnouT. The reviewed calculation gives a different proof within that region. The restricted parameter range, dependence on Wästlund's Theorem 8 and outstanding formalization of the integral are explicit. The final section derives a broader sufficient condition from the same recurrence. [Problem brief](https://lefttosolve.com/p/arxiv-2602.07563/agent.txt)

| Reviewed file | SHA-256 |
| --- | --- |
| `rectangular-cayley.md` | `04c8730dcc88882205cb28113914a704a7abb929902902a9511e6c0815756c52` |
| `queue-cayley.md` | `5c0ae0bbaf1c8efea2e858b57a8adfbb2df960ed587238b9341a3284a8b9a459` |

## Recurrence and endpoints

Use the queue recurrence from the earlier W08 packet, with its published Theorem 8 identification and the corrected square-corner convention in the prior review. Transpose the matching matrix so the large dimension is $m$. In the claimed region $m>k$, so every stage-ending rate $m-i$ is positive. The other dimension can be exactly $k$. At $i\ge1$, $n-k+i\ge1$. Here $a_i=ni/[k(n-k+i)]\le1$, and the sequence is nondecreasing because $n-k\ge0$. The initial row is set directly. [W08 queue derivation](https://github.com/tharunekam/math-work/blob/c553f8934821ffbee3e332ab45d1e6b2c5a12ac5/research/math-fleet/workers/w08/runs/20261203T2155Z-resume/wastlund/queue/derivation.md)

Let $d=i-j$ in the endpoint recurrence, and divide by $m(1-a_i u)H_i$, where $H_i/H_{i-1}=(m-i)/[m(1-a_i u)]$. The first term becomes $Q_{i-1,d}$. The second becomes $(i-d+1)w_i Q_{i,d-1}/m$. The multiplier on $Q_{i,d}$ is $x=1-d/i+(d/i)(1-i/m)w_i$. Since $|a_i u|<1$, the identity $2\Re w_i-1=(1-|a_i u|^2)/|1-a_i u|^2$ gives $\Re w_i>1/2$. In particular the row recurrence divides only by nonzero numbers. The $d=0$ terms are exactly the no-death contributions. When $d=i$, the out-of-range term $Q_{i-1,i}$ is zero. All terms defining $H_k$ are nonzero.

## Before and after the first crossing

A path through stage $i$ ending with $d$ deaths has one stage-ending jump at each stage, $d$ death jumps, and one extra holding immediately after each death. Conditional on event type, the holding time is still exponential of rate $m-e$ when $e$ deaths have already occurred. The death probability has numerator equal to the current number of live particles. Thus a nondecreasing list of death stages specifies a path once particle identities have been summed out. Repeated deaths within one stage are included. When the population falls to zero the next holding has unit transform.

For $0\le b\le a\le1$, the squared ratio $|(1-au)/(1-bu)|^2$ on the unit circle decreases with $\Re u$, with derivative sign $-(a-b)(1-ab)$. The maximum is $(1+a)^2/(1+b)^2$, with equal parameters giving the constant ratio. A death at stage $r$ can affect a first holding only at stages strictly after $r$. Its charge for those paired factors is at most $\exp(\sum_{j=r+1}^i1/j)\le i/r$. Its jump probability is at most $r/(m-k)$. The extra holding uses the *post*-death scale and has modulus at most $2s_r$. The ending jump at stage $j$, taken after $D_j$ cumulative deaths, has probability $(m-j)/(m-D_j)$. Its ratio against the no-death ending jump is $m/(m-D_j)$. The product of those ratios is at most $\exp(kd/(m-k))$. Multiplying and summing at most $k^d$ stage lists yields the stated initial bound. Equality in $s_r\le4\sqrt{k}$ is covered. The conversion to $h^d$ uses $(m/(m-k))e^{k/(m-k)}\le(18/17)(17/16)=9/8$.

At the first strict crossing $i_0$, for all $j\ge i_0$ the same disk ratio with $a=a_j,b=a_{i_0}$ gives $s_j\ge s_{i_0}/2>2\sqrt{k}$. This controls possible later decreases in $s_j$. For $1\le d\le i$, write $\tau=d/i$ and $c=1-i/m$. Expansion using $\Re w_i>1/2$ gives
$$
 |x|^2-1\ge -(2-c)\tau+(1-c)\tau^2+c^2\tau^2s_i^2.
$$
Because $\tau s_i^2>4$ and $c\ge17/18$, the coefficient left after absorbing the linear term is at least $(17/18)^2-19/72>1/2$. Rationalizing the resulting lower bound on $|x|-1$ gives its reciprocal at most $4/(\tau s_i)^2+\sqrt2/(\tau s_i)$. Multiplying by $(i-d+1)s_i/m$ bounds the injection by $(4k^3/s_i+\sqrt2 k^2)/m\le4k^{5/2}/m$. Lexicographic induction in $(i,d)$ uses $Q_{i-1,d}$ and $Q_{i,d-1}$, including $i_0=1$ or $i_0=k$. The finite sum $\sum_{d=1}^k2^{-d}<1$ is strict even when $m=18k^{5/2}$. The separate case $m=k$ cannot arise after the stated orientation.

## One-death phase obstruction

For $n=k\ge4$ the one-death path with its death at $r$ has initial factors of scale one through $r$, then scale $b_j=m(j-1)/(j(m-1))$ for $r\le j\le k$. Moving the death from $r$ to $r+1$ multiplies its conditional transform by $b_r+(1-b_r)w$. The paths' positive probabilities leave the rays unchanged. At $w=1+8\mathrm i$, the normalized rays for deaths at stages 1, 3 and 4 lie respectively on the positive real axis and strictly in quadrants II and III. In the smallest case $m=5,n=k=4$, their representatives satisfy $2600+59(-23+11\mathrm i)+33(-113-59\mathrm i)/3=0$. For all $m>k\ge4$, $1-b_2\ge3/8$, $1-b_3\ge1/6$, and the two products have the claimed strict signs. Positive multiples of the quadrant II and III rays cancel the imaginary parts with a strictly negative real sum. The common-half-plane obstruction follows. The actual transform uses specified probabilities, so its nonvanishing remains compatible with this obstruction.

This review checked the algebra, path counting, constants, endpoints and scope. It used the existing Theorem 8 identification and performed no Lean compilation or official catalog check.

## A sharper sufficient condition

The normalized queue also proves the following rectangular bound. For any integers $1\le k\le\min(m,n)$ with $\max(m,n)\ge8k^{5/2}$, $F_{k,m,n}(z)\ne0$ whenever $|z|<mn/k$. Transpose to put the large dimension at $m$. For $k=1$ the minimum of $mn$ independent unit exponentials has transform $(1-z/(mn))^{-1}$. Hence assume $k\ge2$, so $m/k\ge8k^{3/2}\ge16\sqrt2>22$. Retain the reviewed notation, with a new first-crossing threshold $S=(7/2)\sqrt{k}$ and $h=4k^{5/2}/m\le1/2$.

The post-death holding has transform $(1-bu)^{-1}$ where $b=a(1-g)$ and $0\le g\le1$. For the relevant $w=(1-au)^{-1}$ and $s=|w|$,
$$
 \frac1{|1-bu|}=\frac{s}{|1-g+gw|},\qquad
 |1-g+gw|^2\ge 1-g+g^2s^2\ge1-\frac1{4s^2}.
$$
The first inequality uses $\Re w>1/2$. The second follows by completing the square in $g$. If $2\le s\le S$, the extra holding is at most $4s/\sqrt{15}\le(14/\sqrt{15})\sqrt{k}$. At $s<2$ the earlier bound $2s<4$ suffices because $k\ge2$ and $4\le(14/\sqrt{15})\sqrt{k}$. These bounds cover $g=0,1$.

Execute the initial path calculation with this new holding bound. Since $M=m-k\ge21m/22$ and $k/M\le1/21$, we have $(m/M)e^{k/M}\le(22/21)(21/20)=11/10$. The coefficient per death, including the count of stage lists, is at most
$$
 \frac{14}{\sqrt{15}}\frac{11}{10}\frac{k^{5/2}}m
 =\frac{77}{5\sqrt{15}}\frac{k^{5/2}}m<h .
$$
The strict inequality is $77^2=5929<6000=20^2\cdot15$. This proves $|Q_{i,d}|\le h^d$ through the small-$s$ stages.

Following the first strict crossing, the disk ratio gives $s_i>S/2=(7/4)\sqrt{k}$, hence $\tau s_i^2>49/16$ for $\tau=d/i\ge1/k$. Retaining the weaker $c=1-i/m\ge17/18$, the coefficient of $\tau^2s_i^2$ left after the linear term is absorbed is at least
$$
 (17/18)^2-(19/18)(16/49)>\tfrac12 .
$$
The reviewed tail calculation therefore bounds the injection divided by $|x|-1$ by
$$
 \frac{4k^3/s_i+\sqrt2\,k^2}{m}
 \le\left(\frac{16}{7}+1\right)\frac{k^{5/2}}m < h .
$$
Here $\sqrt{2/k}\le1$. The same induction and the strict finite geometric sum finish the proof. This includes the integer endpoint $m=8k^{5/2}$ whenever it occurs, all $n\ge k$, and paths with no crossing. It yields a larger sufficient region than the particular earlier $k+12k^{5/2}$ condition reported in the public brief. The balanced all-size problem and the formal bridge to the registered integral remain open.
