# Two symmetric holding factors for every rectangular matching board

Write $H_a(u)=(1-au)^{-1}$ and let $2\le k\le m,n$. The actual normalized queue transform admits
$$
 F(u)=H_{n/[k(n-k+1)]}(u)\,H_{m/[k(m-k+1)]}(u)
       \sum_P p_P\prod_{a\in P}H_a(u),
$$
where the sum is finite, $p_P\ge0$, $\sum p_P=1$, all remaining scales lie in $[0,1]$, and $|P|\le2k-3$. The two displayed factors interchange on transposition. The rational continuation is therefore zero-free for $u\ne1$ with $|\arg(1-u)|<\pi/(2k-3)$. This covers the full slit plane at rank two. At larger ranks the centered normalized disk $|u|<\sin(\pi/(2k-3))$ is included. The consequent assertion about the actual exponential integral uses its catalog disk.

**First stage.** Every first-stage path starts with one particle and incurs the same holding, of scale $a_1=n/[k(n-k+1)]$. Subsequent rows prepend their scales to the stored list and preserve this common suffix. Delete that factor in every atom. It has no pole in the slit plane.

**Last stage.** Put $\nu=m-k$. For the final endpoint with $r$ survivors, the recorded head scale is
$$
 a_r=\frac m k\frac{h}{\nu+h},\qquad h=\max(1,r).
$$
Indeed, at endpoint zero the final event was the last particle death; at positive $r$ it was horizon expiry with $r$ surviving particles. In the final row the additional coefficient from expiry is $\nu$, which leaves the list of scales unchanged, also when its value is zero. The first and last holds belong to different stages for $k\ge2$. In particular every endpoint path reaching the final row contains at least two holdings. Set $b=a_0=a_1^{\rm last}=m/[k(m-k+1)]$. For $r=0,1$ remove the head $H_b$ outright. For $r\ge2$ we have $a_r\ge b>0$, and on the slit plane
$$
  H_{a_r}(u)=H_b(u)\left[\frac{b}{a_r}
          +\left(1-\frac{b}{a_r}\right) H_{a_r}(u)\right].
$$
Split that atom in these two proportions, deleting the head in the first copy and retaining it in the second. The proportions are independent of $u$ with sum one.

**Length.** The original path certificates give simultaneously $|P|\le2k-1$ and $|P|+r\le2k$. For $r=0,1$ the first and last holdings disappear, leaving at most $2k-3$. For $r\ge2$, the original path already has at most $2k-2$ holdings; deletion of the compulsory first-stage holding suffices even in its longer copy. All coefficients remain nonnegative. The [positive-path wedge](SHARP_POSITIVE_PATH_WEDGE.md) applies with $L=2k-3$.

The argument uses the complete endpoint information and the actual scale order, beyond the generic path bound. It does not establish optimality of this sharper angle for matching boards. At rank two it places any zeros and poles of the continuation on the positive real slit.
