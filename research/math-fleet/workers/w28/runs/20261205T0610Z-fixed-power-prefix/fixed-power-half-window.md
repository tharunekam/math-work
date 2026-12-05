# Two finite counts at the endpoint power, and a one-sided test

This supplements “A finite Euler-product test at a power-shortened prime cutoff,” Git blob 82570081dee5b5782afd262e4d857337afa3cb73. Use its notation for $Y,Y_P,y,h,Z=1/h$, and put $\theta=30/43$. Allow any cutoff function $P_h$ with
\[
 \frac{\log P_h}{\log(1/h)}\longrightarrow\alpha,\qquad \theta\le\alpha<1 .
\]
Let
\[
 A_-(h)=h^{-1}\Pr(y-h\le Y_{P_h}<y),\qquad
 A_+(h)=h^{-1}\Pr(y\le Y_{P_h}\le y+h).
\]

**Two-sided test.** For finite $L\ge0$, the ordinary derivative of the full logarithmic CDF at $y$ equals $L$ if and only if both $A_-(h)$ and $A_+(h)$ tend to $L$.

**One-sided test.** The left derivative of the logarithmic CDF equals $L$ if and only if $A_-(h)\to L$. In totient-ratio coordinates this is the right derivative at $x=e^{-y}$, with value $L/x$. The strict exclusion of $Y_{P_h}=y$ in $A_-$ matters at attained centres.

## Endpoint of the prime theorem

Equations (2) and (3) of the main paper, and the integrated upper bound for a bounded multiple $jw(p)$, still hold for $P=P_h$ at the endpoint $\alpha=\theta$. Indeed choose $\delta>0$ small and apply their original proof above $U=Z^{\theta+\delta}$. On $P<p\le\min(T,U)$ sum dyadic boxes at scales $Q$. The unweighted count of candidate primes at a fixed $v$ is $O_I(hQ^2/\log Z)$ by Brun–Titchmarsh, since $hQ^2\ge Z^{2\theta-1-o(1)}$ throughout. The relevant $v$ satisfy $|v-y|\ll_{I,C,j}1/Q$, using $b\le C/T$ and $h=o(1/T)$. With the odds inserted, the integrated contribution of a box is $O_{I,C,j}(hD_*/\log Z)$. The number of boxes is $O((\delta+o(1))\log Z+1)$ and the corresponding total prime odds are $O(\delta)+o(1)$. If $U<T$, apply the preceding strict-exponent proof on $(U,T]$ with the same $b$; if $U\ge T$ only the discarded part occurs. Thus the endpoint incurs at most $O(\delta)D_*+o_\delta(1)D_*$ in (2), and $O(\delta)+o_\delta(1)$ in (3) when $D$ is bounded. First take the upper limit, then $\delta\downarrow0$. For $\alpha>\theta$ a strict exponent margin is already available. These arguments apply to $P_{ch}$ at scale $h$ for any fixed $c>0$.

## Fixed multiples of the observation scale

If both finite counts are bounded, the bootstrap for the symmetric upper density in the main paper uses the prefix at cutoff $P_{2h}$ in place of $P_h$, since the bounded counts at scale $2h$ control the probability of the whole prefix window $[y-2h,y+2h]$ for that cutoff. All changes of cutoff here preserve the exponent limit and the factor $2\lambda$ with $\lambda=\log(1/\alpha)$. Thus the full symmetric upper density is bounded.

Suppose this upper density is bounded. For any fixed $c>0$, the cutoffs $P_h,P_{ch}$ have logarithms differing by $o(\log Z)$. Let $p_0,p_1$ denote the smaller and larger cutoff. For any fixed bounded interval $I$, the two prefix probabilities of $y+hI$ differ by $o(h)$. To verify this, couple them by using the same prime bits. If the smaller prefix hits and there is a mark in $(p_0,p_1]$, the probability is $o(h)$ by independence, since the prefix hit has probability $O_I(h)$ and the band has total prime odds $o(1)$. The prefix upper bound follows by requiring no marks up to $Z$ after its cutoff and a post-$Z$ tail at most $h$, with probability bounded below. For a larger-prefix hit with such a mark, require independently no marks in $(p_1,Z]$ and a post-$Z$ tail at most $h$. This puts the full value in an enlarged window, with the same marked prime. The summed one-mark deletion bound over $(p_0,p_1]$ is $o(h)$: each dyadic box costs $O_I(h/\log Z)$ by the same interval sieve as above and there are $o(\log Z)+O(1)$ boxes. This proves the comparison, including endpoints.

Apply this comparison to the two counts at each fixed scale $ch$ as well as $h$. It gives the asymptotic $Lc h$ for the prefix at cutoff $P_h$ on the two corresponding centered half windows of width $ch$. Differences and endpoint squeezing then give $Lh|I|+o(h)$ for every fixed translated interval. More explicitly the strict lower-side distribution of positive distances $y-Y_{P_h}$ has cumulative on $(0,c]$ after scaling, and the upper-side one has cumulative on $[0,c]$. Limits $Lc$ are continuous for $c>0$, and the centre atom is $o(h)$ by the upper-side bound at arbitrarily small fixed $c$. The main theorem and the endpoint extension now prove the two-sided test in both directions.

## Keeping a single side

Put $D_-(t)=\mu([y-t,y])/t$. If $A_-(h)$ is bounded, the same bootstrap with the smaller half-window $E=\{y-h\le Y\le y\}$ and cutoff $P_{2h}$ gives
\[
 D_-(h)\le C+(\lambda+o(1))\sup_{t\ge2h}D_-(t).
\]
For the unmarked alternative with $W_Z\le h$ the prefix is in $[y-2h,y)$, since $W_Z>0$ almost surely by independent Borel–Cantelli. All deleted locations in the one-mark estimate lie below $y$. For the middle primes the cumulative $J(u)$ costs only $(u+b)\sup D_-$, so its coefficient is $\lambda$. The terminal boxes and tail use intervals $[y-C/Q,y]$ and $[y-C h,y]$ respectively, enlarged below to have radius at least $2h$. This yields bounded $D_-$. A preexisting finite full left derivative gives that boundedness directly.

For an interval $I$ strictly inside $(-\infty,0)$ the needed coupling uses $W_Z\le\epsilon h$ with $\epsilon$ small relative to the distance to zero. Deleting a mark and enlarging the final interval then uses only $D_-$; all expected-tail and marked-box errors for such windows are as before. The compactly negative prefix probability is itself $O_I(h)$ by requiring no marks to $Z$ and $W_Z\le\epsilon h$. The comparison between the cutoffs $P_h,P_{ch}$ likewise holds for those intervals. The following bound extends both transfers to the point $y$ with the prefix endpoint strictly excluded.

For $0<u\le\epsilon h$, on the bin $u/2< y-Y_P\le u$ require no marks in $(P,V]$ with $V=\max(P,8/u)$ and require the post-$V$ tail to be at most $u/4$. The two requirements are independent of the prefix, with combined probability $\gg\log P/\log V$. Indeed the no-mark probability is given by Mertens, and the expected tail is $O(1/(V\log V))$. They place $Y$ in $[y-u,y)$, of mass $O(u)$ by bounded $D_-$. Consequently the prefix-bin mass is $O(u\,\log V/\log P)$. Summing at $u=2^{-j}\epsilon h$ gives
\[
 \limsup_{h\downarrow0}h^{-1}\Pr(0<y-Y_P\le\epsilon h)\ll_\alpha\epsilon .
\]
This is uniform for the finitely many cutoff functions $P=P_{ch}$ in each comparison. A full hit within $\epsilon h$ of $y$ likewise costs $O(\epsilon h)$ on the lower side. The prefix atom exactly at $y$ cannot produce a full value below $y$.

If $A_-(h)\to L$, applying the cutoff comparison to the same count at $ch$ for each $c>0$ now gives flat prefix mass on every fixed negative interval, including intervals ending at zero with zero excluded. The no-mark transfer gives the corresponding $\alpha L|I|$ coefficient on the full law restricted to the avoidance event. For these lower-side intervals equation (5) of the main paper still holds using only bounded $D_-$: for $P<p\le S$ one has $w(p)\gg h$, so the shifted kernels are entirely below $y$, and the terminal and tail estimates for negative windows also stay on that side. Bonferroni and the contraction (7), taken on $[-1,0)$, prove $H_-=0$. Conversely a left derivative $L$ gives $H_-=0$, hence the same factorial-moment and avoidance argument gives prefix flatness on every fixed compactly negative interval. The dyadic bin bound extends it to $[-1,0)$, establishing $A_-(h)\to L$.

The one-sided bin argument uses the same avoid-and-truncate comparison as the earlier w28 note “Right prime fibres and the contribution of large crossing primes” for the prime cutoff $p\asymp1/h$. No part of this test establishes the existence or nonexistence of a finite positive derivative at an individual centre.
