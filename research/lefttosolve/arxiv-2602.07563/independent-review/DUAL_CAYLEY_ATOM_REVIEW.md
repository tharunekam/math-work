# Independent check of the rectangular Cayley atom

In the coordinator's dual comparison let $A_i=ni/[k(n-k+i)]$ bound the first holding of row $i$. Label each extra positive holding by the death immediately preceding it, and let $B_d=m(k-d)/[k(m-d)]$ bound the holding following cumulative death $d$, $1\le d<k$. Pad an absent extra slot with scale zero. The comparison of one actual factor of scale $a$ with its reference $r\ge a$ has transform $(1+(1-r)t)/(1+(1-a)t)$ in $u=t/(1+t)$. Its mixture has zero atom $(1-r)/(1-a)$ when $a<1$, and its atom is one when $a=r=1$.

For the death bound, after cumulative death $d$ at row $i$ the surviving population is $i-d>0$ and its scale is $mn(i-d)/[k(m-d)(n-k+i)]$. Its ratio to $B_d$ is $n(i-d)/[(k-d)(n-k+i)]\le1$, with cross-product difference $(k-i)(n-k+d)$. The first-slot comparison follows by monotonicity in population. Thus every complex comparison factor is the Laplace transform of a mixture of an atom and an exponential of scale in $[0,1]$.

The total zero atom is exactly $k!/k^k$. For $m>k$, any death before the final row leaves $h<k$ at entry to that row. Its actual first scale $mh/[k(m-k+h)]$ is strictly smaller than $A_k=1$, eliminating the atom. For $m=k$, let $i<k$ be the stage of the first early death. If $i=1$, the slot after cumulative death one is absent. Otherwise that slot's scale is $n(i-1)/[(k-1)(n-k+i)]<1$, since the cross-product difference is $(k-i)(n-k+1)>0$. In either case reference $B_1=1$ eliminates the atom. The case $k=1$ has just the common unit holding and dual residual zero.

Consequently it suffices to sum the paths with no death in the first $k-1$ rows. The probability of this prefix is $(m-1)_{k-1}/m^{k-1}$, using falling factorials. If $0\le\ell<k$ deaths occur in the last row, then horizon expiry has final path probability $(k)_\ell(m-k)/(m)_{\ell+1}$ conditional on that prefix. All occupied slots attain their references. The missing extra slots multiply the atom by $\prod_{d=\ell+1}^{k-1}d(m-k)/[k(m-d)]$. For $m>k$ their combined contribution simplifies to
$$
  \frac{k!}{k^k}\binom{k}{\ell}(k/m)^\ell(1-k/m)^{k-\ell}.
$$
At $\ell=k$ the prefix times the conditional probability of all deaths is $k!/m^k$, and all slots attain their references. For $m=k$ only this last outcome has positive probability, and its weight is $k!/k^k$ directly. Summing in $\ell$ proves the exact atom. Under the normalized atomic coupling, final deaths have the binomial law with parameters $k,k/m$.

The tilted law at $3/4$ satisfies $\log(1/p_{\rm tilt})\le(2k-1)\log4+\log(k^k/k!)=O(k)$. A zero $u\ne1$ of the physical continuation with $|u|\le1$ yields a zero at $\xi=(1-u)^{-1}-1/4$ of the tilted Laplace transform, respecting multiplicities and $\Re\xi\ge1/4$. The [angular Dini criterion](ANGULAR_BLASCHKE_GAUGES.md) therefore gives $O(k)$ throughout the aspect-ratio range for each fixed Dini gauge or nontangential cone. The real-positive edge point $u=1$ is excluded separately.
