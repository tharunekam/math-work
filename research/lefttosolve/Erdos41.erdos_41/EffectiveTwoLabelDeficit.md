# An explicit deficit for two moving labels at integral dilation

Fix h≥2, d≥3, D>0. Put
```
c=1/(2^h h! h),     J=max(1,ceil(log_d(96π(D+1)/c))),
B=h!(h+d+1)D,        T=1+ceil(10^(2h) B).
```
Let a finite integer B_h row have N sites, diameter V≤D N^h, and let a partial bijection match a fraction 1−δ of its sites by d x−y∈{n_0,n_1}. If N^h≥4/(hc) and c N^h>2d^T, then
```
δ > min( 1/(32J), 1/(20T) ).
```
In particular the asymptotic deficit in [HaarMovingDilateRigidity.md](HaarMovingDilateRigidity.md) is at least C_(h,d)/(1+D), uniformly over all moving pairs of labels. For the total number of ordered records per N instead of a partial bijection, the bound loses at most 2/N by the two-label incidence argument. The result uses an explicit finite Fourier sum.

## Width reduction

Translate the source row into [0,V], adjusting both labels by the same (d−1) multiple of the shift. Each used label is then in [−V,dV]. If just one label is used, take the repeated pair n_0=n_1. Suppose for contradiction δ≤min(1/(32J),1/(20T)). At least (1−Jδ)N≥N/2 sites start J successive genuine edges. By [DilateMatchingPrice.md](DilateMatchingPrice.md) they all lie in an interval of length at most d^(−J)V+Δ/(d−1), where Δ=n_1−n_0≥0 after reordering. Their distinct h-fold sums force that length to be at least cN^h−1/h≥3cN^h/4. As d^(−J)V≤cN^h/4, this implies Δ≥(d−1)cN^h/2≥cN^h. In particular two distinct used labels are necessary and Δ≤(d+1)V.

For a uniform original site change coordinates to U=(x−n_0/(d−1))/Δ. On good edges dU−U' is exactly 0 or 1. Since the used labels and all sites lie in the preceding bounds, |U|≤(5/2)V/Δ≤(5/2)D/c. Each J-step surviving source can thus be written as J base-d binary digits followed by a residual d^(−J)U' of absolute value below 1/(32π). Those sources make up at least 31/32 of the original row. On them, U lies within 1/(32π) of [0,1/(d−1)]⊆[0,1/2].

## A low Fourier mode and its many translates

Write φ(k)=E exp(2πi k U) for the empirical finite average. With s=sin(2πU) the trigonometric polynomial g(U)=2sin(2πU)+cos(4πU)=1+2s(1−s) has value at least 111/128 on those surviving sources: there s≥−1/16 and s≤1. Everywhere g≥−3. Thus E g>3/5, so |φ(k)|≥1/5 for at least one k∈{1,2}. Complete the partial bijection to a permutation arbitrarily. Comparing uniform averages along this permutation gives |φ(dk)−φ(k)|≤2δ for every integer k. Telescoping consequently gives |φ(d^j k)|≥1/10 for 0≤j≤T.

The absolute values of φ are periodic with the integer modulus Δ. By orthogonality,
```
Σ_(k mod Δ) |φ(k)|^(2h) = Δ Σ_(s mod Δ) P(X_1+…+X_h≡s)^2
                         ≤ h!(hV+Δ)/N^h ≤ B ,
```
where X_i are independent uniform original integer sites (after the initial translation). Each residue class of a true h-sum in an interval of length hV has at most hV/Δ+1 possible integer lifts and each lift has at most h! ordered representations. The uniform coordinate shift from X/Δ to U changes only phases. However the T+1 distinct integers k,d k,…,d^T k all lie below Δ and contribute at least (T+1)10^(−2h)>B. This contradiction proves the finite deficit, without any assumed convergence rate of tangent measures.
