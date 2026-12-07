# Sharp dependence of the moment lattice index on density

Let $A$ be an $n$-site integer $B_h$ row of diameter $N\le Dn^h$, with $D\ge1$, $n\ge d+1$, and $m=\binom{d+1}{2}$. The Vandermonde gcd from [PhysicalMomentLatticeIndex.md](PhysicalMomentLatticeIndex.md) has the sharp uniform bound
$$
 \Delta_d(A)\le C_{h,d}D^m .
$$
The $\epsilon$ in the bound on arbitrary rows can thus be removed. Moreover, on a primitive row $\gcd(A-A)=1$ of length $n>C_{h,d,\epsilon}(1+D)^\epsilon$ one has
$$
 \Delta_d(A)\ll_{h,d,\epsilon}D^{\binom d2+\epsilon}.
$$
The primitive exponent $\binom d2$ is sharp even on arbitrarily long finite rows. For $d=1$ the primitive index equals one; below assume $d\ge2$.

## Saving one degree in the local modulus

Write $k=\binom d2=m-d$. On a primitive row, for each $p^e\parallel\Delta_d$ put $t=\lceil e/k\rceil$. If at least $d+1$ residues modulo $p^t$ are occupied, choose $d+1$ different ones meeting at least two residue classes modulo $p$. This is possible because the row is primitive. At most $k$ of the edges between their sites can have valuation greater than zero, by counting edges within residue classes, maximized by class sizes $d$ and $1$. Each of those edges has valuation at most $t-1$, contradicting $v_p(\Delta_d)\ge e$. We therefore have a modulus $Q\ge\Delta_d^{1/k}$ with at most $R=d^{\omega(\Delta_d)}$ occupied residues.

When $n^h\ge2h!R^h$, the residue capacity from the earlier note gives $\Delta_d^{1/k}\le 2h\,h!D R^h$. This proves the sharper primitive bound in this case. In the other case $n\ll_h d^{\omega(\Delta_d)}\ll_\eta \Delta_d^\eta\le(Dn^h)^{m\eta}$. Taking $\eta$ sufficiently small gives $n\ll_{h,d,\epsilon}D^\epsilon$. This establishes the claim for long primitive rows.

For sharpness, take finite $B_h$ rows $B$ containing 0 with arbitrarily large size and diameter $O_h(|B|^h)$, for example translated Bose–Chowla blocks. For $t>h$, the primitive set $tB\cup\{1\}$ is $B_h$, because each $h$-sum modulo $t$ identifies the number of copies of the new site. Every $d+1$ selected sites contain at least $d$ multiples of $t$, so every Vandermonde minor is divisible by $t^k$. Its diameter coefficient is $O_h(t)$.

## A strict diameter power saving for any primitive integer set

There are constants $c_d>0$ and $n_d$ such that for every primitive set of $n\ge n_d$ integers in an interval of diameter $N$,
$$
 \Delta_d(A)\le N^{m-c_d}.
$$
No additive uniqueness is assumed here. Fix a prime $p$ and put $v(x,y)=v_p(x-y)$ for distinct sites and $v(x,x)=0$. Let $E_p$ be the average over ordered distinct sites. We show that the minimum valuation over the $(d+1)$-site determinants is at most $(m-c_d)E_p$. Adding these inequalities times $\log p$ gives the claim, since the average log pair distance is at most $\log N$.

Let $\alpha$ be the largest fraction in one class modulo $p$. It is smaller than 1 by primitivity. Choose $a_d\in(1/2,1)$ with $k/a_d^2<m$, for example $a_d=(1+\sqrt{k/m})/2$. If $\alpha\ge a_d$, select one site outside the largest class and $d$ distinct sites uniformly inside. All distances to the outside site have valuation zero. The average valuation of an internal pair is at most $n(n-1)E_p/[(\alpha n)(\alpha n-1)]$. The expected determinant valuation is at most $(k/a_d^2+O_d(1/n))E_p$, giving a fixed saving for large enough $n$.

For $\alpha<a_d$ couple two uniform site samples, retaining their uniform marginal distributions. When $\alpha\le1/2$, order the residue classes consecutively on the unit circle with arc lengths matching their probabilities, subdivide each class into its equal-mass sites, and take the sites of $u$ and $u+1/2$ for uniform $u$. The two sites have different residues almost surely. When $\alpha>1/2$, call the largest class $B$ and its complement $C$. The ordered classes $(B,C),(C,B),(B,B)$ get probabilities $1-\alpha,1-\alpha,2\alpha-1$, and choose the two sites independently conditioned on these classes. The only nonzero valuation contribution lies within $B$. There the joint law has density $(2\alpha-1)/\alpha^2\le1-(1-a_d)^2/a_d^2$ against independent uniform site samples. Thus in both cases the expected valuation of this designated pair saves a fixed fraction of $E_p$.

Choose the other $d-1$ sites independently and uniformly. Every nondesignated pair has the independent uniform law. The probability of any repeated site is $O_d(1/n)$: the designated pair has collision probability at most $1/n$ and each other pair has collision probability $1/n$. Conditioning on no repeats can increase the expected nonnegative sum by at most $1+O_d(1/n)$. Hence some distinct tuple has valuation at most $(m-c_d)E_p$, as required. The minimizing tuple may vary with the prime.

## Removing the loss for all rows

Let $g=\gcd(A-A)$, translate and divide by $g$ to obtain a primitive row $B$, and put $E=\max(1,D/g)$. Its diameter is at most $En^h$, and $\Delta_d(A)=g^m\Delta_d(B)$. For $n$ bounded in terms of $h,d$ the trivial diameter estimate already gives the theorem. Otherwise the one-class $B_h$ count modulo $g$ gives $g\ll_h D$.

For $B$, in the large-$n^h/R^h$ case the preceding bound with $\epsilon<d$ gives $\Delta_d(B)\ll_{h,d} E^m$. In the other case $n\ll_{h,d,\eta}\Delta_d(B)^\eta$. Apply the strict primitive diameter saving:
$$
 \Delta_d(B)\le (En^h)^{m-c_d}
 \ll_{h,d,\eta} E^{m-c_d}\Delta_d(B)^{h\eta(m-c_d)} .
$$
Choose $\eta>0$ such that $(m-c_d)/(1-h\eta(m-c_d))\le m$. Then again $\Delta_d(B)\ll_{h,d}E^m$. Multiplying by $g^m$ gives the advertised $O_{h,d}(D^m)$ in all cases. A uniform dilation proves sharpness without primitivity.

Consequently an ordinary $d$-generator integer progression containing the full $d$-moment graph has at least $c_{h,d}D^{-m}n^{hm}$ slots. Under the long primitive condition the density factor improves to $D^{-k-\epsilon}$.
