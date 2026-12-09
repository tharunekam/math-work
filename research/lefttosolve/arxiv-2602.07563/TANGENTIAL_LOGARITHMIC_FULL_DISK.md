# A uniform \(Ck\log(2k)\) dimension for the full physical matching disk

For an absolute constant \(C\), the literal matching transform on every integer rectangle \(m\ge n\ge k\ge2\) is nonzero throughout \(|u|<1\) if
\[
                              m\ge Ck\log(2k).
\]
The new local assertion needs only \(m\ge C_0k\). Write \(\delta=1-u,\ \beta=1-k/n\). For absolute \(a,\beta_*>0\), on all boards with \(0<\beta\le\beta_*\) it gives the whole physical cap
\[
               |\delta|\,[1+\log^+(|\delta|/\beta)]\le a .                 \tag{1}
\]
In particular this includes tangential approaches with \(|\delta|/\beta\to\infty\). A larger tangential cap on *all* such sequences at the linear threshold remains open.

## Exact common-cutoff gas with positive interactions

Use the [reverse-count identity](REVERSE_COUNT_PROCESS.md), together with the exchangeable density and common-cutoff substitution of [the closing-surplus saddle](CLOSING_SURPLUS_SADDLE.md). Write \(h=\delta-\beta,\ \tau=k/m,\ \sigma=\tau(1-\beta),\ z=k\beta/h,\ y=hT\), where \(T\) is the unscaled physical common cutoff after division of rates by \(n/k\). In the present proof \(|\delta|/\beta\) is large and \(h\ne0\). Up to nonzero factors the scalar is
\[
                    \int e^{-zy}G(y)\,dy .                                \tag{2}
\]
In \(G\), each U density is \(h e^{-hU}dU\) truncated at \(T\), each independent V density is \(u e^{-uV}dV\), and \(M_i=\min(U_i,V_i)\). The spin weight is
\[
 \exp\left\{\tau\beta\sum_i M_i+
          \frac{\sigma}{k}\sum_{i,j}\min(M_i,U_j)\right\}.                 \tag{3}
\]
Indeed the instantaneous reward is \(\tau(1-e/n)\) for each joint survivor when \(e\) U labels have expired. Writing \(1-e/n=\beta+(k-e)/n\) and integrating gives (3). The common-cutoff U normalizer factors \(\prod_{e<k}[k\delta+(\beta-\delta)e]\) have positive real parts factorwise in the physical disk. Initially take the physical \(T\)-axis; equality holds there by real-parameter derivation and absolutely convergent continuation near the cap. For fixed complex \(T\), ordered integrations of U and V clipped at \(T\), with the explicit V tail, are entire in \(T\). Thus finite integration paths can be deformed. Simultaneous order comparisons on a common path always use its increasing path parameter, and minima evaluate at the corresponding complex time. These prescriptions follow equivalently by partitioning into ordered simplices of the time variables.

The [previous closing-surplus result](CLOSING_SURPLUS_SADDLE.md) handles bounded \(|\delta|/\beta\) and any fixed closed nontangential cone. By conjugation it remains to take \(\arg\delta\in[\pi/2-1/40,\pi/2]\), \(L=\log(|h|/\beta)\) arbitrarily large, and \(|\delta|(1+L)\le a\) with \(a\) chosen small. Write \(b=|\delta|,\ \theta=\arg h\). Then \(|\theta-\pi/2|\le1/20,\ |h|\asymp b,\ \Im h\asymp b\), and \(\Re h\ge-\beta\).

## A contour for the two independent lifetimes

For \(y=Y+iI,\ T=y/h=P+iQ\), fix the ray of physical angle \(-\pi/6\). If \(Q\le-P/\sqrt3,\ P>0\), use the common path consisting of this ray up to \(T_0=P-iP/\sqrt3\), a vertical segment down to \(T\), and the same original direction continued from \(T\) to infinity. The endpoint cutoff is \(T\) on this path. Denote cumulative path length from zero by \(\ell\). Real time coordinates are nondecreasing in the sense that \(\Re t\) never decreases; also \(\Re(ht)\) increases with slope at least \(c b\) per unit length on every piece. The latter follows from the angular bounds on \(h\).

We use the broken path when
\[
 P\ge4Y+c_0/b,\qquad |T|\le C_0(P+b^{-2}),\qquad Y>0,                    \tag{4}
\]
for fixed absolute \(c_0,C_0\) specified by the contours below. For V on the first piece, \(\Re(uV)\ge c\ell(V)\). On the vertical piece its minimum occurs at \(T\), because \(\Im u<0\); there
\(\Re(uT)=(1-\beta)P-Y\ge 2P/3\). Subsequently it increases at rate \(\ge c\) per unit length. Consequently, for \(j=0,1\), fixed sufficiently small \(\tau\), and fixed \(s_0>0\) sufficiently small depending on \(c_0\),
\[
 \int_{\ell(V)\ge\ell(T_0)}(1+\ell(V))^j
     e^{2\tau\Re V+s_0/b}|u e^{-uV}dV|
 \le C_j(1+P+b^{-2})^{j+1}e^{-cP+s_0/b}\le C_j .                        \tag{5}
\]
These constants are independent of \(b\). In fact the bound still decays exponentially in \(P\). For a straight physical ray of angle \(-\pi/6\), (5) is unnecessary since the first-piece exponential bound holds everywhere.

Each ordinary U may be full or truncated at \(T\), normalized by its mass \(1\) or \(1-e^{-y}\). Its absolute mass is bounded and its first absolute length moment is \(O(1/b)\), both on the broken paths used below (\(Y\) bounded below by a positive constant) and on the initial straight ray (including \(y\to0\), by \(|1-e^{-y}|\asymp\min(1,|y|)\)). This follows by integrating \(b e^{-cb\ell}\), using the normalized bounded interval estimate at small \(y\). One distinguished U can instead be restricted to the tail after \(T\), normalized by \(e^{-y}\); its absolute mass is bounded uniformly by integration along the final ray. No length moment of that tail U will be needed.

## Uniform complex insertion, including one tail root

Absorb the single-site coefficient \(p=\tau\beta+\sigma/k\) of \(M_i\) from (3) into each site. Its mass, *relative to the bare normalized site law*, equals \(1+O(\tau)\), including for the distinguished U tail: \(|M_i|\le\ell(V_i)\), and \(|e^{pM_i}-1|\le p\ell(V_i)e^{p\Re V_i}\). The independent V integral is bounded using (5) and first-piece exponential decay. Hence the marked site laws can be normalized. For pair edges write
\[
 B_{ij}=\sigma[\min(M_i,U_j)+\min(M_j,U_i)]/k .
\]
In the Kruskal partition into tree intervals, estimate the tree edges by \(|e^{B_{ij}}-1|\le |B_{ij}|e^{\Re B_{ij}}\) and the permitted extra factors by \(e^{\Re B_{ij}}\). Since \(\Re t\) is nonnegative and nondecreasing on the common path, the product of all these exponential bounds on any connected subset is at most \(\prod_i e^{\sigma\Re V_i}\). Together with the singleton weights, the dominating site measures are bounded by fixed constants times the product of the normalized absolute U law and \(e^{2\tau\Re V}|u e^{-uV}dV|\). The remaining edge kernel is bounded by
\[
 \frac{C\tau}{k}\{\min(\ell(V_i),\ell(U_j))+
                         \min(\ell(V_j),\ell(U_i))\}.                        \tag{6}
\]

Here is a rooted tree bound which allows the long vertical segment. Set
\(A(V)=C_1\tau[1+\min(\ell(V),1/b)]\). For sufficiently large absolute \(C_1\), followed by sufficiently small \(\tau\), integration of \(2^l\)-size-weighted tree attachments at any prescribed spin \(x\) gives a sum of nonempty forests at that spin at most \(e^{A(V_x)}-1\). Indeed for an ordinary neighboring site the absolute measure with the additional factor \(e^{A(V)}\) has bounded mass, bounded V length mean, and U length mean at most \(C/b\). For the first piece these estimates follow by ordinary exponential decay, choosing \(C_1\tau\) small. For later pieces use (5) with \(C_1\tau\le s_0\). All constants in the three moments can thus be bounded absolutely before selecting \(C_1\). Consequently \(k\) times the integral of (6) against this neighbor measure is at most \(C\tau[1+\min(\ell(V_x),1/b)]\), regardless of \(\ell(U_x)\). The exponential formula for unordered child attachments with distinct labels relaxed, or induction on tree height, proves the asserted forest bound: the sum over the at most \(k\) choices for the next label cancels \(1/k\), and each unordered child set has its factorial denominator. A fixed extra size factor per vertex is absorbed in the choice of \(C_1\).

The integral of \(e^{A(V)}-1\) against any root dominating measure is \(O(\tau)\) by the same V first moment with \(e^{A(V)}\); the root U requires only bounded mass. Thus the total exponentially weighted connected activities through an ordinary site are \(O(\tau)\) in every all-ordinary mixed full/truncated system. Finite site deletion by induction gives all normalized partition insertion ratios \(1+O(\tau)\). One can also insert a *single* distinguished tail site into such a system with the same estimate: root its components at that label and use the already proved ordinary deletion ratios for their complements. There is no need to insert another label in the presence of an existing tail.

The infinite-cutoff partition \(G_\infty\) is nonzero. Its value on the common path is independent of the two corners and equals its value on the straight good ray: ordered simplex integrals of the full U and V variables have exponentially convergent final rays, which can be translated back by finite contour deformation. Equivalently truncate all variables at a common endpoint on the asymptotic ray, deform the path to that endpoint, and then take the limit; the final parallel rays can be connected at negligible exponentially decaying tail cost for each fixed parameter and rank.

Replace consecutive full U sites by truncated ones. The ratio of the single-tail partition to the corresponding full partition is \(e^{-y}(1+O(\tau))\): the bare masses supply exactly \(e^{-y}\), the marked singleton ratio and the two normalized insertion ratios are \(1+O(\tau)\), and their common deleted partition cancels. Hence
\[
 \frac{G(y)}{G_\infty}=\prod_{i=1}^k [1-e^{-y}(1+O(\tau))],\qquad
 \frac{G(y)}{G_\infty}=\exp[-k e^{-y}D(y)],\quad
              D(y)=1+O(\tau+e^{-Y})\quad(Y\text{ large}).                   \tag{7}
\]
The logarithm in the second formula is the sum of the principal logs of the individual factors. It is holomorphic throughout any open region of the indicated paths with \(Y\) large: each insertion is a quotient of locally holomorphic ordered integrals, and the uniform deletion bounds prevent poles. The resulting branch is consistent along the saddle contour. Fixed-radius Cauchy disks in that region bound the first three derivatives of \(D-1\) by \(O(\tau+e^{-Y})\).

## Scalar path through the tangential saddle

Fix \(p_0=1/5\). Start in \(y\) along the ray of angle \(\theta-\pi/6\) until \(\Im y=p_0\) (its physical ray is precisely the straight good one), then continue horizontally at height \(p_0\). On the initial segment \(|1-e^{-y}|\le |y|<1/2\) and the first formula in (7) gives exponential suppression. On the horizontal line \(Y\) is bounded below by a positive absolute constant. Until \(Y=L+O(1)\), condition (4) holds: explicitly
\[
 P=\frac{\Re h\,Y+\Im h\,I}{|h|^2}
       \ge c I/b-C Y/(b e^L).
\]
For \(p_0/2\le I\le3\), \(Y\le L+O(1)\), the error is negligible for large \(L\); \(b(1+L)\le a\) then gives \(P\ge4Y+c_0/b\) for small fixed \(a\). Also \(|T|\le Cb^{-2}\). The condition \(Q\le-P/\sqrt3\) follows by the chosen initial ray and decreasing \(\arg y\) on its subsequent horizontal segment; it holds with strict slack at large \(Y\). On the horizontal line \(|1-e^{-Y-ip_0}|\le1-c e^{-Y}\), as follows by squaring and \(2\cos p_0>1\). Thus (7) bounds the integrand there by \(\exp(-c k e^{-Y})\) apart from \(G_\infty e^{-zy}\).

For \(Y\) near \(L\), solve
\[
   y_*=L+i\theta+\log[D(y_*)-D'(y_*)],\qquad \Phi(y)=zy+k e^{-y}D(y).
\]
Fixed-radius disks about \(L+i\theta\) with \(I>p_0/2\) satisfy (4) with slack. Thus (7) and Cauchy make this a contraction on a small disk, for small \(\tau\) and large \(L\). In particular \(\Phi'(y_*)=0,\ \Im y_*=\theta+\psi,\ |\psi|=O(\tau+e^{-L})\). Put \(c_\theta=\tan(\theta/2)\). The outgoing ray is \(y=y_*+(1+i c_\theta)x,\ x\ge0\). Its \(I\) grows at least \(c(1+x)\) while \(Y=L+O(1)+x\), so the same lower bound for \(P\) gives \(P\ge c(1+x)/b\ge4Y+c_0/b\); also \(|T|\le C(P+b^{-2})\). Its asymptotic physical angle is \(-\theta/2<-\pi/6\). All required fixed-radius local disks and all points on the outgoing ray satisfy (4).

On the incoming side take \(y=y_*-x-i\min(c_\theta x,\theta+\psi-p_0)\) until \(\Re y=(\Re y_*)/2\). It joins exactly to the earlier horizontal line. Its contours near the saddle and for bounded \(x\) are the complex conjugates of the inclined paths of [the two-ray estimate](BALANCED_LINEAR_FULL_DISK.md) with earlier truncation to fixed positive height \(p_0\). To spell out the reference bounds, divide the real increment of \(z(w+e^{-w}-1)\), \(w=y-y_*\), by \(|z|\). On the outgoing ray it equals \(x+e^{-x}\cos(\theta+c_\theta x)-\cos\theta\), with a positive quadratic bound near zero and a positive linear bound at infinity as in that estimate. On the inclined incoming segment it is \(-x+e^x\cos(\theta-c_\theta x)-\cos\theta\); its derivative is at least \(e^x-1\) while \(c_\theta x\le\theta+\psi-p_0<\theta\). On the horizontal remainder its derivative is \(e^x\cos(p_0-\psi)-\cos\theta>c\) there and grows exponentially. The true increment is
\[
 z\left[w+\frac{e^{-w}D(y_*+w)-D(y_*)}{D(y_*)-D'(y_*)}\right].
\]
Its difference from the reference vanishes to second order at zero in the sense that its value and first derivative vanish there, and its second derivative is \(O(\tau+e^{-Y})|z|\) on fixed local disks. On the remaining segments the absolute error is \(O(\tau+e^{-(\Re y_*)/2})|z|(1+e^{-\Re w})\). These bounds preserve the stated strict real decay for sufficiently small \(\tau\) and large \(L\). The earlier horizontal part up to \((\Re y_*)/2\) and the short initial segment cost \(\exp[-c k e^{-L/2}+O(|z|L)]\) relative to saddle normalization, which tends exponentially to zero since \(k e^{-L/2}=|z|e^{L/2}\).

The contour computes (2). For the infinite-ray deformation take physical angles between zero and the outgoing angle \(-\theta/2\). On each, both \(\Re(\delta e^{i\varphi})\) and \(\beta\cos\varphi\) are strictly positive for a fixed physical \(\delta\). Bound (3) in absolute value by \(e^{2\tau\sum\Re V_i}\) on the ray. The total V mass is then uniformly bounded there. Combining the U integrals with \(e^{-k\beta T}\) gives exponential decay, up to polynomial factors, at rate \(k\min(\Re(\delta e^{i\varphi}),\beta\cos\varphi)>0\). This proves that connecting arcs vanish, including nearby parallel translations. The finite deformations use entire compact-cutoff \(G\).

The local inclined Gaussian has quadratic coefficient of positive real part comparable to \(|z|\), since \((1+i c_\theta)^2 z\) is positive real and \(\Phi''(y_*)=z[1+O(\tau+e^{-L})]\). The third derivative is \(O(|z|)\); scaling gives the nonzero Gaussian main term with relative error \(O(|z|^{-1/2})\). Here \(|z|=k\beta/|h|\ge(1-\beta)/(2b)\), since \(n-k\ge1\). Choose the fixed cap small enough that this dominates its errors. This proves (1).

## Full disk

For \(\beta\le\beta_*\), (1) contains the physical region \(|\delta|\le c/\log(2k)\): when \(n>k\), \(\beta\ge 1/(k+1)\), and \(|\delta|\le2\). In the complementary region the [absolute finite-row bound](UNIFORM_NEAR_LINEAR_FULL_DISK.md) requires only \(m\ge Ck/|\delta|\) for these shorter-side ratios: \(dS_{j,d}/j\le9,\ |1-a_j u|\ge|\delta|/4\), and the degree-one response is absolute for \(n/k\le2\). Thus \(Ck\log(2k)\) suffices. Exact saturation \(n=k\) is covered by its established linear theorem. For \(\beta\ge\beta_*\) the [uniform nonsaturated linear theorem](UNIFORM_NONSATURATED_LINEAR_DISK.md) already gives \(Ck\) at this fixed lower surplus. Finitely many bounded ranks can be included by increasing \(C\) using the quadratic estimate.
