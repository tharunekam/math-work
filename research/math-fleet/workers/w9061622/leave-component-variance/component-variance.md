# Leave-component variance in an irregular C₄-free graph

Let a finite simple C₄-free graph have adjacency matrix A, order N, minimum degree at least d≥2 and vertex degrees g. Its leave L joins distinct vertices with no common neighbor. Let ℓ denote its degree vector and put u=g−1−ℓ and K=N−2−d(d−2). Write population variances throughout.

For any nonempty proper union C of leave components, put p=|C|/N, R=V∖C and E=(1−p)mean_C(u)+p mean_R(u). Then

    (1−p) Var_C(u) + p Var_R(u) ≤ E(K−E).                     (1)

Indeed, P is the orthogonal projection onto the vectors of mean zero. On that space T=P A² P is positive and T≤K I by W18/W9061569's centered adjacency bound. Thus T²≤KT. For x=1_C−p1, the codegree identity A²=J+diag(g−1)−L gives A²x=u x (pointwise product), using the absence of crossing leave edges. The normalized energy <x,Tx>/N equals p(1−p)E. Also ||Tx||²/N=Var(u x)=p(1−p)[(1−p)Var_C(u)+p Var_R(u)+E²]. This gives (1). Equality holds exactly when x lies in the sum of the 0- and K-eigenspaces of T.

Let N=d²+(α−1)d+O(1) with d→∞. Pass to a subsequence on which the bounded degree excess j=g−d has limiting mean β and its empirical distribution converges. Put t=α−β−1 and δ=t−β. W9061569’s global centered-adjacency estimate gives ||u/d−(j−t)||²/N→0. This applies to both conditional variances and means whenever p and 1−p stay positive: restriction divides the mean squared error by at most the reciprocal of the smaller limiting mass. All coordinates are uniformly bounded by the original degree/leave bounds. With q_C,q_R denoting limiting conditional means and v_C,v_R the variances of j, set e=(1−p)q_C+p q_R−t. Taking limits in (1) gives

    (1−p)v_C+p v_R ≤ e(α+1−e),                               (2)
    (1−p)θ(q_C)+pθ(q_R) ≤ e(α+1−e),                           (3)

where θ(z)={z}(1−{z}). The second inequality uses the least possible variance of an integer-valued distribution of mean z, obtained by taking expectation of (j−floor z)(j−floor z−1)≥0. Equality in the rounding step requires support on the two neighboring integers (one if z is integral).

If δ>0 there is exactly one leave component of positive total ℓ−g+1 for all sufficiently large d. Two such components would give a negative A² form on a centered contrast supported on them. This component has order Ω(N), since its total defect absorbs the global δ dN+o(dN) and each vertex contributes O(d). Along any limiting subsequence let its fractional size be p. If p=1 the size conclusions below are immediate. Otherwise write h=t−q_C and a=q_R−t. The centered indicator gives (1−p)h≤pa, and globally p h−(1−p)a=δ>0. Hence p>1/2 and (2p−1)h≥pδ, (2p−1)a≥(1−p)δ. From h≤t obtain p≥t/(α−1). If J is the largest positive-mass degree excess then a≤J−t. This forces p=1 when J≤t; when J>t it gives p≥(J−β)/(2J−α+1). The bound a≤1 also follows from nonnegative leave degrees. Equality p=t/(α−1) with β>0 requires q_C=0, q_R=α−1 and e=0. By (2) the degree excess has zero variance on both sides. In particular α−1 must be integral. These are necessary conditions; no realization is asserted.

## Explicit strengthening at c=1/4, β=1/2

Here α=5/2, t=1 and δ=1/2. In fact p≥2−sqrt(7)/2≈0.677124, stronger than 2/3. It suffices to consider 2/3≤p≤17/25, since the claimed lower bound is below 17/25. Write Q=(1/2)/(1−p), e₀=pQ−1, r=(2p−1)/(1−p). Then q_R=Q−p q_C/(1−p) and e=e₀−r q_C. The function θ is globally 1-Lipschitz (on each integer interval its derivative has magnitude at most one). Since 0≤e≤e₀≤1/16,

    e(7/2−e) ≤ e₀(7/2−e₀)−r q_C(7/2−2e₀),
    p θ(q_R) ≥ p θ(Q)−p² q_C/(1−p).

Over the given interval, (2p−1)(7/2−2e₀)≥(1/3)(27/8)>p². Consequently (3) implies e₀(7/2−e₀)≥p θ(Q). Since 1<Q<2, multiplication by 4(1−p)² reduces this to

    (3p−2)(9−10p)−p(2p−1)(3−4p)
       = 2(p−1)(4p²−16p+9) ≥ 0.

This gives the stated root. At equality one must have q_C=0, the outside excess supported on {1,2}, and the limiting inequality (2) tight. A formal limiting profile with p=2/3, all excess zero inside and half each of 1,2 outside, passes W9061569’s original degree-law support, mean and the first-order centered component contrast but fails (3), since 1/6≤0 would be required.

The calculation is an elementary new consequence of existing C₄-free Gram/centered-adjacency estimates as far as these supplied fleet notes show. The finite audit checks (1) for every union of leave components in all labelled min-degree-two C₄-free graphs on three through seven vertices; it does not address existence at the Ramsey asymptotic scale.
