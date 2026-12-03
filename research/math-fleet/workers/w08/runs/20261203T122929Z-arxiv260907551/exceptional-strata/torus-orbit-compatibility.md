# Nonlinear compatibility for orthogonal torus orbits

Consider the proposed counterexample family $K(x)=\exp(A_x)\cdot C$, with $A:V\to\mathfrak{so}(V)$ real linear and all $A_x$ commuting. The dot denotes the ordinary orthogonal action on symmetric cubics. The field extends to all of $V$ as a finite sum of exponentials. A quartic identity on a nonempty open set therefore holds everywhere. The following results exclude families of such fields using the quartic equation alone.

## Reduction of the rotating base directions

With $B_v=A_v\cdot C$, transporting the quartic at $x$ back by $R=\exp(A_x)$ shows that $v\mapsto B_{Rv}$ belongs to $\ker E_C$ for all $R$ in the closure torus. Fourier projection in $R$ shows that $B$ restricted to any single complex standard weight space in its base slot is still in this kernel. If this weight space has dimension one, the restriction is a decomposable symbol. Its amplitudes are tangent to the support-rank stratum of $C$ by construction. The complex-characteristic theorem forces the restriction to vanish. In particular, when the nontrivial standard weight spaces are all simple, the field is independent of the rotating base subspace. We may replace $A_v$ by $A_{P_F v}$ for $F$ the common fixed subspace: the discarded generators annihilate $C$ and commute with the remaining ones.

## Fixed parameter axes

Suppose henceforth $V=F\oplus Z$, the operators $A_v$ annihilate $F$, and $A_v=A_{P_Fv}$. The space $Z$ may have additional fixed vectors. We identify active frequency covectors with real vectors in $F$ and write

    K(x)=sum_λ exp(iλ·x) Cλ,      C_{−λ}=conjugate(Cλ).

Each $C_\lambda$ is a torus eigenvector, so $A_v\cdot C_\lambda=i\lambda(v)C_\lambda$. In coefficient sums choose one representative of each nonzero opposite pair. The zero frequency gives no derivative. All tensor norms below are the Hermitian Euclidean norms of coefficient arrays with ordered slots.

**Theorem.** Every fixed-parameter-axis orbit in the displayed family satisfying the quartic is constant. The proof with arbitrary auxiliary skew block rates below works in every dimension, with any frequency relations and any trace. The following cases also have shorter proofs:

* $\dim F\le3$, with arbitrary rotation frequencies and cubic coefficients. One may take $F$ to be the span of the active frequency covectors if they all lie in fixed directions, by discarding generators stabilizing $C$.
* The distinct nonzero standard rotation weights on $Z$ (one sign from each opposite pair) are linearly independent as functionals on $F$. Their number is unrestricted, and the cubic Fourier frequencies may be resonant.
* The cubic field has constant trace, or $C_\lambda(\lambda,\cdot,\cdot)=0$ for every nonzero $\lambda$.
* For each nonzero mode $\lambda$, the only pair of occurring frequencies summing to $2\lambda$ is $(\lambda,\lambda)$.

### The zero Fourier identity

For a mode write $k=C_\lambda(h,h)$, $f=h\cdot k$, $s=\lambda(h)$. The zero Fourier component of the vector equation, up to a common nonzero factor, is the sum of

    6s[conjugate(Cλ)(h,k) − Cλ(h,conjugate(k))]
      + 5[(λ·conjugate(k))k − (λ·k)conjugate(k)].

Pair with $A_vh$ and divide by $i$. The eigenvector identities
$2C_\lambda(h,A_vh)=A_vk-i\lambda(v)k$ and $3k\cdot A_vh=-i\lambda(v)f$ yield

    sum_λ { 6s [λ(v)|k|² + (k·A_v conjugate(k))/i]
               − (10/3) λ(v) Re[(λ·conjugate(k))f] } = 0.   (1)

This holds for arbitrary real $h$ and $v\in F$.

Fix $u\in F$, let $h=u+\epsilon z$, and integrate the coefficient of $\epsilon^2$ against standard Gaussian $z\in Z$. Write

    pλ=Cλ(u,u),      Q_{u,λ}w=Cλ(u,w) for w in F,
    S_{u,λ}=P_Z Cλ(u,·)|_Z.

The vector $p_\lambda$ and the image of $Q_{u,\lambda}$ belong to the output weight $\lambda$, hence lie in $Z_\mathbb C$. In the square bracket of (1), the contribution of the whole output weight $\lambda$ is zero. Thus the cross terms of $p_\lambda$ with $C_\lambda(z,z)$ drop out. For the remaining term $2C_\lambda(u,z)$, the output in $F$ has Hilbert–Schmidt squared norm $\|Q_{u,\lambda}\|^2$, and the output in $Z$ has squared norm $\|S_{u,\lambda}\|^2$. Symmetry in the two $Z$ slots and the weight equation give

    E_z[(S z)·A_v conjugate(S z)]/i = −λ(v)‖S‖²/2.

For example, the two slot contributions to $A_v\cdot S$ are equal after Hermitian pairing with $S$. The second term of (1) contributes only the product of the terms linear in $z$: these are $2C_\lambda(u,\lambda)\cdot z$ in $\lambda\cdot k$, and $3p_\lambda\cdot z$ in $f$. Therefore

    sum_λ λ(v)[24λ(u)‖Q_{u,λ}‖² + 12λ(u)‖S_{u,λ}‖²
                   − 20 Re⟨pλ,Q_{u,λ}λ⟩] = 0.               (2)

### Up to three parameter directions

In (2) take $v=u$ and average in standard Gaussian $u\in F$. For each mode, use a unit vector $e$ along $\lambda$, decompose $u=r e+y$, and write

    pλ(u)=a r²+2r b(y)+c(y,y).

Here $a,b,c$ take values in the same complex output space, and $c$ is symmetric bilinear. The contribution of $Q$ and the last term of (2), divided by $|\lambda|^2$, is

    12|a|² + 56‖b‖² + 24‖c‖² − 20 Re⟨a, tr c⟩.              (3)

Indeed the two expectations with their numerical prefactors removed are $3|a|^2+4\|b\|^2+\|c\|^2$ and $3|a|^2+2\|b\|^2+\mathrm{Re}\langle a,\mathrm{tr}(c)\rangle$. Since $|\mathrm{tr}(c)|\le\sqrt{\dim F-1}\,\|c\|$, (3) is positive definite if $\dim F-1<72/25$. The $S$ term of (2) is nonnegative. For $\dim F\le3$ it follows that all nonzero modes have $Q_{u,\lambda}=S_{u,\lambda}=0$ for every $u$. They are supported in $Z^3$. The final Gaussian identity below then kills those modes also.

### Arbitrarily many independent standard rotation weights

Let $\omega_j$ be the distinct nonzero standard weights modulo sign, in decreasing order of Euclidean length, and suppose they are linearly independent on $F$. A nonzero $Q_{u,\lambda}$ requires $\lambda=\pm\omega_j$ because the two input directions are fixed. A nonzero $S_{u,\lambda}$ requires $\lambda$ to be a sum of two (signed or zero) standard weights.

At stage $j$ take $u=\omega_j$ and choose $v\in F$ by setting

    ω_i(v)=ω_i(u) if |ω_i(u)|≥|ω_j|²,       ω_i(v)=0 otherwise.

Independence ensures that this choice exists. For any sum $\lambda$ of at most two signed weights, $\lambda(v)\lambda(u)\ge0$: if exactly one summand is retained its absolute value is greater than that of the omitted summand. Two retained summands give a square. Of the retained individual weights, all except $\omega_j$ have strictly greater length by Cauchy–Schwarz and independence. By induction assume that all those earlier weights satisfy $Q_{w,\omega_i}\omega_i=0$ for every $w$. Their last terms in (2) vanish. An omitted individual weight has $\lambda(v)=0$, so the only remaining possibly negative contribution in (2) comes from $\lambda=\omega_j$. For it $p_\lambda=Q_{u,\lambda}\lambda$, and $|p_\lambda|^2\le|\lambda|^2\|Q_{u,\lambda}\|^2$. Its combined contribution is at least $4|\lambda|^4\|Q_{u,\lambda}\|^2$. This forces $Q_{\omega_j,\omega_j}=0$. By symmetry in the fixed inputs it follows that $Q_{w,\omega_j}\omega_j=0$ for all $w$, completing the induction. After all stages, take $v=u$ in (2). Every term is nonnegative, giving $Q_{u,\lambda}=S_{u,\lambda}=0$ first for $\lambda(u)\ne0$ and then for every $u$. Use the next identity to finish.

### Arbitrary fixed-axis torus actions, including dependent standard weights

The threshold proof extends to dependent weights by testing the original zero Fourier vector with an auxiliary skew operator $J$ chosen separately on each standard weight space. This operator is real skew, zero on the standard fixed space, and scalar $i b_\mu$ on the complex standard space of signed weight $\mu$, where $b_{-\mu}=-b_\mu$ and $b_0=0$. The numbers $b_\mu$ are arbitrary; they need not come from any of the $A_v$.

Pair the coefficient of $\epsilon$ in the zero Fourier vector at $h=u+\epsilon z$ with $Jz$ and average in $z\in Z$. For a mode $\lambda$, denote $C_\lambda|_{Z^3}$ by $T$, and abbreviate its $p,Q,S$ terms as above. With values in $Z$ the linear coefficient of the first bracket of the zero Fourier vector is

    [conjugate(T)_p − T_conjugate(p)] z
      + 2[conjugate(Q)Qᵀ − Q conjugate(Q)ᵀ] z
      + 2[conjugate(S)S − S conjugate(S)] z.

The two contracted $T$ matrices are symmetric and hence have zero trace pairing against $J$. The $Q$ term is supported on standard weight $\lambda$ and gives $24\lambda(u)b_\lambda\|Q\|^2$ after multiplication by its $6\lambda(u)$ prefactor and division by $i$. The second bracket of the original vector gives $-20b_\lambda\mathrm{Re}\langle p,Q\lambda\rangle$ by the same rank-one contraction. Set $b_\lambda=0$ if $\lambda$ is not a standard weight, in which case $Q=p=0$.

For $S$, decompose its symmetric contravariant tensor into the orthogonal projections $S_{\mu\nu}$ of its two ordered slots into standard weights $\mu,\nu$. A nonzero projection requires $\mu+\nu=\lambda$. On this projection the infinitesimal action of $J$ on both slots has eigenvalue $i(b_\mu+b_\nu)$. Both slots make equal contributions after summing the ordered pairs by symmetry. Equivalently, pairing $\bar S S-S\bar S$ with $J$ is the sum over the two slot actions. With the same normalization as (2), the complete consequence is

    sum_λ [24 λ(u)b_λ ‖Q_{u,λ}‖² − 20b_λ Re⟨pλ,Q_{u,λ}λ⟩
       + 12 λ(u) sum_{μ+ν=λ} (b_μ+b_ν) ‖S_{u,λ;μν}‖²] = 0.  (5)

For a genuine $J=A_v$ this recovers (2). For the general case, order the distinct nonzero standard weights modulo sign by decreasing norm. At step $j$ put $u=\omega_j$ and set $b_\mu=\mu(u)$ if $|\mu(u)|\ge|\omega_j|^2$, zero otherwise. For every possible pair $\mu,\nu$, $(\mu+\nu)(u)(b_\mu+b_\nu)\ge0$, since a single retained summand dominates an omitted one. Each retained standard weight distinct modulo sign from $\omega_j$ has strictly larger norm, even with weight relations: equality in Cauchy–Schwarz at this threshold and equal norm would make it $\pm\omega_j$. The induction from the preceding section now applies to (5) without any independence assumption. It gives $Q_{w,\lambda}\lambda=0$ for every mode and every $w\in F$; a missing frequency has $Q=0$ from the start. Finally take $b_\mu=\mu(u)$ for all $\mu$ and vary $u$ to get $Q=S=0$ on every nonzero mode. The remaining $Z^3$ modes vanish by (4). This proves the announced unrestricted fixed-axis theorem.

### Full Gaussian contraction and the trace contribution

Take $v=P_Fh$ in (1) and integrate in standard Gaussian $h\in V$. Set $U=C_\lambda(\lambda,\cdot,\cdot)$, $q=C_\lambda(\lambda,\lambda)$, and $t=\mathrm{tr}(C_\lambda)$. Then

    sum_λ [8|λ|²‖Cλ‖² + 4‖U‖² − 20 Re⟨q,t⟩] = 0.             (4)

Here is an explicit computation. One has $\lambda(v)=s$, $\lambda\cdot t=0$, and both $q,t$ lie in output weight $\lambda$. The Gaussian integration-by-parts formula gives

    E[s²|k|²] = |λ|² (2‖Cλ‖²+|t|²)+8‖U‖²+4 Re⟨q,t⟩,
    E[s Re((λ·conjugate(k))f)] = 6 Re⟨q,t⟩+6‖U‖².

For the middle term of (1), differentiating once along $\lambda$ produces $E[k\cdot A_\lambda\bar k]/i=-|\lambda|^2(2\|C_\lambda\|^2/3+|t|^2)$ plus $4\,\mathrm{Im}\,E[(Uh)\cdot A_h\bar k]$. Expanding $A_h$ in an orthonormal basis $a$ of $F$ and applying integration by parts along each $a$, this last contribution is $-4\mathrm{Re}\langle q,t\rangle-4\|U\|^2$. Indeed $A_at=i\lambda(a)t$ and, for the symmetric matrix tensors $U_a=C_\lambda(a,\cdot,\cdot)$ of weight $\lambda$, each of the two output/input slots contributes half the rotation weight in the contraction against $U$. Likewise the three equal slots of $C_\lambda$ each contribute one third in the preceding $C_\lambda$ norm term. Substitution gives (4).

Constant trace makes $t=0$ for every nonzero frequency. Modewise vanishing of $C_\lambda(\lambda,\cdot,\cdot)$ makes both $U$ and $q$ zero. In both situations (4) forces all the nonzero modes to vanish. This completes also the two proofs above where all remaining modes are supported in $Z^3$.

### Exposed and nonresonant Fourier frequencies

If no other pair of occurring frequencies sums to $2\lambda$, the corresponding Fourier coefficient is $E_{C_\lambda}(\lambda^\flat\otimes C_\lambda)=0$. Write $s=\lambda\cdot h$, $k=C_\lambda(h,h)$, $f=h\cdot k$. As in the complex-characteristic proof, $s$ divides $\lambda\cdot k$, so let $\lambda\cdot k=s l$ and $l=m\cdot h$. The self equation is $2C_\lambda(h,k)=5l k$, while the differentiated scalar identity is $6C_\lambda(h,k)=5m f+10l k$. Together these give $lk=mf$. If $l\ne0$, $k=\nabla f/3$ implies $f=c l^3$ with $c\ne0$ (differentiate $f/l^3$). Then $\lambda=c(\lambda\cdot m)m$ and $c(m\cdot m)=1$ by the divisibility equation, whereas the self equation requires $2c(m\cdot m)=5$. Thus $l=0$ and $\lambda\cdot k=0$, equivalently $C_\lambda(\lambda,\cdot,\cdot)=0$. This always applies to exposed frequency vertices. If it applies to every nonzero frequency, (4) gives rigidity.

The nonresonant-spectrum conclusion also holds with rotating base directions. In the self-frequency proof no fixed-space assumption was used. Once $C_\lambda(\lambda,\cdot,\cdot)=0$, the quadratic output $k(h)$ and its conjugate are independent of the real scalar coordinate along $\lambda$. In (1) use $v=h$ without projecting: both eigenvector identities used to derive (1) still hold for instantaneous $A_h$, and $\lambda(v)=\lambda(h)$. Gaussian integration by parts in that coordinate gives $E[s^2|k|^2]=|\lambda|^2E|k|^2$ and $E[s k\cdot A_h\bar k]=E[k\cdot A_\lambda\bar k]$. The three equal tensor slots again give the factor $1/3$, and the trace is an output eigenvector of the same frequency. This yields the strictly positive sum $8\sum_\lambda|\lambda|^2\|C_\lambda\|^2=0$. The finite Fourier argument leaves general non-orbit fields and resonant orbit fields with variation in repeated nontrivial standard weight spaces of the base unresolved.
