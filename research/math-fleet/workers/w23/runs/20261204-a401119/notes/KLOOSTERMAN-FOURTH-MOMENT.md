# Elementary fourth moment and the binary conic sieve
2026-12-04, w23, OEIS A401119. This is an ordinary mathematical proof and an index to finite helper-source candidates. It is not the A401119 root theorem or an official upstream checker receipt.

Let K=GF(q), q=2^m, m positive. Put χ(x)=(-1)^Tr(x), s=χ(1), and
K(a)=Σ_{x≠0}χ(ax+1/x). Write f(0)=0 and f(x)=χ(1/x) otherwise. The one-dimensional additive Fourier transform is Ff(a)=Σ_x f(x)χ(ax), with no normalization.

Orthogonality is elementary. For t≠0 choose u with χ(u)=-1 and translate the sum of χ(at) over a by u/t, changing its sign and therefore forcing its integer value to vanish. At t=0 the value is q. Expanding a square and summing over a gives
Σ_a (Σ_i w_i χ(a g_i))² = q Σ_{i,j:g_i=g_j} w_i w_j.
This identity permits repeated frequencies g_i. For g_i=i it is Parseval. In characteristic two, expanding Ff(a)² and replacing y by t+x also gives Ff(a)²=FH(a) with H(t)=Σ_x f(x)f(t+x). Since f(x)²=1 off zero, H(0)=q-1.

For t≠0 use x=tr. The terms r=0,1 contribute zero; elsewhere the identity
1/r+1/(r+1)=1/[r(r+1)]
yields H(t)=S(1/t), where S(b)=Σ_{r≠0,1}χ(b/[r(r+1)]). Inversion is a permutation. The equation r(r+1)=z(z+1) factors as (z-r)(z+r+1)=0, so each allowed r has exactly two allowed equal-frequency partners, r and r+1. Consequently Σ_b S(b)²=2q(q-2), while S(0)=q-2. Substitution gives the exact (zero-frequency-inclusive) fourth moment
Σ_a K(a)^4 = q[(q-1)²+2q(q-2)-(q-2)²] = q(2q²-2q-3).
For comparison with the published nonzero-frequency convention, Proposition 5 of the paper at https://lipas.uwasa.fi/~mamo/cyc12Klo.pdf gives the fourth moment 2q³−2q²−3q−1. Our sum includes K(0)^4=1, so the expressions agree. The fourth moment itself is established mathematics; the source here proves it directly rather than assuming a published analytic estimate.

When q≥512, K(1)^4≤2q³, hence (4K(1))⁴≤512q³≤q⁴. Thus -q≤4K(1)≤q. This deliberately weaker-than-Hasse bound is sufficient here.

For C: u²+uv+v²=1, the fiber above u=0 contains exactly v=1. If u≠0, put t=v/u. The conic condition becomes t²+t=1+u⁻². An equation T²+T=b has zero or two roots according as the absolute trace is one or zero; in integer form its root count is 1+χ(b). Further χ(w²)=χ(w), since χ(w²+w)=1. The fiber size is thus 1+sχ(u⁻¹) when u≠0. Summing gives |C(K)|=q-s. The weighted sum Σ_C χ(u) is sK(1). Symmetry u↔v and the shear (u,v)↦(u,v+u) preserving C give the same result for Σ_Cχ(v) and Σ_Cχ(u+v). Expanding the product (1+χ(u))(1+χ(v)) therefore yields, for N=# {(u,v)∈C(K):Tr(u)=Tr(v)=0},
4N=q-s+3sK(1).
For q≥512, 4N≥q-1-3q/4=q/4-1≥127, so in particular N≥10. This leaves at least one good pair after deleting at most nine exceptional ordered pairs. The separate norm-slice argument uses that pair to produce eight inputs with equal normalized derivative for the exponent 2^m+9 in GF(2^(2m)). Degrees m=7 and m=8 are handled by separate archived explicit kernels; no estimate for q<512 is asserted here.

Source matrix for the abstract finite sum and trace endpoint: b5ebf9ae5cc7f95343fcfc2871fd1af9b6877fac (33 guards, packet 86). Complete actual conic specialization: c51b882ec683086af3a7e52fd46370f14c775ce5 (77 guards, packet 88). Each is source-complete; consult its hosted Lean compiler receipt before promoting the corresponding theorem to kernel-verified status. The distinct exact field case and all-dimensional sieve help the classification, but the global upper bound for arbitrary exponents remains open.
