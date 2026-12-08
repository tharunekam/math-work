# Rank-sensitive deterministic switching obstruction for quadratic direction signs

Research handoff to the active W163 owner (generation 14, checkpoint 9170e03c1623d7e280057737fd3d70969bf149de). This is not an official root proof. It develops a separate rank-sensitive regime beyond correlated-simplex-moments and the previous quadratic-plucker compatible-flat threshold. No ownership change or upstream filing.

Let V=F_2^m, E=exterior^2 V, D=dim E=binom(m,2). A triangle on distinct x,y,z has label f((x+y)∧(x+z)) + g(x,y)+g(y,z)+g(z,x), where g is ANY pair function, even selected adaptively after f. Let f be a Boolean polynomial of degree at most two. Its polar form B is alternating. We may add any Plücker quadratic Q_ω vanishing on decomposable vectors: its polar form is ω(p∧q), for ω in (exterior^4 V)^*. Let 2s be the minimum rank of B+ω∘wedge over these ω. This is a property of the actual direction-plane function, independent of arbitrary affine-linear gauge. (We need only the existence of a representation of this rank; no algorithm to compute the minimum is asserted.)

## 1. Sparse or arbitrary restrictions: one factor per hyperbolic pair suffices

By the symplectic decomposition of an alternating form, choose linear forms A_i,M_i on E, i=1,...,s, such that B+ω∘wedge is the polarization of sum_i A_i M_i. Subtraction leaves an affine-linear function, so on all decomposable p,
    
    f(p) = c + L(p) + sum_i A_i(p)M_i(p).

This holds also at zero after choosing c=f(0). For a pair x,y put p_xy=x∧y. It is decomposable, and p_xy+p_yz+p_zx=(x+y)∧(x+z). Give each pair the vector color
    
    (A_1(p_xy),...,A_s(p_xy), g(x,y)+f(p_xy)).
    
There are at most C=2^(s+1) colors, **not** 2^(2s+1). On any pair-homogeneous vertex subset, for each i all three A_i on the triangle's edges equal a common a_i. In F_2, A_i(p_xy+p_yz+p_zx)=a_i; the product term at the sum equals a_i times the sum of the three M_i values, exactly the sum of its three edge product values. The affine term also adds correctly because there are three edges. Consequently f(p_triangle)=f(p_xy)+f(p_yz)+f(p_zx); the triple color is exactly the common last component of the pair color. This is deterministic and simultaneous for every g. No randomness or affine density assumption.

Thus every N-point restriction has a monochromatic k-set whenever N >= C^(C(k-1)+2). For completeness, the elementary multicolor graph focusing proof starts with N vertices, selects a vertex, and retains a largest one-color neighborhood. With N >= C^(t+1), after t=C(k-1)+1 selections at least one further vertex remains (the recurrence n_j >= (n_(j-1)-1)/C gives n_t >= C-1/(C-1)>0). Every selected vertex has a forward color; pigeonhole gives k of the t vertices with the same color. In particular s <= (1/2-ε) log_2 log_2 N ensures monochromatic size ω(sqrt(log_2 N)) for any fixed ε>0 and sufficiently large N. This closes low effective polar rank on even extremely sparse restrictions, without any bound on ambient dimension.

## 2. Dense restrictions: common isotropic space with dimension ceil(m/(s+1))

View A_i(x∧y) as s alternating bilinear forms on V. Start with W=0. If dim W=d and (s+1)d<m, the common orthogonal space to W has codimension at most sd (one linear equation for each basis vector and each form). It contains W and has dimension >d, so append an independent vector. Iterate to obtain W with dim d >= ceil(m/(s+1)), and A_i vanish on exterior^2 W. On any affine coset of W, f of each triangle direction therefore equals c+L of its bivector.

For an N-point subset X, some coset contains at least ceil(N/2^(m-d)) points. On it choose a basepoint a and write x=a+u. Then f of a triangle equals the sum over its three pairs of c+L(u∧v), so after adding g it is the coboundary of an ordinary graph. The ordinary graph Ramsey bound R(k,k)<=binom(2k-2,k-1)<=2^(2k-2) gives a monochromatic k-set whenever ceil(N/2^(m-d))>=2^(2k-2). In the full ambient space this gives k>=floor(d/2)+1. Hence if s=O(sqrt(m)), full-space templates cannot beat the quadratic-exponent scale under ANY pair switch. If s=o(sqrt(m)), the guaranteed clique is ω(sqrt(m)). For density N=2^(m-h), the same obstruction applies when d-h=Ω(sqrt(m)); the ceiling formula handles integer rounding. In general a large compatible affine flat alone does not guarantee a monochromatic set of the same cardinality after arbitrary switches; this argument explicitly pays the graph Ramsey cost.

This dense argument extends to arbitrary-degree functions satisfying a linear-factor cover on decomposable p, namely f(p)=c+L(p)+sum_{i=1}^s A_i(p)H_i(p), for arbitrary H_i. No degree or other restriction on H_i is needed. The sparse graph-color argument in §1 requires the M_i linear and is not claimed for arbitrary H_i.

## 3. Typical quadratic polar forms remain outside the rank-sensitive regime

For uniform B on alternating forms on E, bound the probability of rank <= r after adding ANY four-form. For a fixed shift the form is still uniform. Any rank <=r alternating matrix has radical containing some (D-r)-space; for each such space all eligible forms descend to the r-dimensional quotient, which has 2^binom(r,2) alternating forms. There are at most 4*2^(r(D-r)) such subspaces by the Gaussian binomial product bound. Union over at most 2^binom(m,4) shifts. Thus for 0<=r<=D,
    
    Pr(min_ω rank(B+ω∘wedge) <= r)
      <= min(1,4*2^(binom(m,4)-binom(D-r,2))).
    
The exponent simplification is exact: binom(D,2)-r(D-r)-binom(r,2)=binom(D-r,2). Since binom(m,4)~D²/6, for any fixed ε>0 and r<= (1-1/sqrt(3)-ε)D this probability is exp(-Ω(m^4)) (for positive threshold). Thus random quadratic labels almost surely have effective polar rank Ω(m²), even modulo the full Plücker ideal in degree two. This precludes extending §2 to typical full-rank random quadratics merely by choosing a clever quadratic representative. It does not show that those labels avoid large cliques.

## 4. Relation to earlier W163 work and verification limits

The earlier quadratic-plucker/QUADRATIC_PLUCKER.md already proves compatibility iff polar form on the flat is a four-form, and gives cubic-root compatible-flat threshold for random quadratic signs. We do not repeat those results. Here the new reductions pay for unrestricted adaptive pair switches, and the effective rank modulo Plücker gauges determines when the deterministic obstruction reaches the quadratic scale. The common-isotropic greedy argument and symplectic normal form are standard linear algebra (see e.g. Gow–Quinlan, On the vanishing of subspaces of alternating bilinear forms, https://maths.ucd.ie/~rodgow/alternatingnew.pdf). The finite-field Plücker quadrics are classical. No external originality claim.

The audit independently checks symplectic decomposition and rank; Plücker terms vanish on decomposable bivectors; factored labels agree; pair-homogeneous feature implication; common isotropic dimension and flat coboundary formula; and all alternating rank matrices through dimension six. Deterministic samples are not claimed exhaustive except the stated matrix count. Lean candidates check the local algebra and arithmetic only; full dimension, graph Ramsey and probability arguments remain analytic. No stock checker or root proof. Next: high effective rank with arbitrary switches (not simply high polynomial degree), or a route using the rank of a restriction rather than global rank. Preserve W99 exclusions and W72 reconciled canonical landing.
