# Absolute vacancy-price budget for exceptional layers and uniform guard fibers

Written proof; no independent finite replay or Lean certificate for this additional deduction. It applies to arbitrary square-free graphs and any partition of the axes, not just the syndrome construction.

Let H be square-free on Q_n with n=m+k, m>=2, k>=1. Freeze the k guard bits y to obtain data layers H_y on Q_m. Write K=2^(n-1), p_i for each directional density, p_y,v_y for the normalized density and vacancy of H_y, and lambda>=0 for the fixed ambient vacancy price. Write L_d(t) for the maximum of p-t*v on Q_d. Set

    lambda' = lambda*(m-1)/(n-1),
    P_y = p_y-lambda'*v_y,
    a = mean_y (L_m(lambda')-P_y) >= 0,
    s = sum_(i guard)(p_i-1/2),
    z = 4*lambda*Z_touch/((n-1)*K) >= 0,

where Z_touch counts geometric empty squares having at least one guard axis. Let D=n(L_n(lambda)-P(H)) be the normalized absolute deficit, measured in crossing-site units.

Exact counting gives

    Phi(H)/K = m*mean_y P_y + k/2 + s - z,

with Phi=e-4*lambda*Z/(n-1). To see the vacancy coefficient, there are m*(m-1)*2^(m-3) data squares in each layer; summing over 2^k layers and dividing by K gives m*(m-1)/4. All other vacancies are Z_touch.

Construct a competitor by placing an optimizer for L_m(lambda') in every layer and taking a parity row on every guard axis. The data layers are square-free. Every square touching a guard axis has exactly one edge in that direction, so is neither full nor empty. Each guard row has K/2 edges. Its score divided by K is m*L_m(lambda')+k/2. Consequently

    D >= m*a - s + z.                         (1)

The construction works for every partition and every choice of the data layer optimizers. There is no independence or symmetry assumption on H.

For gamma>0 let B be the set of bad layer sites y where L_m(lambda')-P_y>=gamma, and q=|B|/2^k. Then a>=gamma*q and (1) implies

    m*gamma*q <= D+s-z.                         (2)

In particular if D=o(1), s=O(1), gamma is fixed and k=o(m), the fraction of guard sites having even one adjacent bad layer is at most k*q=o(1). Without the s=O(1) assumption, s<=k/2, so the same conclusion follows for k=o(sqrt(m)). The bound counts the union of k translates of B and does not require guard adjacency independence.

## Uniform guard-fiber obstruction

Call a guard site edge y--y^j uniform-full if its corresponding physical guard edge is retained at EVERY data vertex. Square-freeness then forces H_y and H_(y^j) to have disjoint physical data-edge sets. Their densities sum to at most one. This is not true in general for guard fibers with nonconstant data dependence.

Suppose L_m(lambda')>=1/2+gamma. Every layer with p_y<=1/2 belongs to B since lambda'>=0. Thus every uniform-full guard site edge has at least one endpoint in B. Their count U is at most k*|B|; normalized in crossing-site units, their total physical edge contribution is 2*U/2^k <= 2*k*q.

If EVERY guard fiber is constant (either uniform-full or empty), the guard edge contribution is exactly k/2+s. Substituting k/2+s<=2*k*q into (1) gives

    D >= k/2 + (m*gamma-2*k)*q + z.             (3)

In particular D>=k/2 whenever m*gamma>=2*k. This holds at zero vacancy price too and does not require low guard-direction density as an input. Even if the uniform guard construction has every guard row balanced, its data-layer score loss is necessarily macroscopic on the crossing-site scale.

More generally the total nonuniform-fiber guard edge contribution is at least

    k/2+s - 2*k*(D+s-z)/(m*gamma).

Since replacing all guard rows by parity while keeping H_y is also a legal competitor, D>=-s+z. Therefore a uniformly absolute-near-optimal sequence with k=o(m), fixed gamma and D=o(1) must have at least (1/2-o(1))*k crossing-site units of guard edges on nonuniform fibers: use s>=-D and (2) with s<=k/2. Uniform-full fibers contribute only o(k). In this deduction k>=1; the term D/k tends to zero even for bounded k.

Under a hypothetical positive limiting priced surplus L(lambda)>1/2, the hypothesis L_m(lambda')>=1/2+gamma holds for any fixed 0<gamma<L(lambda)-1/2, since lambda'<=lambda, vacancy is nonnegative, and restriction gives L_m(lambda)>=L_n(lambda)>=L(lambda). Thus (3) excludes all data-independent guard-fiber shielding constructions with k=o(m) on the absolute-near-optimal sequence. It also shows that for bounded or slowly growing guard sets satisfying the stated surplus bounds, almost all layer sites cannot have any disjoint exceptional neighbour when their own score exceeds 1/2+gamma.

This is a new restriction on the geometry of shielding, not a proof that arbitrary nonuniform fibers admit profitable repairs. The canonical root CofinalSparseWitnesses remains unresolved.
