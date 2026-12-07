# Reduced Euler defects and a simultaneous bound over all insertion lengths

This sharpens all-squarefree-block-farey-packing.md. Use its fixed interior x, positive squarefree base B, large q=φ(B)/e_B and positive descendant Bd with (B,d)=1. Let k=ω(d)≥1, t=d−φ(d), g=gcd(d,φ(d)), n=d/g, s=t/g, y=n/s>q. Each prime of d is odd and exceeds q. Define the reduced multiplier z=1/[s(y−q)] and the raw multiplier a=z/g. The exact formulas are T_(Bd)=T_B n z and n=q s+1/z.

## Reduced defect floor

Put r=P⁻(d). The following statements hold for every odd squarefree d>1, without a density hypothesis:

    g divides ∏_{p|d, p>r} ((p−1)/2),    n≥2^(k−1)r,    s≥2^(k−1).

For each prime l|g, some p|d has l|(p−1). Here l≥r, hence p>r. As l is odd it divides (p−1)/2. The squarefreeness of g gives the product divisibility, including the empty product for k=1. Bound that product by d/(r·2^(k−1)) to get the second inequality. The factor r alone implies 1−φ(d)/d≥1/r, giving the third. Thus the reduced denominator keeps the exponential rank bound even when numerous prime factors cancel internally.

## Uniform packing without a restriction on the raw multiplier

Fix h≤k, G≥1, M=2^h and g≥G, with t²(y−q)≤C M G². We now obtain the sum-to-maximum conclusion for every subset for arbitrary positive a and arbitrary G, simultaneously within the fixed h,G row. The size bound is the same as in the predecessor.

Indeed t≥MG/2, while t≤CMG²a, so w=Ga≥1/(2C). Substitution gives

    T_(Bd)/T_B=1+qta,
    1+q M w/2 ≤ 1+qta ≤ 1+CqM w².

Therefore log T_(Bd) is comparable with log q+log(2M)+log(2+w), uniformly in all h,G and positive a. This follows directly for w≥1 and, for 1/(2C)≤w≤1, by absorbing the C-dependent constant in the lower bound for large q. The predecessor's log(2Bd) comparison with log(2BG) and its O_C(1) count per a-dyad hold on this entire row. In dyads H≤a<2H the logarithmic denominator is thus comparable with the same base plus log(2+GH). Summing backwards from the largest a gives a convergent geometric series with a uniform constant. The dependence on C,x,j is allowed. There is no minimum a and no upper bound on G beyond those forced by the window itself.

## An estimate across every rank and every cancellation factor

Fix C,ε>0 and any 0<δ<1. Take all squarefree offspring for which, with their actual k and g,

    s²(y−q)≤ C·2^k,                  g≥K(1+z)^(1+ε),       K≥1.

Their combined V_j(Bd) weight is O_(x,C,j,ε,δ)(K^(−1+δ)) times V_j(B). This is one estimate over all ranks and all values of g. It gives a vanishing fraction of the eligible parent budget as K→∞ when the established parent sum bound applies.

For fixed k use the reduced denominator s. It satisfies 2^(k−1)≤s≤C2^k z, so z≥1/(2C). Distinct reduced slopes are separated by 2^k/(s₁s₂), by the odd Euler numerator and injectivity. The elementary dyadic packing argument gives O_C(1) members of any z-dyad at this rank, with no grouping by g. Also

    n=q s+1/z ≪_C q·2^k(1+z),      g=d/n ≥ (q/2)^k/[C' q(1+z)].

The latter inequality uses d>q^k. Since n z=y/(y−q)>1 and z≥1/(2C), log n≤log(T_(Bd)/T_B)+O_C(1). Finite upper density gives log T_B≪_x log B at large q. From the exact moment weights it follows that, for every σ>0,

    V_j(Bd)/V_j(B)
    = (z/g) (log(Bd)/log B)^j (log T_B/log T_(Bd))^(j+2)
    ≪_(x,C,j,σ) (1+z) g^(−1+σ).

Here the dimensionless logarithm ratio for the numerator is bounded by O(1+log(2g)) after using d=ng, T_(Bd)>T_B and the bound on log n. Its fixed power is absorbed in g^σ.

Choose θ,σ>0 with θ+σ<δ and (1+ε)σ+(2+ε)θ<ε. Use the lower bound K(1+z)^(1+ε) on g with exponent 1−σ−θ, and its rank lower bound with exponent θ. The price per term is at most a constant times

    K^(−1+σ+θ) · (q/2)^(−(k−1)θ)
        · (1+z)^[−ε+(1+ε)σ+(2+ε)θ].

The sum over k≥1 is bounded uniformly for q≥4. The sum over z-dyads converges by the strictly negative last exponent and z≥1/(2C). This proves the displayed bound. It controls the part with large internal cancellation relative to z. The complementary sector and the complete Erdős assertion remain open.

Run the accompanying check-reduced-euler-defect.cjs for the exact finite controls. They test every odd support on fourteen specified primes, the original signed defect, the time-scale identity, and examples satisfying the large-cancellation window.
