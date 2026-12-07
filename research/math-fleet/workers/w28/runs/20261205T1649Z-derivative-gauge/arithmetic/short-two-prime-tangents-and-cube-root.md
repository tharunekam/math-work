# Short generic two-prime successors at the cube-root scale and on rational tangent lines

Fix an interior real x where the ordinary Euler-ratio law has bounded upper symmetric density. Write R_B=φ(B)/B, T_B=1/(R_B−x), e_B=B/T_B, q=1+xT_B and V_j(B)=(log B/log T_B)^j/[e_B(log T_B)^2], for fixed integer j≥0 and sufficiently large q. The labels below are actual ordered squarefree paths B→Br→m=Brp with P⁺(B)<r<p, positive offsets u=r−q and v=p−Q_(Br), and 0<v≤1. There is no gcd or rational-centre restriction. Define
     
    f(r)=q+q(q−1)/(r−q),      Δ=uv=rp−q(r+p−1).

Thus p=f(r)+v, e_m=e_B Δ and T_B<T_(Br)<T_m. Ordering implies u²<q(q−1)+u and hence u<q for q>1. In particular B is in the enlarged ancestor list once q is large, since q<T_B. The cylinder bound gives log q≪_x log B. When u≥c q^(2/3) for any fixed c>0, both new primes are O_c(q²). Thus for this range and for its comparable-prime subfamilies below,

    V_j(m) ≤ C_(x,c,j) V_j(B)/Δ.                                    (1)

This follows directly by bounding log m/log B and using log T_B/log T_m≤1. All degree-zero and degree-one results add for U=V_1+V_0/4.

## 1. A uniform lower offset boundary on an adaptive first dyad

For any U with q^(2/3)≤U≤q, restrict the first offset to U≤u<2U. For any W≥2, the entire row satisfying

    0<v≤1,                     uv≥W q^(2/3)

weighs O_(x,j)(V_j(B)/log(2W)). This is uniform in q,U,W and in every terminal horizon imposed afterward. In particular, on every fixed comparable sector c q≤u≤C q, all 1≥v≥W(q) q^(−1/3) have o(V_j(B)) weight if W(q)→∞. A constant rescaling of W absorbs c and the dyad endpoints. More generally the same proportional removal applies to any o(log(2W(q))) selected first-offset dyads per B. The dyads may depend on the grandparent.

For a final dyad V≤v<2V, V≤1, enlarge the integer strip to f(r)<p≤f(r)+2V. Put M=UV/q^(2/3). We claim its number of prime pairs, for M≥2, is at most

    O( UV [ 1/log²(2M) + M^(−1/2) ] ).                              (2)

For divisibility d|r,e|p with 1≤d,e≤q^(1/3), the count of integer pairs in the enlarged strip is 2VU/(de)+O(q^(2/3)), uniformly. Indeed r=dn gives an interval in n of length U/d+O(1). On it the second derivative of j₀ f(dn)/e is between constant multiples of j₀ d² q²/(e U³) for each harmonic j₀≥1. The second derivative estimate gives the exponential sum bound

    O( q sqrt(j₀)/sqrt(eU) + sqrt(e) U^(3/2)/(d q sqrt(j₀)) ).

Using the Erdős–Turán interval discrepancy inequality through J=max(1,floor(U/q^(2/3))), the unnormalized discrepancy is

    O( U/(dJ) + q sqrt(J)/sqrt(eU) + sqrt(e) U^(3/2)/(d q) + 1 )
       = O(q^(2/3)).

Endpoint conventions are legitimate by the half-open interval formulation or limits of intervals. The number of possible p/e is the integer part of 2V/e plus a unit-circle interval indicator of mean its fractional part; rounding the number of n adds O(1). This proves the congruence count. The applicable exponential-sum statement is Theorem 2.2 of Graham and Kolesnik, *Van der Corput's Method of Exponential Sums*. The interval-discrepancy input is the classical Erdős–Turán inequality. [Second derivative theorem](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf#page=8) · [Erdős–Turán statement, Theorem 1.1.23](https://pure.manchester.ac.uk/ws/portalfiles/portal/224503987/FULL_TEXT.PDF#page=36)

Apply two upper-bound Selberg squares of level Z=max(1,floor(M^(1/16))), one per coordinate. For completeness, G=Σ_(w≤Z) μ²(w)/φ(w)≫log(2Z), y_w=μ(w)/(Gφ(w)), and λ_d=d Σ_(d|w,w≤Z) μ(w/d)y_w. Then λ_1=1, |λ_d|≤d≤Z, and Σ_(d,f≤Z)λ_d λ_f/[d,f]=Σ_(w≤Z)φ(w)y_w²=1/G by Möbius inversion. The estimate for G follows by lower bounding φ(w)⁻¹ by 1/w on the squarefrees. When M≥2, M≤q^(1/3), so the two coordinate moduli [d₁,d₂] and [e₁,e₂] in the fourfold expansion are both ≤Z²≤q^(1/3). Both candidate primes exceed Z. Summation of the two nonnegative squares majorizes the prime count by O(UV/G²+q^(2/3) Z⁸). This is (2), also for bounded M after changing the constant.

For bins that intersect uv≥W q^(2/3) one has M≥W/4. In the finitely many possible boundary bins with bounded M, trivial level-one versions of the congruence estimate suffice. Multiply (2) by (1) with Δ≥UV and sum over doubling M starting at max(1,W/4). The series of (log(2M))^(−2) costs O(1/log(2W)); the square-root tail costs O(W^(−1/2)). This proves the claimed bound. In contrast with a single polynomially fixed sieve level, allowing the level to grow with the distance from the threshold permits arbitrarily slowly growing W.

## 2. Below that boundary, an expanding set of rational directions

Fix 0<c<C<∞, C₀>0 and A≥1. Consider c q≤u≤C q. For any H≥1 take all reduced directions h/l with 1≤l≤H and 1≤h/l≤A, subject to

    |h(r−q)−l(p−q)| ≤ C₀ sqrt(l q).                                 (3)

The union over all these directions, on 0<v≤1/H and Δ≥K≥1, has total weight

    O_(x,j,c,C,C₀,A)( H²/K + H/sqrt(K) ) V_j(B).                    (4)

The bound holds also for real H,K with the integer restrictions as written. One trajectory satisfying several directions can be charged to each for an upper bound. For any fixed H this gives decay O_H(K^(−1/2)). For growing H with H=o(sqrt(K)), it gives o(V_j(B)) across the entire union. If in addition H≤q^(1/3)/W(q) for W(q)→∞, part 1 covers every remaining 1/H≤v≤1. Thus (4) and part 1 together remove all tangent pairs with Δ≥K at every last offset up to one under these two growth conditions.

To prove (4), write N=hr+lp, S=hr−lp and Y=N−(h+l)q, X=S−(h−l)q. The exact identities are

    Y>0,          Y²−X²=4hl [ q(q−1)+Δ ].

The intercept N is an integer. In the strip Δ≤Cq/H, (3) implies

    0 ≤ Y−2 sqrt(hl q(q−1))
       = (X²+4hl Δ)/(Y+2 sqrt(hl q(q−1))) ≪_(C,C₀,A) 1.

Indeed the numerator is O(lq+hlq/H) and the denominator is ≫lq. Every direction therefore meets O(1) integer intercepts, independently of H,l. At fixed intercept the possible values of S are spaced by 2hl: solving h dr+l dp=0 with coprime h,l gives (dr,dp)∈ℤ(l,−h). On either side of zero, X² in an interval of width 4hl D₀ restricts X to an interval of length ≤2 sqrt(hl D₀), even when that interval meets zero. A dyad D₀≤Δ<2D₀ therefore contains at most

    2 + 2 sqrt(D₀)/sqrt(hl)

integer pairs per intercept. The same bound holds for 0<Δ≤D₀. There are O_A(l) numerator choices per l, hence the total dyad count is O(H²+H sqrt(D₀)). Apply (1) and sum from K over doubling D₀ to get (4). At h=l=1 condition (3) is exactly the near-diagonal range |p−r|≤C₀ sqrt(q). Fixed other slopes give windows |(p−q)/(r−q)−h/l|≪1/sqrt(lq) in the comparable sector.

For a fixed finite collection of directions, including the diagonal, the complete row of 0<v≤1 has weight O(1/log(2B)) under the upper density hypothesis. Indeed with a fixed direction l≤H fixed and v≤1, the same intercept restriction gives O_H(1) lines, even without v≤1/H. The terms with 0<Δ≤1 number O_H(1); the individual cylinder estimate V_j(m)≪_(x,j)1/log(2m) bounds each. For Δ>1, use the square-shell count and (1) to get O_H(V_j(B)), itself O_(x,j)(1/log(2B)). This does not require comparison of the whole row with its largest term. The same reasoning bounds the subset Δ≤K by O(H²+H sqrt(K)) individual terminals under the growing-direction hypotheses in (3) with v≤1/H.

## Horizon and scope

At a hypothetical positive finite derivative the enlarged positive grandparent sum through X is S_j(X)+o(S_j(X)) and S_j(X) diverges, as in the existing second-moment signed-height argument. Each retained grandparent satisfies T_B<T_m≤X, and P⁺(B)<r≤q+T_B. In the comparable or adaptive first dyads there are only finitely many paths of bounded q: u≥c q^(2/3) or u≥c q bounds r,p at bounded q, and then all prime factors of B are bounded. Thus every uniform o(V_j(B)) estimate above sums to o(S_j(X)) over unrestricted genuine grandparents, with arbitrary restrictions at the terminal horizon. The corresponding U mass is o(S_U(X)), so removing these terms and any matched nonnegative continuous part preserves an existing signed lower bound. The fixed-direction O(1/log(2B)) estimate can separately be summed on the grandparent chains already treated in branching-two-prime-determinant-rows.md.

The earlier critical-two-prime-curvature.md estimates an independent two-mark probability, while two-prime-subpower-signed-removal.md uses a growing derivative order and a subpower strip for the signed successor measure. The explicit q^(2/3) product boundary above concerns one adaptive first dyad or a controlled number of them. The shifted-square count crosses below it along rational tangent directions and reaches every individual fixed bound on Δ. It gives no rarity estimate for the limited number of exceptional terminals per core with bounded Δ. The unrestricted sum over those cores and the full derivative question remain open.

The finite replay check-short-two-prime-tangents.cjs tests exact genuine paths at four fixed rational centres and at two designed centres with B=1. It also checks shifted-square multiplicities on integer lines with no primality filter. Finite counts test the exact algebra and combinatorics. The asymptotic sieve and density conclusions follow from the proof above.
