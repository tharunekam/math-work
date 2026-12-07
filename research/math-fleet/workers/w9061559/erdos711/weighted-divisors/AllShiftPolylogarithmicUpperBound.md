# A logarithmic-factor bound for distinct multiples in every interval

Let F(n) be the least number of consecutive integer slots in which, for **every** initial offset, there are distinct representatives of the rows of multiples of 1,...,n. With natural logarithms,

    F(n) ≪ n^(4/3) (log n)^(1/3) (log log n)^2.                  (1)

This improves the factor exp(O(log n/log log n)) multiplying n^(4/3) in Chen and Korsky, Theorem 1.1 (v2, August 2026). It applies to the unrestricted row set and arbitrary shifts. The requested prize estimate F(n)=n^(1+o(1)) is still open. Replacing the slot count by the length of an open interval with integer endpoints adds one.

The argument uses the parity halves, midpoint and Cauchy–Schwarz from the progression-union method of Chen and Korsky. Two further steps replace the maximum divisor count in that argument. We count **complementary divisors** along a full row, and restrict the two recovered endpoints to points incident to many rows. This lets us average both endpoints over the original progressions. All constants below are absolute. All finite configurations discussed before the final asymptotics may have arbitrary integer starts.

## 1. Counting divisors along one row

Fix an integer X, a length L, and a family D⊆(X/2,X]∩N with m elements. For each e∈D, let S_e={a_e+je:0≤j<L}. Assume their union U is inside an interval of H=XL slots. For h>0 write N_X(h)=#{d∈(X/2,X]:d|h}, and write N_D for the restriction to D. For any u∈U one has

    Σ_{v∈S_e, v≠u} N_X(|v−u|)
        ≤ 8L Σ_{b|gcd(e,a_e−u)} φ(b)/b
        ≤ 8L τ(e).                                               (2)

Indeed put k=|v−u|/d. It is positive and ≤2L. For each k and each sign, the restriction kX/2<±(a_e+je−u)≤kX puts j in a real interval of length <k. Let g=gcd(e,k). The congruence modulo k is impossible unless g divides a_e−u; otherwise j lies in one residue class modulo k/g. There are at most 2g choices per sign. Expand g=Σ_{b|g}φ(b), retain the necessary b|a_e−u, and count k≤2L divisible by b. This proves (2), including the case a_e=u.

## 2. Paths with two well-covered endpoints

Suppose |U|≤m, as happens in a violation of Hall's inequality. Assume L is even and ≥4. At each site z let deg(z)=#{e:z∈S_e}. Fix K=65536 and V={z∈U:deg(z)≥L/K}. Since there are at most m sites, fewer than mL/K incidences involve the complement of V. Thus at most m/64 rows have more than L/1024 occurrences outside V. Call the other rows good for the endpoint restriction.

Suppose the rows have τ(e)≤B, or, more generally, discard the rows with τ(e)>16 times the mean of τ over D and take B to be that threshold. In the latter case at most m/16 further rows are discarded. Keep the intersection of the two good sets. Its size is at least 0.9m in either situation. Split each remaining row into its two parity halves of L/2 terms. A path first uses a parity half for row d, visits a shared point u, enters a *different* parity half for row e, and finishes at w≠u in that half. Different halves meeting at u come from different rows. For each ordered choice of its first three vertices there are ≫L acceptable choices for w for which

    w∈V,    x=(u+w)/2∈V,    N_X(|w−u|)≤128 B.                  (3)

There are L/2−1 possible endpoints before filtering. The midpoint belongs to S_e and varies injectively with w. Each requirement involving V discards at most L/1024 choices. By (2), the last requirement discards at most L/16 choices. Thus a fixed positive fraction of L remains, even when L=4. If t(u) is the number of retained rows through u, Cauchy–Schwarz gives Σ t(u)(t(u)−1) ≥ (0.9mL)^2/m−mL ≫mL². The number of paths satisfying (3) is therefore ≫mL³.

Send such a path to (d,x,w). This determines u=2x−w and the parity of the original half of row d. Each possible e divides the nonzero |w−u|, and e with u determines its parity half. The last bound in (3) thus bounds the number of paths per image by 128B. Let m_d(c)=#{v∈V:v≡c mod d}. The image satisfies w≡2x−a_d (mod d). The map c↦2c−a_d has at most two preimages per residue; Cauchy–Schwarz bounds Σ_c m_d(c)m_d(2c−a_d) by √2 Σ_c m_d(c)². We have proved

    m L³ ≪ B E(V),       E(V)=Σ_{d∈D}Σ_c m_d(c)²
       = m|V| + Σ_{u,v∈V, u≠v} N_D(|v−u|).                     (4)

We only used the upper bound B on the kept rows; the energy on the right can count every row of D. The constants do not depend on B.

A useful consequence already yields F(n)≪n^(4/3)log n. Set B=16(Σ τ(e))/m. Because each endpoint v∈V has at least L/K incidences in the original family, (2) bounds the off-diagonal energy, for each u, by O(Σ_e τ(e)). With |V|≤m this gives E(V)≪m Σ_e τ(e). From (4),

    L³ ≪ (Σ_e τ(e))²/m ≤ Σ_e τ(e)².                             (5)

This holds for every deficient family, including rows with very different divisor counts. The elementary moment bound Σ_{d≤X}τ(d)^2≪X(1+log X)^3 proves the indicated preliminary estimate by giving one disjoint block to each dyadic range of moduli.

## 3. Averaging both endpoints

For (1) first require T≤τ(e)<2T for all e∈D, and take B=2T in (4). Put M_b=#{e∈D:b|e}. Let ℓ=1+log log(3X). Averaging each endpoint in V over its ≥L/K incident rows gives

    E(V) ≪ m² + Σ_{b≤X} (M_b/b) Σ_{g|b} φ(g) M_g
                 + (m/L) Σ_{e∈D}τ(e).                          (6)

Here is the full calculation. In the off-diagonal sum we may replace N_D by N_X and multiply the sum over u∈S_r, v∈S_e, v≠u, over r,e∈D, by K²/L². Apply (2) for fixed u=a_r+jr. For b|e the congruence b|a_e−a_r−jr has at most L gcd(b,r)/b+1 values of j. Dropping the factor φ(b)/b≤1 in the resulting upper bound gives (6) after expanding gcd(b,r)=Σ_{g|b,g|r}φ(g). Restoring the diagonal term costs at most m².

Rearrange the main sum in (6) as

    Σ_g [φ(g)/g] M_g Σ_k M_{gk}/k ≪ ℓ Σ_g M_g².

In fact the inner sum is Σ_{e∈D,g|e}σ_{−1}(e/g), at most O(ℓ M_g). Since τ(gv)≤τ(g)τ(v), membership in D gives

    M_g ≤ [τ(g)/T] Σ_{v≤X/g}τ(v)
        ≤ [X(1+log X)/T] τ(g)/g.

It follows on summing over g|e for e∈D that

    Σ_g M_g² ≤ [X(1+log X)/T] Σ_{e∈D}Σ_{g|e} τ(g)/g
              ≪ m X(1+log X) ℓ²/T.                             (7)

The divisor sum in (7) is at most ∏_{p|e}(1−1/p)^(-2). For completeness, the product with exponent −1 is O(ℓ) for e≤X: the primes up to log(3X) contribute O(log log(3X)) by the elementary Mertens product bound. The logarithm of the remaining product is O(ω(e)/log(3X))=O(1). The same argument bounds σ_{−1}.

Together (4), (6) and (7) imply for every deficient family in the specified divisor-count class

    L³ ≪ mT + X(1+log X)ℓ³ + mT²/L.                             (8)

Here mT≤Σ_{d≤X}τ(d)≤X(1+log X) and mT²≤Σ_{d≤X}τ(d)^2≪X(1+log X)^3. Thus when L≥(1+log X)², the right side of (8) is O(X(1+log X)ℓ³), uniformly in T.

## 4. Allocation to every modulus and every starting value

Use dyadic T from 1 through (1+log X)^8 for the ordinary classes, taking a final class boundary T₀ between (1+log X)^8 and twice that number. There are O(ℓ) ordinary classes. Give each a separate H=XL slot interval, with the same even L above a sufficiently large absolute multiple of [X(1+log X)]^(1/3)ℓ. This exceeds (1+log X)² once X is large. Select L consecutive multiples from each row in the interval. If any subfamily failed Hall, (8) would contradict the choice of L. Hall's theorem therefore gives distinct representatives for all rows in that class.

Put all rows with τ(e)≥T₀ into a *single* tail class. In (5) every subfamily of this tail is bounded by

    Σ_{e≤X, τ(e)≥T₀}τ(e)^2 ≤ T₀^(-1) Σ_{e≤X}τ(e)^3 ≪ X/(1+log X).

An additional block of the same length handles the tail. The estimates of the second and third divisor moments need no short-interval theorem. For integer j≥1, τ(k)^j≤d_{2^j}(k), where d_r counts ordered factorizations into r positive factors. At each prime-power level of k, record the subset of the j chosen divisors containing that level; the resulting 2^j factors determine the j divisors. Summing d_r(k) for k≤X gives at most X(1+log X)^(r−1) by summing r−1 factors harmonically.

Choose dyadic integer X=1,2,4,...,2^ceil(log₂ n). Use only row labels ≤n in the upper class. Allocate separate consecutive blocks for every class at every scale. Their total length is O(n^(4/3)(log n)^(1/3)(log log n)²), by geometric summation; finitely many small X can use one block per row. Within any block of XL slots, every period e≤X has at least L hits. The construction works at every offset and the blocks make its choices mutually distinct. This proves (1).

## Verification and attribution

The accompanying exact path checker reconstructs every midpoint and tests every image fibre in four finite incidence configurations. The complementary-divisor checker tests (2) on 53,671 point-row pairs and independently verifies the two-endpoint incidence sum and gcd rearrangement on five finite families with different translates. The asymptotic theorem rests on the written proof. The finite computations are sanity checks. An earlier, independent weighted-divisor approach gives a weaker subexponential factor and is kept alongside this argument.

The prior work used here is [Chen and Korsky, Improved Bounds for Distinct Multiples in Intervals, arXiv:2607.26450v2, Lemma 2.1](https://arxiv.org/abs/2607.26450v2). The restriction (3), complementary-divisor count (2), and double-endpoint estimates (6)–(8) above supply the refinement. The finite-to-asymptotic argument was independently audited. No Lean or official stock verdict is claimed for (1). The separate checked reduction and Hall proof have their own receipts.
