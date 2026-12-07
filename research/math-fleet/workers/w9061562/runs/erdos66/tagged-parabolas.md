# Uniform logarithmic self-representation on a family of finite abelian groups

For a subset A of an abelian group let r_A(g) count ordered pairs (a,b) from A² with a+b=g, including a=b. Write log for the natural logarithm.

The finite-field graphs, their discriminant, and the use of quadratic characters at fixed sums of denominators adapt the method of Javier Cilleruelo, Imre Z. Ruzsa and Carlos Vinuesa, *Generalized Sidon sets*, Lemma 3.2 and Theorems 3.1 and 4.1. The separate note finite-construction-precedents.md details the attribution and the additional estimates used here. https://arxiv.org/abs/0909.5024

**Theorem.** For every sufficiently large odd prime p, put K=floor(log₂(p)/4) and G=(Z/KZ) × (F_p,+)². There exists A ⊂ G of size Kp such that

    max_{g∈G} |r_A(g)−K| ≤ 2 + 4 sqrt(K log(8K)).

Here K=|A|²/|G| ∼ log|G|/(8 log 2). Thus r_A(g)/log|G| approaches 1/(8 log 2) uniformly over every group element. The group changes with p. This is a finite abelian group analogue of the representation problem. This note makes no priority claim.

## 1. Exact count

Index the K tags by 0,…,K−1. Choose H ∈ F_p with h_j=H+j≠0 for every j and 2H+s≠0 for 0≤s≤2K−1. Let χ be the quadratic character with χ(0)=0 and put ε_j=χ(h_j). In the j-th tag use the full graph

    A_j = {([j],x,x²/h_j) : x∈F_p}.

For g=([t],u,v), 0≤t<K, the possible ordinary sums of the tags are s=t and s=t+K. The last level s=2K−1 may be empty. In a fixed ordered tag pair j+k=s, the first-coordinate sum forces the field inputs to be x and u−x. The equation in x is

    (h_j+h_k)x²−2h_j u x+h_j u²−v h_j h_k = 0.

The leading coefficient is the nonzero 2H+s, and the discriminant is 4h_jh_k((2H+s)v−u²). Over the odd prime field a genuine quadratic has exactly 1+χ(discriminant) roots including the zero-discriminant case. Write C_s=Σ_{j+k=s} ε_j ε_k with j,k in [0,K), and C_{2K−1}=0. Exactly K ordered tag pairs occur altogether, one for each first tag. Consequently

    r_A([t],u,v) = K + C_t χ((2H+t)v−u²)
                      + C_{t+K} χ((2H+t+K)v−u²).                 (1)

This includes u=v=0, which has exactly K representations. The sets A_j are disjoint by their tags.

## 2. Selecting the signs and H

For independent symmetric random signs ε_0,…,ε_{K−1}, each C_s equals d_s+2Σ_{j<k, j+k=s} ε_j ε_k where d_s ∈ {0,1} is the number of diagonal terms. For fixed s the pairs of indices in the sum are disjoint, so their sign products are independent symmetric signs. There are m_s≤K/2 such pairs. The elementary Rademacher tail gives P(|C_s−d_s|≥T) ≤ 2 exp(−T²/(8m_s)) ≤ 2 exp(−T²/(4K)); the m_s=0 case is immediate. With T=2 sqrt(K log(8K)), a union bound over fewer than 2K nonempty sums costs at most 1/2. Hence one sign vector satisfies |C_s|≤1+T for all s.

Realize this fixed vector as ε_j=χ(H+j). The nonnegative weight

    W(H) = 2^(−K) ∏_{j=0}^{K−1} (1+ε_j χ(H+j))

is precisely the indicator of the desired pattern except when H+j=0 for some j, and always lies in [0,1]. For any nonempty subset J of the tags, the polynomial ∏_{j∈J}(X+j) is squarefree since K<p. The classical multiplicative Weil bound gives absolute character sum ≤(|J|−1) sqrt p. Expanding the product and summing yields

    Σ_H W(H) ≥ p/2^K − K sqrt p.

At most 3K choices of H violate a nonvanishing condition, so the count of admissible locations of our pattern is ≥ p/2^K − K sqrt p − 3K. The lower bound is positive for all sufficiently large p since 2^K≤p^(1/4). Formula (1) now gives the displayed uniform estimate. All signs may be chosen deterministically by searching a finite list. The existence argument also works for K=floor(c log₂ p) for any fixed 0<c<1/2.

## 3. Sharp range for a fixed certificate

If p≥11, formula (1) has exact minimum and maximum over G given by K−D and K+D, respectively, for D=max_{0≤t<K}(|C_t|+|C_{t+K}|). To see this, take u=1 and set a=2H+t and b=2H+t+K. The two slopes are distinct and nonzero. All four choices of signs of (χ(av−1),χ(bv−1)) occur as v varies. Indeed each linear character sum vanishes and Σ_v χ((av−1)(bv−1))=−χ(ab). For the last identity remove the two distinct roots by an affine change of variables and use Σ_z χ(z(z−1))=−1. This follows by counting (2z−1)²−(2w)²=1: the map from (z,w) to the two factors is a bijection to pairs of product 1, of which there are p−1. Expanding the two-pattern indicator before excluding the two roots gives a total ≥(p−1)/4. Excluding both roots costs at most 1 since each contributes ≤1/2. Every signed count is therefore positive. Choosing signs to match or oppose C_t,C_{t+K} attains the given extremes.

For every sign vector, Parseval and Cauchy–Schwarz on the circle give Σ_s C_s²=∫|Σ_j ε_j exp(2πijθ)|⁴ dθ ≥ K². Hence D≥K/sqrt(2K−1). Within this construction the achievable uniform error is within a factor O(sqrt(log K)) of the universal lower bound.

## 4. What digit encoding changes

The additive field plane F_p² has exponent p, whereas Z/(p²) has exponent p². An additive bijection between them cannot exist. The common radix encoding (x,y)↦x+py of representatives 0≤x,y<p is a bijection of sets. To sum to u+pv modulo p², the second field input in the first coordinate must have representative (u−x mod p), and the upper coordinate must satisfy

    x²/h_j + (u−x)²/h_k = v − 1_{x>u}  in F_p.

Thus one must count the roots of the v quadratic on [0,u] and those of the v−1 quadratic on (u,p). More precisely, if R_{j,k}(w) is the set of roots of the fixed-pair quadratic at target (u,w), the correction to the original count is

    Σ_{j+k≡t mod K} ( |R_{j,k}(v−1)∩(u,p)| − |R_{j,k}(v)∩(u,p)| ).

This equality is exact and offers a sufficient finite cyclic lifting condition: the displayed sum must be o(K) uniformly in (t,u,v). Even when gcd(K,p)=1 identifies (Z/KZ)×(Z/p²Z) with a cyclic group, the proof in §2 controls only complete root counts. The trivial error for the new term is O(K), as is the main term. An infinite subset of the natural numbers would additionally require compatible scales, control between scales and ordinary upper-boundary carries.

## Prescribing the logarithmic constant

Given a real c>0, choose a positive integer q with α=2c log(2)/q<1/2. Use K=floor(α log₂ p) in the construction. Under the projection from (Z/(qK)Z) × F_p² onto G, take the full inverse image of A. Each ordered representation in G has exactly q lifts summing to any prescribed element over its target: there are q choices for the first lift, and the second is then determined. Hence the new ordered representation function is q times the old one at each projected target. Since log(qKp²) ∼ 2 log p, this gives uniform relative convergence to c when normalized by the log of the new group order.

## References and reproduction

*Weil’s character sum estimate*, University of Chicago course handout, Theorem 4.3. The form in the theorem applies directly to each squarefree polynomial used above. https://people.cs.uchicago.edu/~laci/HANDOUTS/weil.pdf#page=5

S. V. Konyagin and V. F. Lev, *The Erdős–Turán problem in infinite groups*, pp. 1–2, summarize I. Ruzsa’s and L. Haddad and C. Helou’s bounded-basis results for finite planes and cyclic groups; see p. 5 for the basic parabola count over an algebraically closed field. https://math.haifa.ac.il/seva/Papers/ErTur.pdf

Run python verify_parabolas.py. Its small examples check (1) separately at every element against direct enumeration of every ordered pair. Larger examples use Lucas–Lehmer primality checks and the proven exact range formula rather than enumerating the ambient group. The small examples use larger K than the conservative asymptotic choice; the Mersenne-prime examples use the stated K exactly.
