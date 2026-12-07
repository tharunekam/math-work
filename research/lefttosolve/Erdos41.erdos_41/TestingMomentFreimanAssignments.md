# A constant-query test for integral moment-curve Freiman assignments

Let Γ_h, K=F_q, ℓ=h+1 and p=char K be as in [the single-orbit group theorem](UniformMomentFreimanGroup.md). Fix its joint balanced relation between two disjoint ℓ-sets, normalize a positive role to zero, and put s=2ℓ, k=s−1. Write the signed template with central coefficient one in the form

    f(x)=Σ_(u∈U)c_u f(x+a u),       |U|=k, a≠0.

Given an arbitrary f:K→A into any abelian group, sample (x,a) uniformly from K×K*. Let δ be the probability of failure of this one test. If δ≤1/(16ks), then there is a unique constant-plus-homomorphism function F(x)=b+L(x,x²,…,x^h) at distance at most δ/(1−2kqδ/(q−1)) from f, where distance is the fraction of changed sites. The codeword is obtained pointwise from the most frequent of the q−1 central evaluations. In particular an injective integer labeling must violate more than 1/(16ks) of the entire orbit, regardless of its span or its lower-order sum uniqueness. The upper bound δ≤s·dist(f,code) follows by sampling the s template roles. For a nearby codeword the quantitative lower bound is therefore linear in its distance.

## Full presentation survives erasing whole slopes

Let D⊂K* with fewer than q/s missing slopes. The integral presentation using only (x,a) with a∈D and arbitrary x still equals ℤ⊕(K,+)^h.

First work over an algebraic closure of any characteristic different from p, including characteristic zero. For a fixed nontrivial character of (K,+), varying a∈K* runs through all nontrivial additive characters. The Fourier transform of the signed template has at least q/s nonzero entries. For completeness, the dimension of the span of its translates equals the Fourier support by semisimplicity; translations giving a basis must cover every site by their joint supports, so there are at least q/s of them. The input has support ≤s, remains nonzero in any characteristic because it has unit coefficients, and its transform at the trivial character vanishes. At least one retained a consequently detects each nontrivial frequency. All solutions are constants. Thus the integral augmentation part is a finite p-group: it is finitely generated and has no rational free rank or cyclic constituents at any other prime.

In characteristic p, write τ_j=Σ_tρ_t t^j for the template coefficients ρ. Besides τ₀=0 and τ_r=0 for 1≤r≤h, this specific template has τ_ℓ and every τ_(1+p^j) (1≤j<n) nonzero. The same holds for Frobenius conjugates. If a purported solution has a polynomial term outside the admitted set {0}∪{r p^j:1≤r≤h,0≤j<n}, subtract all admitted terms and let d be the largest residual degree. Its p-shadow contains e either of the form ℓ p^i or p^i+p^j (i≠j), with τ_e≠0 and e≤(ℓ/p)q. For every retained a the polynomial in x given by Σ_tρ_t f(x+a t) vanishes at all q points, and has degree ≤q−1. Its coefficient of x^(d−e), regarded as a polynomial in a, has degree e with nonzero leading coefficient c_d binom(d,e)τ_e. It vanishes at a=0 and throughout D. This is impossible since 1+|D|>q−q/s≥(ℓ/p)q, using p≥ℓ+1, s=2ℓ. Thus all characteristic-p solutions are again exactly the h moment coordinates and their linearized combinations. The augmentation-ideal proof from the full-field theorem applies verbatim: I^(h+1)M⊂pE, pE=I(pE), and I acts nilpotently on finite p-primary E. This proves the claimed integral group for the remaining slopes.

## Turning average testing into pointwise correction

Set c=q/(q−1)≤2. For a fixed x let V_a(x)=Σ c_u f(x+a u). Sample independent uniform a,b∈K*. If all k shift-by-b equations at x+aU and all k shift-by-a equations at x+bU pass, the two central expansions commute and V_a(x)=V_b(x). For any fixed u≠0 the pair (x+a u,b) is uniform off one first-coordinate site and hence fails with probability at most cδ. Therefore, uniformly at every x,

    Pr_(a,b)[V_a(x)≠V_b(x)] ≤ η=2kcδ.

The most frequent value F(x) has probability at least 1−η since the coincidence probability is the sum of squared atom masses. Our assumptions give η≤1/(4s), so this value is unique. At every point where f≠F the rejection probability is at least 1−η. This proves the asserted distance bound.

For each slope a write δ_a for the failure fraction at that fixed slope. Retain D={a:δ_a≤1/(4kc)}. Markov gives fewer than q/s missing slopes since 4kcδ(q−1)≤q/(4s). For fixed a∈D and any x consider its s sites Z={x}∪(x+aU). Sample a uniform direction b. All s values F(z) equal V_b(z) with probability at least 1−sη. Each of the k shifted equations at x+b u in direction a fails with probability at most cδ_a. Thus with positive probability all central evaluations and all shifted equations hold, since sη+kcδ_a≤1/2. Their signed sum proves that F satisfies the original equation at x,a. The presentation for the retained slopes shows that F is a true full codeword.

For uniqueness, every nonzero difference of two codewords has relative support at least 1/s: a template through a prescribed nonzero site, with all other k roles outside its support, would force its value to vanish. If the support size is t, directions failing this avoidance number at most k(t−1); hence q−1≤k(t−1), in fact giving t≥1+(q−1)/k. Twice the displayed correction radius is smaller than this minimum distance, so no second codeword lies in that radius.

For h=3 the same proof can be applied to the smaller explicit circle template of the earlier four-moment calculation whenever its number s of support roles satisfies s≥p/(p−4) (ensuring 1−1/s≥4/p), with the actual k=s−1. The squarefree large-field conclusion above holds for all h under its stated threshold.

## Detecting modular carries in cubic-size integer models

Let f:K→ℤ be an injective integer B_h label set in an interval of length L. For a modulus m≥1 put g=gcd(p,m). Every full codeword valued in ℤ/mℤ is contained in one coset of its p-torsion subgroup, so its integer representatives form one class modulo m/g. If the affine test modulo m has rejection ≤δ₀=1/(16ks), the correction theorem places more than q/2 of the actual labels in such a class. Subtract a representative and divide those integers by m/g. They remain a B_h set, have span at most Lg/m and therefore satisfy

    (q/2)^h / h! ≤ 1 + h Lg/m.

For L≤Dq^h this bounds m/g by an h-dependent multiple of D, uniformly for q large. Every larger modulus necessarily registers nonzero disagreement in more than δ₀ of the chart's equal-sum relations. This detects genuine differences modulo m even if many integer discrepancies from a chosen lift are nonzero multiples of m.
