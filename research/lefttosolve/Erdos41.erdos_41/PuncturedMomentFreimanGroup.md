# Erasing parameters preserves the full integral moment-curve group

Suppose a finite field K has q elements, a nonzero integer relation template ρ:K→ℤ has total coefficient zero, and at least one coefficient has magnitude one. Translate its parameter to zero and reverse all signs if necessary. Write its equation as

    f(x) = Σ_(u∈U) c_u f(x+a u),    a∈K*,    |U|=k,    0∉U.

The coefficients c_u are integers with sum one. For S⊂K with r missing points assume (2k²+k)r<q−1. For every abelian target A, restriction is a bijection between full solutions K→A and partial assignments S→A satisfying every affine copy of this equation supported inside S. The resulting map of integral abelian presentation groups from S into K is an isomorphism. In particular the surviving copies alone impose all integral relations. No divisibility of the target is used.

## Commuting evaluations fill each erased site

For any x∈K call a direction a∈K* available when x+aU lies in S. At most kr directions fail, by the union bound and u≠0. Define a prospective value in direction a by F_a(x)=Σ_u c_u f(x+a u). If a and b are available and x+aU+bU⊂S, the partial equations at each x+a u and x+b v show

    F_a(x) = Σ_(u,v) c_u c_v f(x+a u+b v) = F_b(x).

For any two available a,b, choose d such that x+dU, x+aU+dU and x+bU+dU all lie in S. Each missing site excludes at most k+2k² possible d from K*, since in each affine expression the coefficient of d lies in U. Our hypothesis supplies d; the preceding identity through d gives F_a(x)=F_b(x). Write F(x) for their common value. It equals f(x) for x∈S by the partial equation at x. Every full extension must have these values because the available directions exist.

For the existence direction take an arbitrary untranslated equation at x,a and let Z={x}∪(x+aU). Choose b∈K* such that z+bU⊂S simultaneously for every z∈Z, possible since |Z|kr≤(k+1)kr<q−1. Replace every F(z) with its evaluation in direction b. For each u∈U the original affine equation shifted by bu is fully supported in S. Adding these equations with coefficients c_u proves the equation on the arbitrary configuration Z. Thus F is a full solution. The explicit formula with integral coefficients also constructs inverse homomorphisms of the two presentation groups: apply it to the tautological generators of the partial presentation and use uniqueness on the full presentation.

## Consequences for moment curves

Let h≥2, ℓ=h+1, char K=p>ℓ and q>64(ℓ!)². The single balanced ℓ-set pair from [the full-field group theorem](UniformMomentFreimanGroup.md) has 2ℓ distinct roles, all with unit coefficients. For k=2ℓ−1 and (2k²+k)r<q−1 the universal integral Freiman-ℓ group of Γ_h(S) is canonically ℤ⊕(K,+)^h by e_x↦(1,x,…,x^h). Indeed the group defined by the surviving copies of the selected template is already the full group above, and every further balanced relation vanishes there. In particular every Freiman-ℓ partial function into any abelian group extends uniquely to the full chart. It is a constant plus a homomorphism of its h additive moment coordinates. For torsion-free targets it is constant. The characteristic-p classification includes every linearized polynomial in the moment coordinates.

At h=3 one may also use the specific circle template of [the four-sum result](MomentFreimanFourGroup.md). Its presentation over every finite field of characteristic >3 has the correct scalar functions from the single full-field affine orbit. The augmentation-ideal argument of the general field proof then gives exponent p from q-torsion, so the additional prime-field line orbit there is unnecessary. A unit coefficient site is always available in its seed {1,−1,0,0} versus {a,−a,b,−b}, since a,b are nonzero and are not ±1. The exceptional F₅ pattern has four unit coefficients too. There are at most k=6 noncentral roles, giving the sufficient deletion bound 78r<q−1 at every size. The separate real stability bound tolerates the larger r<q/33 when only real assignments matter.
