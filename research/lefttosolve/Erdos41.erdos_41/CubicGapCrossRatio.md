# Rational gap cross-correlations for cubic Bose–Chowla lines

Let K=F_Q with characteristic p, E=F_(Q³), and for θ∈E∖K use the cyclic Bose–Chowla chart C_θ=θ+K inside E^*. Its proper directed gap set in multiplicative notation is Δ_θ={a/b:a,b∈C_θ,a≠b}. It has Q(Q−1) elements. As θ varies, these sets give exactly Q+1 disjoint fibres which partition all E∖K. Their indices are the Q+1 roots τ of

    τ^(Q+1)−τ+1=0.

For any coprime positive r,s, write r₀,s₀ for their prime-to-p parts. Between two arbitrary cubic charts, the number of pairs z∈Δ_θ,w∈Δ_η with z^s=w^r is at most 8r₀s₀(Q+1) if r₀≠s₀. In the remaining case r and s are powers of p and all Q(Q−1) matches occur, or none occur, according as τ_θ^(1/r)=τ_η^(1/s) or not. In particular this controls proper modular four-site comparisons in the standard cubic and quartic chart families by the same bound. The claim here is within the cubic period Q³−1; the quartic statement in its own period is in *QuarticGapCrossRatio.md*.

## Identifying all cubic fibres

Put τ_θ=(θ−θ^(Q²))/(θ^Q−θ^(Q²)), the cross ratio of the three ordered conjugates and ∞ using the preceding note's convention. A proper gap z=(θ+a)/(θ+b) is obtained by a K-Möbius transformation taking ∞ to 1, so

    P_(τ_θ)(z,z^Q,z^(Q²),1)=0.

Its conjugates are distinct and different from 1. Conversely this equation on any z∈E∖K says there is a unique projective transformation carrying the three conjugates of θ to those of z and ∞ to 1. It descends to K by cyclically permuting the three conjugates and fixing the last point. The condition at ∞ makes the leading numerator and denominator coefficients equal and nonzero. Normalizing them gives z=(θ+a)/(θ+b) for a,b∈K and a≠b. This proves exact membership. Also τ_θ is unchanged exactly by the affine transformations θ↦uθ+b with u∈K^*, b∈K. All Q(Q−1) transformations give distinct values of the parameter θ within its affine orbit, and the (Q³−Q)/(Q(Q−1))=Q+1 orbits have distinct cross ratios by descent. Each Δ contains Q(Q−1) distinct directed gaps by the modular B₂ property, or directly by uniqueness of a Möbius map from its three conjugate values. Their union is therefore E∖K.

Cycling the three conjugates gives τ^Q=(τ−1)/τ. The Q+1 different indices already found exhaust the roots of the displayed polynomial. None equals 0 or 1. Powering an element of E by p^a powers its index by p^a, so it permutes the complete fibres with no partial overlaps.

## Proof for arbitrary rational scales

As in the quartic theorem, every pair satisfying z^s=w^r has a unique parameter t∈E^* with z=t^r,w=t^s. Use the usual affine 3-space over K underlying E and then its projective completion. Over an algebraic closure use the three conjugate coordinates x₁,x₂,x₃ and the homogenizing coordinate x₄. On x₄=1 the first membership equation is P_(τ_θ)(x₁^r,x₂^r,x₃^r,1)=0, likewise for η and s. Homogenizing gives exactly the two power-pullback equations proved irreducible after reduction in *QuarticGapCrossRatio.md*. When their separable degrees differ, the same Bézout and rational-plane incidence argument bounds the number of t by 8r₀s₀(Q+1). At Frobenius powers every resulting t and w stays non-base and their last coordinate 1 is fixed; the preceding membership test then proves the all-or-empty criterion.

## Which complete cubic fibres can be Frobenius invariant?

For fixed Q=p^m and s=p^e, the number is precisely the degree of the polynomial gcd of X^(Q+1)−X+1 and X^s−X, since both polynomials have simple roots. More explicitly, let g=gcd(m,e) and k=e/g. On F_(p^e) the automorphism σ(x)=x^Q has order k and fixed field F_(p^g). Its equation on an invariant fibre is σ(τ)=ψ(τ) for ψ(x)=(x−1)/x of projective order three. If 3∤k, iteration forces ψ(τ)=τ, so the invariant indices are exactly the roots of X²−X+1 in F_(p^g). If 3 divides k there are precisely p^g+1 invariant indices. For this latter count take a matrix for ψ and the semilinear operator M^(-1)σ on F_(p^e)^2. Its k-th power is scalar since ψ^k=1. That scalar is in the fixed field, so multiply the operator by a scalar of inverse norm to make its k-th power 1. Finite Galois descent then gives a basis of fixed vectors. In that basis its invariant projective points are exactly the p^g+1 projective points over the fixed field. None of 0,1,∞ solves σ(x)=ψ(x), since ψ cycles those three points, so they all give admissible finite τ.

This classification also explains the additional s=8 finite constructions: choose m coprime to three and take e=3, so the case 3|k supplies cubic invariant fibres even though no quartic fibre is invariant in characteristic two at this exponent.
