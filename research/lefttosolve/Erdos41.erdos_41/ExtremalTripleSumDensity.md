# An upper bound for the proportion of represented triple sums

Let F₃(N) be the largest size of a B₃ subset of [0,N], and let B=limsup F₃(N)/N^(1/3). Let C₃ be the limsup, as N→∞, of the maximum of |3A∩[0,N]|/N over all B₃ sets A. The maximizing sets may change with N.

    C₃ < B³ Γ(4/3)³/6.                                                 (1)

A concrete version using Ben Green's published B³≤7/2 bound is

    C₃ ≤ (7/12)Γ(4/3)³
          − [7 Γ(4/3)² / (18 Γ(5/3))]
            · [ (1/9)³ − (1/9−1/440)³ ] / 440
        ≈ 0.4153758188536654.                                          (2)

For comparison, the direct envelope using the same vertex constant gives about 0.4153758832350921. In particular every sufficiently large interval [0,N] has a positive proportion of missing triple labels, uniformly over all B₃ rows. That qualitative conclusion already follows from Green's cardinality bound alone. The ratio in (1), the signed-strip strictness and its explicit deficit in (2) describe the additional constraint here. No optimality for the decimal constant is asserted. Green's original result is [The number of squares and B_h[g] sets, Acta Arithmetica 100 (2001), 365–390, DOI 10.4064/aa100-4-6](https://doi.org/10.4064/aa100-4-6).

The later [smooth signed test](SmoothTripleDensityDeficit.md) replaces the grid loss in (2) by a deficit exceeding 1/110000, giving the stronger upper bound 0.415367.

## Strict comparison with the vertex envelope

For a maximizing sequence pass to a vague limit μ of N^(−1/3)Σ_(a∈A)δ_(a/N). It has no atoms, and F(x)=μ([0,x])≤B x^(1/3) for all x>0, by the definition of the finite extremal constant and compact-window convergence. All such limits satisfy the common signed capacity

    μ^⊗3{x+y−z∈I} ≤ 2|I|                                               (3)

for all finite intervals, with closed intervals obtained by enlarging them by arbitrarily small amounts. These statements and their preservation under scaling are proved in [AllOrderCountOscillations.md](AllOrderCountOscillations.md). The limit of the actual distinct triple count divided by N is μ^{*3}([0,1])/6: only O(N^(2/3)) ordered triples in the bounded window repeat a summand.

Write λ for the measure with cumulative Bx^(1/3). Since μ's cumulative is dominated by λ's, replacing any summand μ in a convolution with λ can only increase the cumulative of the convolution. This follows by fixing all other nonnegative coordinates and comparing the two cumulative functions at the remaining cutoff. For any h≥2 let a=(h−1)/3. The (h−1)-fold convolution of λ has cumulative Lx^a with L=B^(h−1)Γ(4/3)^(h−1)/Γ(1+a), by the beta integral. Writing D(x)=Bx^(1/3)−F(x)≥0, replace h−1 factors and integrate the last one to get

    λ^{*h}([0,1])−μ^{*h}([0,1])
      ≥ La ∫₀¹ D(x)(1−x)^(a−1) dx.                                    (4)

Indeed (1−t)^a=∫_t¹ a(1−x)^(a−1)dx, giving (4) directly by Tonelli. Vanishing of the right side forces D=0 on (0,1) by continuity. Zoom μ toward zero to obtain the homogeneous measure λ globally. This is impossible for B>0 because the signed triples of λ assign infinite mass to (−1,1); the explicit disjoint-block proof is in AllOrderCountOscillations.md. The finite extremal constant is positive, for example from the classical cubic Bose–Chowla sets of size q in a cyclic group of order q³−1, lifted to integer representatives. Thus the limsup for ordered h-tuples is strictly less than B^h Γ(4/3)^h/Γ(1+h/3) for every h≥2. At h=3 this proves (1).

## A rational certificate for an explicit gap

For (2) use the fixed valid vertex envelope B₀=(7/2)^(1/3) in place of B. Normalize ν=μ/B₀, so ν([0,x])≤x^(1/3), and its signed budget on [−s,0] is at most 4s/7. Write D₀(x)=x^(1/3)−ν([0,x]). There is some x∈[(1/9)³,1] with D₀(x)>1/220.

To see this choose s=18/9³=2/81 and the seven intervals I_i=(((i−1)/9)³,(i/9)³], 1≤i≤7. If the asserted deficit fails throughout the indicated range, each interval has ν-mass at least 1/9−1/220=211/1980. For x∈I_i and y∈I_j consider z∈(x+y,x+y+s]. The upper endpoint is at least s>(1/9)³ and at most (2·7³+18)/9³<1. Because t↦(t+s)^(1/3)−t^(1/3) is decreasing, the conditional z mass is at least

    [ (i³+j³+18)^(1/3)−(i³+j³)^(1/3) ]/9 − 1/220.

Use the integer floors of 1000 times both cube roots. For the 49 ordered pairs the upper-root floor minus the lower-root floor minus one is always ≥75, and the 49 differences sum to 13257. Thus all the lower estimates are positive. Integrating first in z and then over the disjoint products I_i×I_j gives

    ν^⊗3{x+y−z∈[−s,0]}
      ≥ (211/1980)² (13257/9000−49/220)
      > 8/567 = 4s/7.

This is the contradiction to (3). The [finite grid data](finite-packing/TripleDensityGrid.lean) check each floor by cubing adjacent integers and the final inequality by exact cross multiplication.

At a point x of the established deficit we have x^(1/3)≥1/9. For every y between (x^(1/3)−1/440)³ and x, monotonicity of the vertex cumulative implies D₀(y)>1/440. The length of this interval is at least (1/9)³−(1/9−1/440)³. Now apply (4) with h=3, a=2/3 and (1−x)^(−1/3)≥1. Divide the ordered count by six and substitute B₀³=7/2; this gives exactly (2). The explicit improvement over the vertex-only envelope is approximately 6.44·10^(−8). This asymptotic finite-set estimate is independent of whether any one infinite B₃ set maintains critical cubic growth at every scale.
