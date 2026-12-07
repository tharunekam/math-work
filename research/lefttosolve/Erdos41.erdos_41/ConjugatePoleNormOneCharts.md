# Exact B_h criterion for conjugate-pole norm-one charts

Let q be odd and h≥2. Write U for the norm-one subgroup of the multiplicative group of the quadratic finite field extension. It is cyclic of order q+1. Choose h distinct conjugate pairs of poles as below. For a finite base-field parameter t use the vector in Uʰ with coordinates
```
zᵢ(t)=(t−αᵢ)/(t−αᵢ^q).
```
At t=∞ define all coordinates to be one. B_h means uniqueness of products of h sites with repetitions allowed, up to permutation. Discrete logarithms convert these to additive modular B_h sets, and flattening their least residues in radix greater than h(q+1) converts them to ordinary integer B_h sets in cubic span when h=3.

**Split involution.** Take τ(t)=−t, affine parameter t∈F_q, and q≥2h+1. Choose nonzero trace-zero poles αᵢ from h distinct conjugate pairs, so αᵢ^q=−αᵢ. A subset T gives B_h exactly when at most one of the following distinct multisets is available in T: a complete pair {t,−t}, t≠0, or the double {0,0} when 0∈T. The exact maximum size is (q+1)/2.

**Fixed-point-free involution.** Take τ(t)=n/t on the projective line, with τ(0)=∞ and τ(∞)=0, for a nonsquare n∈F_q. The norm-n elements in the quadratic extension form q+1 elements, all outside the base field. Choose any h conjugate pairs among them, for h≤(q+1)/2; then αᵢ^q=τ(αᵢ). A subset T⊂P¹(F_q) gives B_h exactly when it contains at most one complete two-point orbit of τ. The exact maximum is (q+3)/2. One may choose one arbitrary point from each orbit and add the partner in any one orbit. These choices simultaneously work for all h permitted by the selected pool of pole pairs when the corresponding number of coordinates is used.

## Proof

An involution sends a divisor of zᵢ to its negative, so the product of zᵢ(t) and zᵢ(τt) is constant in t. Direct substitution gives constant 1 in the split case and αᵢ/αᵢ^q in the fixed-point-free case. Thus two distinct available pairs already violate B₂, hence B_h by padding.

For sufficiency, represent an h-term parameter multiset by a degree-h binary form R(X,Y), with factor X−tY for a finite parameter and Y for ∞. The product of its ith coordinates is R(αᵢ,1)/R(αᵢ^q,1). Consider an alleged collision given by R,S and the projective involution matrix J. The binary form
```
H(Z)=R(Z)S(JZ)−S(Z)R(JZ)
```
has degree 2h and vanishes at every one of the 2h distinct poles: at the chosen first pole this follows from product equality and the proportionality of JZ to its conjugate, and the same equality reversed gives it at the partner. It also vanishes at each projective fixed point over the algebraic closure, since there JZ is a scalar multiple of Z and R,S have equal degree. At least one such point is outside the distinct pole pairs because these pairs are interchanged, and therefore H is identically zero.

The reduced rational function R/S after cancellation is invariant under τ. Every nonfixed root or pole comes with its τ-partner with the same multiplicity. In the fixed-point-free case there are no fixed parameters. In the affine split case, a zero or pole at zero has even order, because a rational function invariant under X↦−X has a Laurent leading term of even order in odd characteristic. Both original forms have all their roots in the allowed parameter set, and cancellation preserves equal total degree on the two sides. Therefore any nontrivial equality has disjoint nonempty residual multisets of available pairs on both sides. This requires at least two distinct pair types. This proves both criteria. Counting two-point orbits and the optional double zero gives both maxima.

This argument treats exact uniqueness for these specified charts. It does not rely on counting a generic number of solutions to a rational interpolation system. The single coordinate t↦zᵢ(t) is a nonconstant Möbius map and is injective, so parameter and site multisets correspond bijectively.
