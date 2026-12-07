# The four-residue obstruction for cyclic phases

W50 checkpoint d03010f74d25a82d84815fd37c2013ef881aa773 proves that a one-rare configuration with phase specialization into the three nonzero elements of F₄ must contain an actual equilateral triangle. A nontorsion cyclic group enlarged by −1 cannot contain the resulting primitive third or sixth rotation.

Let P(X)=X^r Q(X+X⁻¹) and Q(T)=1+(T²−4)H(T) as in sign-and-degree.md. If Q(1) were even, reduction at a root ω of X²+X+1 in F₄ would annihilate P since ω+ω⁻¹=1. This gives the forbidden field specialization. Therefore Q(1) is odd and H(1) even. In the degree-four family H=a, so a is even. In particular Z[α,α⁻¹] then contains 1/2 because (α−α⁻¹)²=−1/a.

For monic degree eight, H(T)=T²+bT+c with b+c odd. Thus Q modulo two is either T⁴+T²+1=(T²+T+1)² or T⁴+T³+1. In the first case a root τ is a primitive cube root in F₄. No nonzero element of F₄ has additive inverse-trace z+z⁻¹ equal to τ (the possible values in F₄ are 0 and 1). Consequently z²+τz+1 has conjugate roots in F₁₆ with norm one to F₄; each has order five.

In the second case Q is irreducible over F₂: it has no linear root and is not divisible by T²+T+1. Its root τ has degree four. The reciprocal polynomial T⁴+T+1 has vanishing cubic coefficient, so the absolute trace of 1/τ in F₁₆ is zero. The characteristic-two Artin–Schreier criterion then solves z²+τz+1 inside F₁₆. Its roots have order fifteen: a nonzero element of order one or three has trace z+z⁻¹ in F₂; for order five the trace lies in F₄ by fourth-power Frobenius. These exhaust the proper divisors of fifteen. Thus every remaining monic degree-eight phase admits a specialization of order five or fifteen into F₁₆. The example X⁸+X⁶−3X⁴+X²+1 takes the order-five case.

The accompanying exact four-bit arithmetic checks both cases directly, including all four primitive order-five images and eight primitive order-fifteen images. Neither specialization, by itself, is asserted to exclude a physical configuration.
