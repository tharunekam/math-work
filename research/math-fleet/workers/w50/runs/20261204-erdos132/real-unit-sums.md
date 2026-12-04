# Superlinearly many rare distances from positive-density sums of real multiplicative units

Fix a positive density α, a bound r on torsion-free rank, and a positive integer t. In an n-site planar set A, suppose at least αn sites B lie in a translate of

    {c₁u₁+⋯+c_tu_t : u_i ∈ Γ},

where c_i are complex and Γ is a subgroup of the nonzero real numbers of rank at most r. The coefficients, group, and translate may all vary with n. Then the number J of distinct distances and the number R of distances with at most n unordered pairs satisfy

    J/n → ∞,    R/n → ∞.

This includes polynomial or Laurent-polynomial images of boundedly many parameters from such a group with boundedly many monomials: each monomial is itself a group element. It includes arbitrary real affine changes of a Cartesian product of two sets in the real group. It concerns real multiplicative parameters; complex coefficients allow arbitrary planar directions.

## Uniformly few directions at one length

For any fixed number of terms k and any complex coefficients a_i, the values z=Σa_i u_i at a prescribed positive modulus d, with u_i∈Γ, form a set of cardinality bounded only by k and r. We count complex outputs, allowing multiple representations of any output.

Fix the signs of u_i, absorbing them into a_i. The positive absolute values belong to a subgroup of the positive reals of rank at most r. The relation |Σa_i v_i|²−d²=0 is a sum of at most k(k+1)/2+1 real monomials; combine like terms and remove zero coefficients. Its constant term is −d². For any solution partition its nonzero terms into blocks that sum to zero with no smaller nonempty vanishing subsum. The number of possible partitions is bounded in terms of k. In each block divide by one reference term. The other monomial-to-reference ratios then solve a nondegenerate linear unit equation with nonzero constant right-hand side. Evertse–Schlickewei–Schmidt bounds the ratio tuples uniformly, using the product group of at most k(k+1)/2+1 copies of the positive multiplicative group. There are consequently only O_(k,r)(1) combined choices of partitions, ratios and signs.

For each choice, all the prescribed monomial ratios become affine linear equations in the real variables log(v_i). Discard choices having no solution. On the whole real affine solution space the original norm relation holds, because the zero sums in each block are preserved identically. The complex-valued function f=Σa_i exp(log(v_i)) is therefore bounded there. Its restriction is a finite sum of exponentials of real linear functionals with constant complex coefficients, after choosing coordinates on the subspace. Such a bounded function is constant: combine terms with identical functionals and choose a direction separating all remaining functionals, including zero. On the line in this direction any surviving positive exponent would give exponential growth at +∞, and any negative exponent at −∞. Each affine space therefore supplies just one complex value. This proves the bound.

## A linear distance palette would force a long arithmetic progression

Let m=|B|≥αn. Translation has no effect on differences. Every displacement in B−B is a sum of 2t unit terms with fixed complex coefficients. By the preceding bound only O_(r,t)(1) different displacements can have any given positive modulus. If J/n stayed bounded along some subsequence, then |B−B|≤1+O_(r,t)(J)=O(m) there. The implied constant is fixed on that subsequence. The Plünnecke–Ruzsa inequality gives |B+B|=O(m), and Green–Ruzsa puts B in a proper additive progression of bounded rank and size O(m). The ambient additive group ℂ has no nontrivial finite subgroup.

The integer box defining the proper progression has density bounded below in its preimage of B. Its longest side tends to infinity because its rank is bounded and m tends to infinity. Partition the box into fibers along that side. At least one fiber has the same positive density lower bound; it contains a nonconstant arithmetic progression of any prescribed fixed length for sufficiently large m by Szemerédi's theorem. Properness carries it to a nonconstant progression in B and hence in its untranslated unit-sum set.

Hajdu's Theorem 1 gives a uniform upper bound depending only on r and t for the length of a nonconstant arithmetic progression in this set. His coefficient field may be ℂ and there is just one coefficient tuple. Taking a longer progression yields the contradiction. Finally at most n(n−1)/(2(n+1)) realized lengths can be frequent, so the same superlinear conclusion holds for R.

## Published inputs and verification

* Evertse–Schlickewei–Schmidt, *Linear equations in variables which lie in a multiplicative group*, Theorem 1.1. https://doi.org/10.2307/3062133
* Green–Ruzsa, *Freiman's theorem in an arbitrary abelian group*, Theorem 1.1. https://doi.org/10.1112/jlms/jdl021
* Hajdu, *Arithmetic progressions in linear combinations of S-units*, Theorem 1. https://math.unideb.hu/sites/default/files/inline-files/segysegaprev.pdf
* Szemerédi, *On sets of integers containing no k elements in arithmetic progression*, Acta Arithmetica 27 (1975).

This is a conventional argument. It has no Lean certificate in this packet and makes no historical priority claim.
