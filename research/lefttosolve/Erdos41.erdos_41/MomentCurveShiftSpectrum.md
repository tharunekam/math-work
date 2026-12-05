# Complete pair-sum shift spectrum of the finite cubic moment curve

Let p>3 be prime and T(x)=(x,x²,x³) over Fₚ. Put S={T(u)+T(v): u,v∈Fₚ}, allowing u=v, and R(a,b,c)=|S∩((a,b,c)+S)|. Write χ for the quadratic character, χ(0)=0. The full spectrum has these cases:

- R(0,0,0)=p(p+1)/2. If c≠0, R(0,0,c)=0.
- For b≠0, R(0,b,c)=(p+1+χ(2b)+χ(−2b))/4, independently of c.
- For a≠0, put h=b/a, κ=h²+a²/3−4c/(3a), and X_κ={x∈Fₚ: x²−κ is a square, including zero}. Then R(a,b,c)=|X_κ∩(a+X_κ)|. The case κ=0 is precisely a true curve difference T(i)−T(j), with R=p. For κ≠0,
  
      (p−2−3√p)/4 ≤ R(a,b,c) ≤ (p+6+3√p)/4.

In particular every four-term correlation outside the curve differences has at most p/4+O(√p) records, uniformly over the shift. This describes a finite cube-scale model. Nested unrestricted integer B₃ sequences remain a separate problem.

## Exact calculation

The first two coordinates of a pair determine its unordered parameters. For a record with upper pair (u,v) and lower pair (w,z), set s=u+v, d=u−v and e=w−z. Then w+z=s−a. Write D=d² and E=e²; specifying a square D, including 0, determines exactly one unordered pair with sum s. The second and third coordinates give

    D−E=2b−2as+a²,
    4c=s³−(s−a)³+3sD−3(s−a)E.

When a≠0 these linear equations give

    D=(s−h−a)²−κ,        E=(s−h)²−κ.

Hence the square tests on D and E give exactly the stated intersection. If κ=0, the difference uses i=(h+a)/2 and j=(h−a)/2. Then i−j=a, i²−j²=b and i³−j³=a(3h²+a²)/4=c. Conversely those three difference equations imply κ=0.

For a=0 and b≠0, the third coordinate forces s=2c/(3b), and D−E=2b. The nonzero square pairs with this difference number (p−3−χ(2b)−χ(−2b))/4: the factorization (d−e)(d+e)=2b has p−1 solutions before excluding d=0 or e=0 and dividing remaining multiplicities by four. Restoring both zero-square possibilities gives the formula above. If a=b=0 the two pairs agree because their first two moments agree.

## Uniformity

For κ≠0 one has Σ_x χ(x²−κ)=−1 from (x−y)(x+y)=κ. The product

    P(x)=(x²−κ)((x−a)²−κ)

is not a scalar times a square for a≠0. Each factor has two distinct geometric roots. If every root of the product occurred with even multiplicity, this two-element root set would be invariant under translation by a, whose nontrivial orbits have length p. Weil's quadratic character estimate gives |Σ_x χ(P(x))|≤3√p, also when the factors have one common root. The indicator of a square including 0 is (1+χ(v)+1_(v=0))/2. Ignoring its zero correction in both factors gives the sum (p−2+Σχ(P))/4. Restoring the corrections adds at most 2 in total, since each of at most four factor roots contributes at most 1/2 per vanishing factor. This proves both bounds. See [Weil's character-sum bound, Theorem 3.7](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14).

## Consequences for actual positive integer lifts

Suppose F consists of integer lifts of distinct curve parameters, and for the chosen integer shift t every pair-sum record induces the same field shift (a,b,c). This holds for radix encodings of coordinate representatives of any invertible affine transform of the curve, whenever each digit has range of width ≤D and the radix is greater than 4D. Indeed, the difference of the possible balanced digit differences in two records has magnitude ≤4D in each coordinate. Uniqueness follows starting with the least digit, then reversing the affine linear part over Fₚ.

For nonzero t outside F−F, a true field difference cannot give any record. If the field shift is zero, the upper and lower parameter pairs coincide. If it is T(i)−T(j) with i≠j, a pair record gives equality of the triples formed by appending j and i to the upper and lower pairs respectively. Newton's identities through degree three force the triples to agree as multisets, so both pairs have a common member and are respectively {i,x} and {j,x}. The actual integer difference would be the difference of the two lifted vertices at i and j. Thus every off-difference integer shift has at most (p+6+3√p)/4 records. Each record injects into a field pair through its unordered upper parameters. For arbitrary subfamilies this bound is in terms of the ambient p.

The leading constant 1/4 is sharp for full integer lifts, simultaneously over every range 1≤|t|≤o(p). For example take R=16p+1 and encode f(x)=R²x+R[x³]_p+L_x for 0≤x<p, where [·]_p is the least nonnegative residue. Set L₀=0 and for 1≤x≤(p−1)/2 let L_x=[x²/2]_p and L_(p−x)=2p+[x²]_p−L_x. Translate by 1 if positive integers are desired. All three digits have width <3p, and a three-term equality recovers the first three field moments, proving B₃ by Newton. The diameter is O(p³). For 0<t<p a record forces equality of the first and third power sums and inequality of the second. Since u³+v³=(u+v)³−3uv(u+v), different pair products force both parameter sums to zero. Nonzero pairs are {x,−x}; their exact integer sites before translation are pR²+pR+2p+[x²]_p. The zero pair is isolated at zero. Thus the count is exactly the ordinary difference-t overlap of nonzero quadratic residues in [1,p−1]. Its cyclic version is (p−3−χ(t)−χ(−t))/4; passing to ordinary differences discards at most t−1 wraparound pairs. Negative shifts give the same count. Individual site differences of magnitudes 1,...,p−1 are absent by the separated higher digits.

For equal color classes of size m with 3m=p+o(p), the number of colored triple-pair records differing by an off-difference t and sharing a vertex is at most m times the pair-sum overlap. They cannot share two vertices, and their remaining color must agree. This yields at most (3/4+o(1))m², with the leading coefficient attained by the construction in [CriticalPaleyShiftProfile.md](CriticalPaleyShiftProfile.md). The critical finite family's simultaneous colored coefficient is therefore sharp inside this integer-lift class.

[verify_moment_curve_shift_spectrum.py](verify_moment_curve_shift_spectrum.py) checks all 82,115 field shifts over the nine primes from 5 to 31 against direct pair-sum enumeration.
