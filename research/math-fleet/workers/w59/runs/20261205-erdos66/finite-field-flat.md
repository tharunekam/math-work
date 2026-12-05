# Uniform logarithmic ordered counts in a family of finite additive groups

Let K be a finite field of order t and characteristic at least 5. Let F be its odd-degree extension of size q, and let G=F² under addition. Write r_A(g) for the number of ordered pairs of elements of A summing to g. For q/t⁹ tending to infinity there exists A⊂G such that, simultaneously at every g,

    r_A(g) = m² + O(t^(3/2)),       m=(t−1)/2.

The implicit constant is absolute. Taking t through odd primes of characteristic at least 5 and the extension degree to be an odd integer nearest m²/(2 log t) gives m²/log |G|→1. The relative error then tends uniformly to zero.

## A family of parabolas

Write χ for the quadratic character of F, extended by χ(0)=0. Its restriction to K is the quadratic character of K since the extension degree is odd. For r∈K× let Pᵣ={(x,x²/r):x∈F}. Choose one representative of each antipodal pair {a,−a} in K× to form R, and set S=⋃ᵣ∈R Pᵣ. Distinct parabolas meet only at zero. Also S∩(−S)={0}, since a nonzero point and its opposite would require opposite parameters.

For a fixed g=(u,z), the number of pairs in Pᵣ×Pₛ summing to g equals

    1 + χ((r+s)z−u²) χ(rs).

Indeed, substituting y=u−x yields the quadratic (r+s)x²−2rux+r u²−rs z=0. Its leading coefficient is nonzero because R contains no opposite parameters. Its discriminant is 4rs((r+s)z−u²).

For h∈K× put C(h)=Σ_{r+s=h} χ(rs) 1_R(r)1_R(s), with nonzero r,s in K. Choose representatives by independent fair coins, one per antipodal pair. Off the diagonal the two inclusion decisions in a summand are independent. The diagonal r=s=h/2 contributes expectation 1/2 in place of 1/4. Hence

    E C(h) = (1−χ(−1))/4.

For the character sum used here, put x=r−h/2. From (x−y)(x+y)=(h/2)² one obtains exactly t−1 ordered pairs (x,y), since the first nonzero factor determines the second. Consequently Σ_x χ(x²−(h/2)²)=−1, giving Σ_r χ(r(h−r))=−χ(−1). Changing one representative affects at most four summands of C(h), each by at most one. The independent-coordinate variance bound gives Var C(h)=O(t), and therefore E|C(h)|=O(√t). Some R satisfies Σ_{h≠0}|C(h)|=O(t^(3/2)).

For that R, the count with parabola labels is m²+Σ_{h≠0}χ(hz−u²)C(h). The labeled indicator equals 1_S+(m−1)1_{0}. On a nonzero row, removing labels changes the ordered count by at most 2(m−1). Thus every nonzero row has r_S(g)=m²+O(t^(3/2)). At zero r_S(0)=1.

## Filling the origin

Let L=⌊(m²−1)/2⌋. Draw independent x₁,…,x_L uniformly from G excluding S∪(−S); the sampling domain has size q²−O(tq). Adjoin both signs of each xᵢ to S.

* For fixed g, each sampled antipodal pair has probability O(t/q) of having either element in g−S. Independence and a union bound over three distinct indices and q² rows give failure probability O(t⁹/q). On the complementary event at most two sampled pairs hit any translate g−S. Thus at most eight new ordered old–new representations occur on any row.
* The probability of a repetition up to sign is O(L²/q²). For the sums of two new elements, represent each by its signed coefficient vector in ℤᴸ. The zero vector corresponds to antipodal partners. A nonzero vector determines its unordered pair of signed terms. If two distinct such vectors have equal evaluated sum, a nonzero coefficient in their difference has magnitude at most four. This coefficient is invertible in F. Conditional on all other samples, at most one value of the remaining sample realizes the equality. The probability of any such coincidence is O(L⁴/q²), by the union bound over pairs of formal sums. On the complementary event each nonzero row has at most two new–new ordered representations.

All required events hold simultaneously with positive probability when q/t⁹ is sufficiently large. The excluded sampling domain prevents old–new representations of zero. With distinct antipodal pairs, the new count at zero is exactly 1+2L, within one of m². This gives the stated uniform estimate, including zero.

## The transfer to natural numbers

For large t the whole set cannot even admit an injective Freiman two-homomorphism into the integers. If a∈A has largest image f(a), only (a,a) can attain 2f(a), whereas r_A(2a)>1. Encoding the field coordinates as integer digits introduces carries and imposes additional inequalities on participating summands. The construction bounds an entire group row without specifying the distribution of its representations among the carry patterns. Those conditional counts, and compatibility of integer prefixes across scales, remain open in a transfer to Erdős 66.

An obstruction arises if one instead works over the nested rings of size q=pᵏ. A graph Γ={(x,rx+p g(x))}, with g 1-Lipschitz in the p-adic metric, has an ordered self-count of at least 1+(p−1)k on some row. At horizontal displacement h of valuation j, all q vertical differences lie in the same class modulo p^(j+1). Their squared counts therefore sum to at least qp^(j+1). Summing over the (p−1)q/p^(j+1) choices of h at each j<k and including h=0 gives difference energy at least [1+(p−1)k]q². Sum energy is identical and total ordered mass is q². For p→∞ the forced peak exceeds every fixed multiple of log q, obstructing a lift by these graphs.
