# Gap-three coefficient triples for MO 511399

Let a and x be positive integers. In each orientation, set Fᵢ=(a+i)x+1 for the offsets in question. Write k(F) for the unique positive squarefree part of F. The following classification is uniform in a and x.

| Coefficients in increasing order | Possible squarefree-part vectors when the product is square |
| --- | --- |
| a, a+1, a+3 | (1,1,1), (3,1,3), (1,2,2), (3,2,6) |
| a, a+2, a+3 | (1,1,1), (3,1,3), (2,2,1), (6,2,3) |

Every listed vector has square product. Conversely, an odd valuation in one factor must also occur in one other factor, since a square product has even valuation. The identity gcd(Fᵢ,x)=1 gives gcd(Fᵢ,Fⱼ) ∣ |j−i|. In particular, adjacent factors are coprime and no prime divides all three. Only 2 can pair across the gap 2, and only 3 can pair across the gap 3. Each parity choice gives exactly the displayed vector.

## The branch with three nonsquare factors

Write the factors as (3u²,2v²,6w²) in the first orientation or (6w²,2v²,3u²) in the reflected orientation. The identity 3F₁=2F₀+F₃ in the first orientation and 3F₂=F₀+2F₃ in the second give v²=u²+w². The input is x=2w²−u² in the first and x=u²−2w² in the second. The adjacent factors 3u² and 2v² are coprime, so gcd(u,v)=1, u is odd, and the Pythagorean triple is primitive. Hence v is odd, 4 divides w, and exactly one of u,w is divisible by 3.

The necessary residue classes are (a,x)=(22,23) modulo 24 for the first orientation and (23,1) modulo 24 for the reflected one. These are also the complete local possibilities modulo 24. Indeed the square residues modulo 24 are 0, 1, 4, 9, 12 and 16. Substituting into the three equations gives precisely those pairs. Moreover, 96 divides (a+3)x+1 in the first orientation and ax+1 in the reflected orientation, since the corresponding factor is 6w² with 4 dividing w.

Every prime divisor p of x satisfies p≡1 or −1 modulo 24. The equations make 2, 3 and 6 quadratic residues modulo p because each factor is 1 modulo p. In particular p is coprime to 6. Quadratic reciprocity now gives p≡±1 modulo 8 and p≡±1 modulo 12, whose common possibilities are ±1 modulo 24. More generally, if an odd prime divides one of the three coefficients, the squarefree part assigned to its factor must be a nonzero quadratic residue at that prime.

For example, the complete local possibilities modulo 5, given as coefficient residue followed by admissible input residues, are 1→{1,2}, 2→{2,3}, 3→{3,4} in the first orientation and 0→{2,3}, 1→{3,4}, 4→{1,2} in the reflected orientation. This follows by testing the three square residues 0, 1 and 4. An excluded class rules out this branch for every positive input at that coefficient.

## Exact primitive parametrization

Take coprime positive integers m>n of opposite parity. Put u=m²−n², w=2mn, v=m²+n² and D=8m²n²−(m²−n²)². Every three-nonsquare witness yields such a pair by the primitive Pythagorean parametrization. Conversely, the following conditions recover exactly these witnesses.

- If D>0, let x=D. Require x ∣ 3u²−1 and put a=(3u²−1)/x, requiring a>0. The three factors are then 3u², 2v² and 6w².
- If D<0, let x=−D. Require x ∣ 6w²−1 and put a=(6w²−1)/x, requiring a>0. The three factors are then 6w², 2v² and 3u².

For fixed a the first condition is equivalent, with these sign and primitivity conditions, to the binary quartic equation
$$
 (a+3)(m^4+n^4)-(10a+6)m^2n^2=1 .
$$
The reflected equation is
$$
 -a(m^4+n^4)+(10a+24)m^2n^2=1 .
$$
Reduction modulo m² and n² implies that a+3 in the first orientation, or −a in the second, is an invertible fourth power modulo both m² and n². For example the first equation gives (a+3)n⁴≡1 modulo m², and n is invertible modulo m². These equations reduce the search for this branch to primitive solutions of a specified quartic. Global existence for this branch and the six-input catalog question remain open in this analysis.

## Lean verification scope

The companion LocalConditions.lean proves the Pythagorean equation and signed input identity in each orientation, the modulo 24 restrictions and divisibility by 96 from the three specified factor equations. It also proves that the three factor equations are equivalent, in each orientation, to the displayed quartic equation after substitution of the Pythagorean parameters and the signed input identity. Its private modulo 24 lemmas verify both directions of each finite residue table by Lean kernel evaluation. The squarefree-part classification, parametrization, reciprocity and modulo 5 argument above are written mathematical proofs.
