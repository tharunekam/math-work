# Classification of algebraic integer zeros at every even level

For the *original* marked growth polynomial Pₙ, the complete list of algebraic integer roots at even levels is as follows.

| n | Algebraic integer roots and multiplicities |
|---|---|
| 2 | −1 and the two primitive cube roots, all simple |
| 4 or 8 | −1 with multiplicity two |
| Every other even n≥4 | −1, simple |

At **every odd n≥3**, every algebraic integer root is among −1, i, −i. The assertion allows all three to be absent; if i occurs, its conjugate occurs and −1 cannot. In particular no noncyclotomic algebraic integer can be a root of any original signed polynomial for n≥2. The argument also determines which original sphere sizes are odd. This is a result for the polynomial in the MathOverflow question, independent of unimodality.

## Central pairs and an exact parity polynomial

Write S for the standard rotation and T for the upper translation. For n≥3 the antipodal involution g↔−g has no fixed vertex and the powers of T are disjoint from their negatives. Any word containing S or S⁻¹ can have its endpoint negated without altering its length, by interchanging just that occurrence of S and S⁻¹. Hence when the two distances in a central pair differ, the shorter endpoint must be T^k and its shortest spelling consists entirely of translations. Its length is min(k,n−k), where 0≤k<n. The other length is at most two greater by adjoining S². The map g↦g⁻¹ preserves distance, pairing any such exceptional exponent k with −k. Every balanced central pair cancels modulo 2 in P. Exceptional pairs at k and −k cancel each other too unless k=−k modulo n.

At k=0 the two distances are 0 and 2. For odd n this proves Pₙ(z)≡1+z² in 𝔽₂[z] for every n≥3. For even n the graph is bipartite, since reduction to SL₂(𝔽₂) permutes its three nonzero column vectors, and both S and T act by transpositions. Thus an unbalanced central pair has exactly gap two. Put k=n/2 and u=1 if T^k,−T^k have unequal distances, u=0 otherwise. For every even n≥4 the exact identity is

    Pₙ(z) ≡ (1+z²)(1+u z^k) mod 2.

## A derivative modulo four

The bipartition has equally many vertices in each part by right multiplication by a generator. This gives Pₙ(−1)=0. In Pₙ'(−1), every vertex at odd distance contributes its distance and every vertex at even distance contributes the negative of its distance. A balanced central pair at odd distance contributes 2 mod 4, and one at even distance contributes 0. An unbalanced pair toggles the corresponding contribution by 2, irrespective of its distance parity. There are |Gₙ|/4 odd central pairs and |Gₙ| is divisible by 8 for every even n≥4. For example use |Gₙ|=n³∏_{p|n}(1−p⁻²): for 4|n the power-of-two part already contributes 8, and if n is twice an odd integer greater than one then one odd prime factor contributes p²−1. Only k=0 and k=n/2 can contribute singly to the parity of the number of unbalanced pairs. Consequently

    Pₙ'(−1) ≡ 2(1+u) mod 4.

In particular u=0 gives a simple root. To establish the claimed exact range we next give actual word witnesses or a direct construction, without a non-effective diameter cutoff.

## The antipodal translation is balanced for every even n≥54

A word of length at most k=n/2 to either T^k or −T^k that contains a rotation proves balance. Its sign flip reaches the other sign in the same length. If there is any shorter word, it must also contain a rotation since purely translational words can neither reach −T^k nor reach T^k in fewer than k letters. Flipping that shorter word as well gives the distance equality.

For 54≤n<1200 the accompanying finite transcript exhibits such a word at every even level. Twelve rows store an explicit word to −T^k; the other rows use the conjugating matrix construction below. The replay multiplies the actual matrices using exact arithmetic and checks every length and occurrence of a rotation.

For n≥1200 let p be the smallest prime ≥11 not dividing n. Then p²≤n/4. Indeed this is immediate for p≤17. For p=19, the product of the preceding listed primes 11·13·17 is greater than 4·19². If the product before p is at least 4p², multiplying it by p yields at least four times the square of the next prime, since that prime is at most 2p by Bertrand's postulate and p≥19. All preceding primes divide n.

There is a word h with upper triangular reduction modulo n and top-left entry ±p, of length at most n/p+3p+2. To construct it, start with the primitive column (p,n); on (a,b) choose the nearest integer q to a/b and apply S T^(−q), obtaining (−b,a−qb). Repeat until b=0. Its inverse product in chronological order of these Euclidean steps is the word with blocks T^q S⁻¹ and has first column ±(p,n). The first block has cost 1 and the second at most n/p+1.5. From then on |a|≥2|b|, starting with |a|+|b|≤3p/2. A remaining step of cost |q|+1 costs at most twice the drop |a|−|a−qb| of that potential. For |b|=1 this follows from exact division; for |b|≥2 use |q|≤|a|/2+1/2 and |a−qb|≤|a|/4. The final potential is one. This proves the bound.

For x nearest to k/p² put r=k−p²x. Upper triangular conjugation gives h Tˣ h⁻¹ Tʳ=T^k modulo n. Its length is at most

    2n/p+6p+4 + n/(2p²)+1/2+p²/2
      ≤ (2/11+1/242+1/8)n + 3√n + 4.5 < n/2   (n≥1200).

It contains rotations and the length inequality is strict.

## Algebraic-integer classification

If P has an algebraic integer zero, its monic integral minimal polynomial divides P in ℤ[z] and retains its degree modulo two. A simple root −1 for n even ≥54 leaves Q=P/(1+z) with reduction z+1. Every monic irreducible factor of Q would therefore be linear. Its integer root must divide P(0)=1; positivity excludes +1 and simplicity excludes a further −1. This proves the all-even claim in the infinite range. For the remaining 26 even levels the accompanying Python program exhausts SL₂(ℤ/n) by BFS, verifies the group order, and factors each actual integral polynomial over ℤ, checking its monic factors and their multiplicities. This gives exactly the three cases in the table.

For odd n, the parity identity forces a monic irreducible factor to have degree ≤2. A quadratic must be z²+Bz+C with B even and C=±1. A positive real root is impossible, excluding C=−1 and B≤−2 when C=1. If B≥4 then one root lies in [−(2−√3),0), an interval in which there are no original roots. Indeed g₁=4 and g₂≥9 for n≥3: at n=3,4 the initial values are 9 and 10; for n≥5 the integral length-two matrices have entries in [−2,2] and their distinct reductions persist. Every finite geodesic lifts to an integral geodesic, so all finite g_j are bounded by their integral signed counterparts. The integral odd coefficients from degree three are 20,52,136,… with two-step recurrence u_{i+2}=3u_{i+1}−u_i. Thus for 0≤x≤2−√3 the negative tail starting in degree three is at most x³(20−8x²)/(1−3x²+x⁴)<0.474. The first three terms give at least 1−4x+9x²≥5/9. Positivity follows. The remaining irreducible quadratic is z²+1; a linear integral root can only be −1. The degree-two bound on their combined monic product gives the claimed mutual exclusion.

The sign-flip for the registered word predicate was separately checked by Lean in CentralSign.lean. The broader classification above is a mathematical proof with an executable finite certificate. It is not yet a kernel proof of the entire classification or of unimodality.
