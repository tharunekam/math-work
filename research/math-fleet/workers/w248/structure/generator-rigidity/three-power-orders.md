# A fixed discrepancy at radius ten for every modulus 3ᵉ, e ≥ 3

At every level n=3ᵉ≥27 there are generators A,B of the full SL₂(Z/n) satisfying A²=(AB)³=−I, with orders 4, n and 6 for A, B and AB respectively. The corresponding projective orders are 2, n and 3. For the registered generators the sphere of radius ten has 576 matrices, while these generators have exactly 566. All nine earlier positive-radius spheres agree. Thus the squarefree generator-order rigidity theorem in the adjacent note cannot extend to prime powers in general. This concerns the choice of the generating pair. The ten-term discrepancy does not assert a valley in the registered histogram, or even in the altered one.

## Trace and lifting

Keep A=S₀=[[0,−1],[1,0]]. Set B(c)=[[1,c+1],[c,c²+c+1]]. It has determinant one, trace t=c²+c+2 and tr(AB)=1. Cayley–Hamilton gives (AB)³=−I. The entry (AB)₂₁=1 excludes a scalar AB, so AB has order six at these odd levels.

For K=[A,B⁴]=AB⁴A⁻¹B⁻⁴, the polynomial for the trace is

    tr(K) = Q(t) = 2 + (t²−3)(t³−2t)².

Indeed det(XY−YX)=det(([X,Y]−I)YX)=2−tr([X,Y]) for two determinant-one matrices. Cayley–Hamilton gives B⁴=(t³−2t)B−(t²−1)I. For our pair, −det(AB−BA)=(2c+1)²+(c²+c)²=t²−3. The formula follows by scaling this commutator difference before taking the determinant.

Write F(c)=Q(c²+c+2). One has F(5)=1092012199938 divisible by 81 and F′(5)=3008177889024 ≡3 mod 9. For each e≥3 there exists c≡5 mod 27 such that F(c)≡0 mod 3ᵉ. Start at e=3 and e=4 with c=5. At the step e→e+1, e≥4, try c+j·3^(e−1) for j=0,1,2. The quadratic-and-higher terms of the Taylor expansion are divisible by 3^(e+1), and the linear term divided by 3ᵉ has coefficient F′(c)/3 invertible modulo three. Exactly one j works. Every step preserves c≡5 mod 27. The lifts converge 3-adically, though the result at an individual level needs only the finite induction.

Now tr(K)=0 modulo 3ᵉ gives K²=−I. For the standard pair B=T₀, t=2, the analogous K has trace 18. In particular K²≠−I already modulo 27, since K²+I=18K and K is invertible.

## The pairs generate the whole group and have the prescribed orders

At modulus nine all our B(c) equal [[1,6],[5,4]]. Direct multiplication gives A B⁴ A⁻¹ B⁻³=T₀ and B³=[[1,0],[3,1]] modulo nine. Therefore A,B generate SL₂(Z/9), since the standard pair generates: over this local ring an invertible matrix has a unit in its first column, and the upper and lower elementary transvections together with S perform row elimination. To handle a diagonal unit after elimination, E₁₂(u)E₂₁(−u⁻¹)E₁₂(u)=[[0,u],[−u⁻¹,0]]; multiplying by the same expression at −1 gives diag(u,u⁻¹).

For r≥2 the kernel of reduction from level 3^(r+1) to level 3ʳ consists of all I+3ʳX with tr(X)=0 mod 3. Suppose generation holds modulo 3ʳ. Given any such traceless X, lift I+3^(r−1)X modulo 3ʳ to an element h in the generated group at level 3^(r+1). It satisfies h=I+3^(r−1)Y with Y≡X mod 3. The binomial formula gives h³=I+3ʳX modulo 3^(r+1), including the first step r=2. The group therefore contains the whole kernel, proving generation by induction.

B modulo three has order three, and B³−I is divisible by three but not nine. For r≥1 and Y nonzero modulo three, (I+3ʳY)³≡I+3^(r+1)Y mod 3^(r+2). Hence B has order exactly 3ᵉ. Projecting by ±I preserves this odd order.

## Ten forced pairs, with an independent lower bound from level 27

In the following literal strings, S,T stand for A,B, and s,t for their inverses. Set

    W = STTTTsttttsTTTTstttt.

Since A⁻¹=−A, W is −K². It is the identity in each altered group. In the standard group modulo 27 its value is [[10,18],[18,19]]. Cyclically rotate the twenty-letter W in each of its twenty positions and cut the result at the midpoint. If the initial half is x and the inverse of the second half is y, the altered elements x and y coincide. One may also toggle the case of the first S-type letter in each half. This multiplies both elements by −I, preserving the equality at the same length.

The accompanying replay enumerates length at most ten in three ordinary matrix groups directly: SL₂(Z), the registered group modulo 27, and the altered group modulo 27. It multiplies the four literal matrices and identifies states by their full four entries. It verifies the following data using only exact small integers.

| radii | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Integral and registered at 27 | 1 | 4 | 11 | 20 | 32 | 52 | 84 | 136 | 220 | 356 | 576 |
| Altered at 27 | 1 | 4 | 11 | 20 | 32 | 52 | 84 | 136 | 220 | 356 | 566 |

The rotated half-words and their sign changes yield ten distinct unordered pairs involving twenty distinct registered elements, all at radius exactly ten. The replay prints their exact words and four entries. The integral registered ball of radius ten has 1,492 elements and projects bijectively onto the registered ball at 27, so every registered level divisible by 27 has the same ball and all its shells through ten.

For the altered upper bound, the standard presentation of SL₂(Z) with S⁴=I and (ST)³=S² gives a surjection of marked groups onto each altered group. One may also use the amalgamated presentation C₄ *_(C₂) C₆ with the same generators S and ST. Every altered radius-ten ball therefore has at most 1,492 elements, less at least the ten forced identifications of disjoint pairs. Its projection modulo 27 contains the entire altered radius-ten ball there, with 1,482 elements. Thus the upper and lower bounds agree. At radii through nine the same projection equals the full integral ball cardinality. Subtraction at ten gives 566 as claimed.

The replay is three-power-replay.mjs in this directory. The separate file three-power-replay.json records the ten pairs and example lifts through e=22. The two half-words giving the first pair are STTTTstttt and TTTTSttttS.
