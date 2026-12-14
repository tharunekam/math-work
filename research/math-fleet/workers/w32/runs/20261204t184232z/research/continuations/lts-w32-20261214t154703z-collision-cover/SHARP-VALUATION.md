# Sharp Q³ valuation exponent with actual four-point circle fibers

For every nonempty finite product Q of distinct split primes, Q≥7, select centered singleton strips and choose a by CRT with split projections (0,−2) at each prime. Put alpha=(1,Q), beta=(2,Q). In Eisenstein multiplication, conjugation sends (x,y) to (x−y,−y). The four products alpha beta, alpha conjugate(beta), conjugate(alpha) beta, conjugate(alpha) conjugate(beta) are
  v0=(2−Q²,−Q²+3Q),
  v1=(Q²−Q+2,Q),
  v2=(Q²−2Q+2,−Q),
  v3=(2−3Q,Q²−3Q).
They are pairwise distinct for Q≥7, each congruent to (2,0) mod Q, and each has squared norm L=(Q²−Q+1)(Q²−2Q+4). Set B={a+v_i} and A={a,0,(Q,0),(0,Q)}. All targets have residue projections (2,0) at every selected prime, while a has (0,−2), and the three other pins are cores. Hence the colors are disjoint, balanced, and exactly four edges from a have the same nondividing L. All other 12 mixed edges are divisible by every selected prime.

The ordered triple determinants of v0,v1,v2,v3 for triples 012,013,023,123 are respectively
  −3Q³, 3(Q−3)Q³, 3(Q−3)Q³, −3Q³.
Thus for every selected p≥7 there are actual circle triangles with exact p-adic valuation 3 (not merely a lower bound). This proves the exponent Q³ cannot uniformly be replaced by Q⁴ for arbitrary nondividing circle fibers. The identities are obtained by expanding the listed integer coordinates.

The full mixed palette is primitive for every Q. Indeed let d be the gcd of all labels. Since d|L and L≡4 mod Q, gcd(d,Q)=1. For any b∈B, the labels from the three core pins are N(b),N(b−(Q,0)),N(b−(0,Q)). Subtracting the first from each other gives 2b_x−b_y≡Q and 2b_y−b_x≡Q mod d. If 3|d then b_x+b_y≡−Q≠0 mod3 (Q≡1 mod3), contrary to N(b)≡(b_x+b_y)²≡0. Thus gcd(d,3)=1. Solve the two equations to get b_x≡b_y≡Q mod d. Therefore 0≡N(b)≡Q² mod d; d=1.

four-fiber-witness.js checks four explicit growing products with all 16 mixed edges and all four determinants in each, plus exact mask eligibility and primitivity. The values of L and determinant quotients are saved as arbitrary-precision integers. Symbolic expansion independently confirms the four determinant identities. This family has radius O(Q²), not a compression construction; its purpose is actual sharpness of the local determinant exponent. No claim of growing balanced cardinality or of root solution.
