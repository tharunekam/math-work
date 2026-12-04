# The full natural generic rank of the (1,4,16) weighted curve is three

With the notation of all-index-1416.md, the full Mordell–Weil group over Q(u) is
$$
      E'_D(\mathbb Q(u))=\mathbb Z P\oplus\mathbb Z Q_1\oplus\mathbb Z Q_2\oplus \mathbb Z/3 .
$$
In particular the given two positive columns cannot be completed by any rational-function section of the natural family, at any degree. The basechange-saturation.md argument also forbids a completion using the rational span of these maps after any nonconstant rational reparametrization. A rational reparametrization that adds a fourth independent direction and isolated rational values of u remain separate possibilities.

On the smooth connected cubic cover H:z³=D, rational sections give Q-morphisms to E₀:y²=x³+16. The induced map to Hom_Q(J(H),E₀) has kernel the three torsion flexes, as in the companion proof. Since End_Q(E₀)=Z, r independent sections produce a surjection J(H)→E₀^r up to Q-isogeny. One justification is to take the product of the morphism-induced homomorphisms: if its target image is a proper abelian subvariety, the quotient is isogenous over Q to a positive power of E₀ by Poincaré reducibility. A nonzero map out of this quotient then gives a rational linear relation among the original homomorphisms. Consequently at every prime of good reduction for both H and E₀, the Weil polynomial of E₀ to the r-th power divides the integral Weil polynomial of H. This follows either from rational ℓ-adic Tate modules for ℓ different from the reduction prime or from the complementary abelian variety up to isogeny. No differential independence is assumed in the reduction.

Use p=19. The two coprime polynomials A,C for v=A/C give B=C−A, so the cubic cover z³=D is isomorphic to Z³=ABC via Z=Cz. Divide ABC by all cubes of polynomial factors, retaining the leading coefficient's cube class. In characteristic zero its squarefree model has degree 1350; all branch exponents are one. In characteristic 19 the resulting polynomial f is still squarefree of full degree 1350 with nonzero leading term, giving good tame reduction of the normalized cover. A direct alternative verification starts from coprime integral local scalings of A,C and performs squarefree decomposition in F₁₉; moving_1416_cartier19.py reconstructs that degree-1350 cyclic twist with gcd(f,f′)=1. Together with the same generic degree the branch number is unchanged at reduction, and the generic rational-polynomial model in moving_1416_cartier.gp verifies good reduction directly. The genus is 1348. The polynomial is in u³, and the 451 coefficients of its particular finite-field scaling in increasing powers of u³ are in moving_1416_polynomial19.txt.

A basis of the regular differentials on this smooth curve is
$$
               u^j\,du/Z^k,\qquad k=1,2,\quad 0\leq j\leq 450k-2 .
$$
At each finite branch point Z is a uniformizer and du has order two, so these forms are regular. At infinity Z has pole order 450 and u pole order one, giving the indicated bound. Their number is 449+899=1348 and their independence follows from the powers of Z.

Here the Cartier operator is linear since the field is F₁₉. For fixed k its (i,j) entry is the coefficient of u^{19(i+1)−1−j} in f^{6k}. In fact Z^{k(19−1)}=f^{6k}, the inverse nineteenth-power factor Z^{-19k} pulls out of Cartier as Z^{-k}, and on u^j f^{6k}du one retains exponents congruent to 18 modulo 19. Negative and out-of-range coefficient indices are zero. Only equal residue classes of i and j modulo three interact. The six resulting blocks have dimensions 150,150,149,300,300,299.

The Cartier–Manin characteristic polynomial gives the nontrivial factor of the Frobenius characteristic polynomial modulo p: with W the Cartier matrix and L the monic degree-2g Weil polynomial, L(T)≡T^g det(TI−W) modulo p. Transposition to the Hasse–Witt convention leaves the characteristic polynomial unchanged here. See Andrew V. Sutherland, *Counting points on superelliptic curves in average polynomial time*, §2, https://msp.org/obs/2020/4-1/obs-v4-n1-p25-p.pdf and Achter–Howe, *Hasse–Witt and Cartier–Manin matrices: A warning and a request*, §2.5, https://www.math.colostate.edu/~achter/math/hwcm0618.pdf .

A direct count gives 27 points on E₀(F₁₉), so its Weil polynomial T²+7T+19 reduces to T(T+7). Hence the characteristic polynomial of W must contain (T+7)^r, since −7 is nonzero in F₁₉. For the six blocks above, both W+7I and (W+7I)² have nullities
$$
                 (0,0,0,0,0,3).
$$
Equality of the kernels for the operator and its square makes the generalized eigenspace equal to the ordinary eigenspace. Thus the algebraic multiplicity of −7 is three, proving r≤3. The three independent maps attain the bound, and the separately verified saturation and torsion calculations give the full group as claimed. A direct point count on H gives 33 F₁₉-points, including the points above infinity, confirming the Cartier trace congruence 20−33≡6 mod 19.

The PARI source computes the six characteristic polynomials by symbolic polynomial arithmetic. The second implementation uses polynomial Euclidean arithmetic over F₁₉, direct finite-field enumeration and modular Gaussian elimination on each shifted block and its square. The upper bound uses just p=19. The optional larger prime transcript includes p=223 with multiplicity five; this weaker upper bound does not alter the answer.

~~~
gp -fq moving_1416_cartier.gp
python moving_1416_cartier19.py
~~~
