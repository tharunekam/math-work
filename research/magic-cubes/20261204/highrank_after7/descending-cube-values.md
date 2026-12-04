# A rational shift cannot acquire its three cube roots on a rational cover

Let \(K=\mathbb Q(u)\) be the function field of the moving (1,4,16) family. The two known columns have positive roots \(L_r,U_r\) on a real interval, and
\[
 U_r^3-L_r^3=u^3-1,\qquad d_{ij}=L_j^3-L_i^3.
\]
Let \(K\subset \mathbb Q(t)\) be any nonconstant rational change of parameter, and suppose a new candidate column has nonzero finite roots \(z_i\in\mathbb Q(t)\), with \(z_j^3-z_i^3=d_{ij}\).

**Theorem.** If even one of the three cube values \(z_i^3\) belongs to \(K\), all three roots belong to \(K\). The known natural-family theorem then leaves only the two original nondegenerate columns. Thus the numerical shift \(z_i^3-L_i^3\), regarded as a function of the parameter, itself has to generate a nontrivial extension of \(K\) for any genuinely new column on a rational cover. The degree of the rational change is arbitrary. This theorem addresses the specified moving family; isolated numerical specializations and columns with a shift outside K remain open.

## The radical can have just one independent character

All three cube values belong to \(K\) as soon as one does. Extend constants from Q to C, and adjoin all three cube roots to \(\mathbb C(u)\). The resulting function field lies in \(\mathbb C(t)\) and is rational by Lüroth. Its Galois group is an elementary abelian group of exponent three. Every such subgroup of \({\rm PGL}_2(\mathbb C)\) is cyclic: a nonidentity element fixes exactly two points of the geometric line, and every commuting 3-element fixes both individually. In coordinates putting these points at 0 and infinity, the subgroup acts by scalar multiplication.

If the extension is geometrically trivial then all \(z_i\) belong to \(K\), since an intermediate field of \(\mathbb Q(t)\) is regular over Q and its degree is unchanged by extension of constants. Otherwise choose one nontrivial root \(w\) among them and write \(w^3=h(u)\in K\). There are exponents \(e_i\in\{0,1,2\}\) with
\[
                z_i=w^{e_i}r_i,\qquad r_i\in K .
\]
Indeed the geometric Galois group sends each root to a cube root of unity times itself. After matching the character with that of \(w^{e_i}\), \(z_i/w^{e_i}\) lies in both \(\mathbb C(u)\) and \(\mathbb Q(t)\), hence in \(K\).

The connected cubic cover \(\sqrt[3]{h}\) of the geometric u-line is rational. By Riemann–Hurwitz it has exactly two branch points. Their valuation residues mod three must be 1 and 2 since the divisor has degree zero. These distinct residues are Galois invariant, so both points \(a,b\) are individually rational. Factoring the divisor of \(h\) over Q gives, up to a rational-function cube,
\[
             h=c\,\ell_a/\ell_b,\qquad c\in\mathbb Q^\times,\quad
             \ell_a=u-a\ (a\ne\infty),\quad \ell_\infty=1.
\]
The ordering may be reversed.

## The sum-zero case

Put \(v=d_{1,16}/(d_{1,16}-d_{1,4})\), \(D=v(1-v)\). The new column supplies a weighted point on \(Y^2=X^3+16D^2\) with
\[
 b=v(z_4/z_1)^3,\quad
 1-b=(1-v)(z_{16}/z_1)^3,\quad
 X=-4D z_4 z_{16}/z_1^2,\quad Y=4D(2b-1).
\]
If \(\sum e_i=0\) modulo three then both X and Y lie in K. The previously proved natural rank and saturation show that *every* point of this weighted group over K has coordinates in \(\mathbb Q(u^3)\); see ../highrank_next/generic-rank-1416.md and ../highrank_next/basechange-saturation.md. Thus both cubed root ratios lie in \(\mathbb Q(u^3)\). The nonzero row gap recovers
\[
 z_1^3=d_{1,4}/((z_4/z_1)^3-1)\in\mathbb Q(u^3),
\]
and the other two cubes lie there as well. Any member of \(\mathbb Q(u^3)\) that acquires a cube root in \(\mathbb Q(t)\) already has one in K: its valuations at 0 and infinity are multiples of three and any other nonempty geometric branch set contains a full orbit of three under \(u\mapsto\omega u\). That would give a cubic radical of genus at least one. With zero branches, polynomial factorization leaves a rational-function cube times a rational constant, and a noncube constant cannot gain a cube root in \(\mathbb Q(t)\). The real cube root is unique. This proves descent in the sum-zero case.

## The nonsymmetric characters force three possible branch pairs

If \(\sum e_i\ne0\), exactly two exponents are equal and the third is different. At either \(a\) or \(b\), consider the integral valuations of \(z_i^3=h^{e_i}r_i^3\) on the u-line. Their residues modulo three distinguish the two exponent classes. If all known lower entries are finite there, every \(d_{ij}\) is finite, so a negative valuation for even one cube would force all three valuations to be the same negative integer. This is impossible. Therefore all three cubes are finite, and every root whose exponent is nonzero has cube value zero at that place.

If the equal pair has nonzero exponent, both its cube values vanish and its row gap vanishes there. If the equal pair has exponent zero, the singleton vanishes and the other two roots are in \(K\). At a finite rational branch where every \(L_i\) is nonzero, take one of these old roots \(z_i\) and the singleton index j. The rational values satisfy
\[
                 z_i(a)^3+L_j(a)^3=L_i(a)^3.
\]
Fermat's theorem for exponent three forces \(z_i(a)=0\) and \(L_i(a)=L_j(a)\). The same argument applies at b. Equivalently, the constant projective Fermat cubic \(X^3+Y^3=Z^3\) has just the three trivial rational flexes.

Four rational doublings and exact rational factorization show that the finite rational poles of the \(L_i\) are \(\{-1\}\), that no \(L_i\) has a finite rational zero, and that each nonzero difference \(L_j^3-L_i^3\) has finite rational zero set \(\{0\}\). See rational_branch_locations.gp and its transcript. Consequently
\[
                    \{a,b\}\subset\{-1,0,\infty\}.
\]

## Two residue cubics exclude all three branch pairs

Let i be the singleton exponent, j an index with a different exponent. Choose an algebraic branch \(\theta\) of the known gap \(d_{ij}\) away from \(a,b\); its valuation there is nonzero mod three. Since \(h\) is a unit at \(\theta\) after choosing the above Möbius representative, the two terms in
\[
             d_{ij}=h^{e_j}r_j^3-h^{e_i}r_i^3
\]
have valuations divisible by three. A difference of nontriple valuation requires equal valuations and cancellation of their leading terms. Hence \(h(\theta)^{e_j-e_i}\) is a cube in \(\mathbb Q(\theta)\); since \(e_j-e_i\) is prime to three, \(h(\theta)\) itself must be a cube.

For every choice of singleton i, at least one incident gap is \(d_{1,4}\) or \(d_{1,16}\). The squarefree constant-cover polynomials for both gaps retain their degrees and squarefreeness modulo 19. Each contains the irreducible cubic factors \(P=x^3+2\) and \(P=x^3+6\), with exponent one. The valuations of the original reduced gap at each cubic are also one. See two_cubic_factors19.gp and its transcript. Each such factor lifts a root \(\theta\) of the characteristic-zero branch polynomial in the unramified cubic extension of \(\mathbb Q_{19}\), by Hensel's lemma. Its residue generates \(\mathbb F_{19^3}\). The three candidate branch pairs have rational reductions disjoint from this residue point.

Let \(c\) be the scalar in the Möbius representative of h. A cube value \(h(\theta)\) requires \(3\mid v_{19}(c)\), since both linear factors are units in the unramified extension. Remove that scalar cube. Upon taking the finite-field norm from \(\mathbb F_{19^3}\) to \(\mathbb F_{19}\), the remaining scalar contributes a cube. The norm of the ratio of the linear forms is \(P(a)/P(b)\), up to a sign that is itself a cube, with homogeneous value \(P(\infty)=1\). Thus this ratio must be a cube modulo 19. Reversing the branch pair takes its reciprocal and preserves the test.

| Unordered pair | Residue factor | Norm ratio | Sixth power modulo 19 |
| --- | --- | ---: | ---: |
| \(\{-1,0\}\) | \(x^3+2\) | \(1/2\) | 11 |
| \(\{-1,\infty\}\) | \(x^3+6\) | 5 | 7 |
| \(\{0,\infty\}\) | \(x^3+2\) | 2 | 7 |

Every sixth power in the last column differs from 1, contradicting cubic residuacity. This excludes all nonsymmetric characters, and proves the theorem. The broad multi-prime signature scan in this directory was exploratory; the proof only uses the two stated factors at 19.
