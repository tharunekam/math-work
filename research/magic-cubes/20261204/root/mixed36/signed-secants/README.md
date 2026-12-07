# Signed secants and tangent constructions for the four grid cubics

Let X be the projective variety with nine root coordinates z_ij, 1<=i,j<=3, defined by z_ij^3+z_11^3=z_i1^3+z_1j^3 for i,j>1. These four equations imply every two-by-two cube rectangle identity. The positive target consists of grids with nine pairwise distinct positive roots, up to overall rational scaling.

## No projective line on X meets the positive target

Suppose a real projective line on X contains such a point. Write each of its nine coordinates as a binary linear form. Choose coordinates on the line so that the positive point is (1:0) and choose a positive representative there. Each form can thus be written L_k=w_k(s+m_k t) with positive w_k, all nine w_k distinct.

In one rectangle the identity L_11^3+L_22^3=L_12^3+L_21^3 holds identically. For up to four distinct values m, the binary cubics (s+m t)^3 are linearly independent. This follows by comparing coefficients through degree three and applying the Vandermonde determinant. Therefore within each class of equal slopes m the positive weights w_k^3 on the two sides have equal sums. No class has size one. If there are two classes, both have size two and each contains one term from each side, which forces those two positive w_k to agree. Distinctness forbids this. All four forms in the rectangle are proportional. Overlapping rectangles then force all nine forms to have the same slope, making the projective parameterization constant. This contradicts the assumption of a line.

This result settles the rank-zero case for positive distinct grids over every real line. An individual line can still meet X in isolated rational points.

## Two further restrictions on lines and tangent directions

* A secant joining a point with two identical rows to a point with two identical columns has, at every parameter, a two-by-two block with root entries a,a+x,a+y,a+x+y. For its cubes to form an additive rectangle requires 3xy(2a+x+y)=0. Either entries repeat, or the roots at opposite corners have opposite signs or vanish. Such a secant cannot produce nine distinct positive roots. This applies to signed endpoints and explains why the computation uses parallel repeated columns.
* More generally, the three row vectors of any real grid with nine distinct roots cannot be affinely collinear. Indeed, suppose z_ij=A_j+h_j u_i with distinct real u_i. No h_j is zero. For any pair j,k the difference (A_j+h_j u)^3-(A_k+h_k u)^3 is constant at u_1,u_2,u_3. Subtracting that constant gives (h_j^3-h_k^3) times the monic cubic with those three roots, including the case of a vanishing leading coefficient. Equal h_j would force equal A_j by the coefficient of u^2, giving repeated columns. Write e_1=sum u_i, e_2=sum_{i<k}u_i u_k. Comparing coefficients gives constants P,Q with A_j h_j^2=P-e_1 h_j^3/3 and A_j^2 h_j=Q+e_2 h_j^3/3. Hence (P-e_1 v/3)^2=v(Q+e_2 v/3) at the three distinct v=h_j^3. These quadratics agree identically, forcing e_1^2=3e_2, whereas 2(e_1^2-3e_2)=sum_{i<k}(u_i-u_k)^2>0.
* In particular, a line tangent to all four cubics at an endpoint with three equal rows cannot contain any distinct real grid. If the repeated endpoint row is (c_1,c_2,c_3), the tangent equations at P say c_j^2(z_ij-z_1j) is constant over j for each i. If all c_j are nonzero, this makes the row vectors affinely collinear. If some c_j vanishes then the constant is zero, forcing repeated entries in each nonzero endpoint column.

There is also a positive-root restriction on all constructions. The ordinary three-by-three matrix (z_ij) has rank three at every positive distinct grid. Write z_ij=(u_i+v_j)^(1/3), with both shift sequences increasing and all sums positive. A column relation would give three distinct zeros of f(u)=sum_j d_j(u+v_j)^(1/3). Divide by (u+v_1)^(1/3) and differentiate. Up to a common nonzero factor, the derivative is d_2(v_1-v_2)(u+v_2)^(-2/3)+d_3(v_1-v_3)(u+v_3)^(-2/3). The ratio of these two powers is strictly monotone on the row interval. Unless d_2=d_3=0 the derivative has at most one zero, contradicting Rolle's theorem. If both coefficients vanish, the original relation forces d_1=0.

## Construction and exhaustive finite test

The first seed set uses every pair of integers -200<=a<b<=200. For each positive gap G=b^3-a^3 select each unordered triple of different representations. Order its rows by a, retain primitive six-coordinate tuples, and allow signed and crossing-zero pairs. A repeated representation would give a repeated row as well as a repeated column at that endpoint, already excluded above for the present secants. The resulting corpus has 2204 primitive signed strips, of which 1652 contain a pair a<0<b.

The second family starts with coprime nonzero -20<=a<b<=20 and a+b>0. The sign convention chooses one of (a,b),(-b,-a); both reflections will be included independently for each of the three rows. On y^3-x^3=G, the tangent at (a,b) has direction (b^2,a^2). Its third intersection, homogenized for an input (a:b:c), is

    T(a:b:c) = (a(a^3-2b^3) : b(b^3-2a^3) : c(a^3+b^3)).

This follows by substituting (a+b^2 t,b+a^2 t) in the affine equation and removing the double root at zero. From P,T(P),T(T(P)) take all eight independent choices of (x,y) or (-y,-x). Clear their denominators together, divide the resulting six coordinates by their common gcd, sort rows, and verify the three equal gaps in exact integers. The 254 base pairs yield 2032 distinct primitive strips. Their maximum primitive root height is 71182101196283418971960. None occurs in the bounded corpus.

For each ordered pair of seed strips (A,B),(U,V) and every relative row permutation, take nine-entry endpoints P=(A,A,B), Q=(U,V,V), with vectors denoting columns. One may fix the indicated repeated-column patterns up to swapping column names and endpoint order. Patterns repeating the same pair of columns cannot yield a distinct grid. The two corpora are closed under reflecting all three rows, so reversing a seed gap is also covered projectively by multiplication by -1. The relative factor between the endpoints is absorbed by the projective parameter (s:t).

For F any defining rectangle, expansion yields F(sP+tQ)=3st(sL+tM), where L is the rectangle difference of P^2 Q, and M that of P Q^2 (entrywise products). A third projective point with both coefficients nonzero requires rank at most one in the four rows (L,M). The fast test uses the equivalent two adjacent-column differences across each noninitial row, reducing every two-by-two minor modulo 1009. Each integer intermediate of the modular test is below 2^53. Exact BigInt verification reconstructs the four defining rectangles from the full nine-entry endpoints on every survivor. Differing bases of rectangle equations give the same rank.

| Seed set | Presentations | Survive mod 1009 | Exact rank two | Exact rank at most one |
|---|---:|---:|---:|---:|
| All primitive signed strips through 200 | 29145696 | 18 | 18 | 0 |
| Bounded and tangent-generated strips together | 107662176 | 118 | 118 | 0 |

The union includes pairings between the bounded and tangent-generated seed sets. No secant tested has a third intersection with both parameters nonzero. As an independent control, the program directly cubes each entry of P+Q and P-Q on all 60000 presentations through signed height 25. The sums and differences of the two sets of rectangle residuals give six times M and L. All 60000 have exact rank two.

Run the self-contained replay with Node.js. Sorted seed CSV rows in the receipt hashes use increasing lexicographic string order, six decimal integers separated by commas, and a terminal newline.

~~~sh
node search.cjs > replay.json
cmp result.json replay.json
~~~
