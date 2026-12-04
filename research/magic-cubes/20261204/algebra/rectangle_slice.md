# A product of two complete rank-two groups through the 1729 rectangle

The positive taxicab rectangle with root rows \(1,9\) and \(10,12\) has normalized cross ratio \(2/15\). Any positive additive 3-by-3 cube grid containing this rectangle can be permuted and scaled to have the root array
\[
 \begin{pmatrix}1&9&L\\10&12&L'\\G&G'&Z\end{pmatrix}.
\]
There is no ordering restriction on the new row or column. The necessary and sufficient remaining conditions are
\[
 L'^3-L^3=999,\qquad G'^3-G^3=728,\qquad Z^3=L^3+G^3-1.
\]
All roots must be positive and globally distinct. The two axis equations split independently, before the simultaneous ninth-cube test.

For a cube-free \(k>0\), on \(Y^2=X^3-432k^2\) the nontrivial affine points parametrize \((x,y)=((Y-36k)/(6X),(Y+36k)/(6X))\) satisfying \(y^3-x^3=k\). The inverse is \(X=12k/(y-x)\), \(Y=36k(y+x)/(y-x)\). Since \(999=3^3\cdot37\), take \((L,L')=3(x,y)\) on the \(k=37\) curve. Since \(728=2^3\cdot91\), take \((G,G')=2(x,y)\) on the \(k=91\) curve. The torsion groups are trivial, and both free groups have rank two. Saturated bases on these models are
\[
 \begin{array}{c|cc}
 37&(148,1628)&(444,9324)\\
 91&(156,468)&(1092,36036).
 \end{array}
\]
The independently certified Cremona records are **elliptic/cremona-36963.row** and **elliptic/cremona-223587.row**. The eclib certification in **elliptic/saturate-Fermat.log** found saturation index one after proven initial index bounds 4 and 3, respectively.

On the first curve coefficients \((1,0),(0,1)\) yield lower roots \(1,9\), hence repeat an old column for every choice on the other curve. On the second curve \((1,-1),(0,1)\) similarly give \(1,10\), repeating an old row. The origin gives no finite axis pair.

Taking each of the four basis coefficients in \([-100,100]\) gives 1,632,240,801 vectors. Of these, 242,397 lie in the universally excluded identity or repetition sets above. For each of the remaining 1,631,998,404 pairs, the cube condition is screened at 42 good primes between 97 and 607. The test admits every point with projective reduction at infinity or \(X=0\), and otherwise checks whether the reduction of \(L^3+G^3-1\) is a cube, including zero. The first eight primes allow 4,988,687 pairs. All remaining pairs fail at a later prime, so there is no completion in the stated box. At radius three a separate direct rational loop tested all 2,116 nondegenerate-axis pairs: 196 had positive target and positive four new axis roots but a noncube target, and 1,920 failed positivity. The exact group coordinates of all four old-row and old-column controls are asserted by the program.

Reproduce from **algebra/** with the sibling **elliptic/group.py** available:
~~~sh
python rectangle_product.py 100 42
python rectangle_product_direct.py
~~~

## Same-ratio and unequal-ratio gluing checks

A pair of positive representations \((x,y),(z,w)\) of the same positive cubic difference with \(x<z\) gives the positive rectangle \((x,y,z,w)\) and cross ratio \(q=xw/(yz)<1\). For common \(q\), two normalized and inequivalent rectangles would give two distinct rational orbits on the same genus-four curve in **global/fixed_ratio.md**. The search collected rational lower/upper pairs from the rank libraries below and computed ordered ratios of the individual slopes \(x/y\) and \(z/w\). The prime-unit map for \(p=2^{61}-1\) strips all \(p\)-powers from numerator and denominator. This homomorphism cannot discard an exact rational equality. Its collisions were checked using exact rational numbers and the canonical scaled quadruple \((1,\min(y,z)/x,\max(y,z)/x,w/x)\).

The pool comprised 85,456 groups, 586,771 positive point records and 18,260,814 rectangles across those groups. It yielded 22,805 equal-\(q\) pairs of rectangles; every pair had identical canonical normalized quadruples. None gave a second inequivalent rectangle on a known positive fixed-\(q\) curve. This is a finite data statement.

An unequal-ratio test instead glues the 1729 rectangle and an arbitrary positive rectangle along a single opposite-block corner. Write the old rectangle in the upper left as \((w,v;u,s)\), and use the quarter-grid with rows \((x,y)\), \((z,t)\) for the new rectangle, scaled by \(s/x\). The seven known roots are positive. The two missing entries have cubes \(v^3+(s y/x)^3-s^3\) and \(u^3+(s z/x)^3-s^3\). All four shared corners and both axis orders in both rectangles are covered, with the second axis point chosen on either side of the first. Combining equal literal gaps in the graph controls gives 18,260,925 library rectangles for this test. Of 9,386,192 first-corner tests on individual point pairs, 60 yielded exact positive cubes. Then 876 second-corner tests yielded 486 complete positive grids with six distinct entries and 12 with four distinct entries. None had nine distinct entries. All returned grids were rechecked by their exact additive equations.

The primary data and integer join implementation are in the earlier structure and elliptic records. From **algebra/**:
~~~sh
python rectangle_collisions.py --edges ../root/edges-3000.tsv --groups ../elliptic/gen2000.txt ../structure/groups10000-two.tsv ../structure/groups10000-three.tsv ../structure/groups400-one.tsv ../structure/elkies4.tsv
python rectangle_glue.py --edges ../root/edges-3000.tsv --groups ../elliptic/gen2000.txt ../structure/groups10000-two.tsv ../structure/groups10000-three.tsv ../structure/groups400-one.tsv ../structure/elkies4.tsv
~~~
For the first command, compile **structure/join_pairs.cpp** as **structure/join_pairs** if necessary. The projective, group, and coefficient bounds here do not decide Boyer's existence problem.

