# Rational constructions for the semimagic cube problem

No nine-positive-distinct solution or unrestricted impossibility proof was obtained. The line and conic theorem below excludes low-degree parametrizations through a hypothetical solution. Finite searches cover their stated parameters, not all rational points.

## Proven exclusions

The additive grid model has entries \(x_{ij}^3=A_i+B_j\). A permutation of the nine cells converts this model to the semimagic square model.

* A projective parametrization by homogeneous rational binary forms of common degree at most two cannot contain a specialization at nine distinct positive roots unless it is projectively constant. The complete proof, formulas, positivity requirements, and four-case coefficient certificate are in **conic_exclusion.md**. The proof uses B. Reznick, *Equal sums of two cubes of quadratic forms*, Theorems 1.1, 4.3–4.4 and 5.4–5.5, [primary paper](https://arxiv.org/pdf/2002.00888). The conic calculation uses the real chart for his forms, allowing the variable change from a rational seed to have complex coefficients.
* If separately ordered row and column offsets give positive entries, the cube-root matrix has full rank. For \(f_j(z)=(z+B_j)^{1/3}\), each leading Wronskian is a nonzero product of falling factorials, positive powers, and the Vandermonde determinant in \(1/(z+B_j)\). Repeated Rolle's theorem makes the evaluation determinant nonzero at three distinct row offsets.
* In the normalized edge relation \(x^3+y^3-1=z^3\), put \(h(x)=x(2-x^3)/(1+x^3)\) and \(k(x)=(2x^3-1)/(1+x^3)\). Then \(x^3+h(x)^3-1=k(x)^3\). The positive undirected graph consisting solely of edges \(x,h(x)\) has no cycle. For coprime positive \(a,b\), the reduced denominator of \(h(a/b)\) is \(b(a^3+b^3)/g\) for \(g\mid3\). It strictly grows, including \(a=b=1\). A cycle in a graph with outdegree at most one would require a directed cycle.
* An ambient rational projective linear automorphism preserving the complete intersection permutes coordinates and has a common projective scaling. Indeed, a general cubic in the 4-dimensional vector space of defining relations has Hessian determinant proportional to the product of all nine coordinates. The hyperplanes it defines are thus preserved as a set. Four-element supports of relations are precisely rectangles. Two cells lie in two rectangles when they share a row or column, and one otherwise, recovering the rook graph. Its permutation group consists of row permutations, column permutations and transpose. Once this permutation is removed, preserving the unique relation on each rectangle forces all cube scalings there to agree.

## The two-parameter eight-entry family

The conic proof gives explicit eight-entry charts with four missing-corner alternatives \(R_{ij}=F_4^3-F_i^3-F_j^3\), for \(i=1,2;\ j=7,8\), depending on \(t\) and \(u=\lambda^3\).

* At fixed real \(\lambda\ne0,\pm1\), all four missing-corner equations define smooth genus-four cyclic covers of the parameter line. Their binary sextic discriminants from **reznick_grid.py** never vanish there. In the factorizations the only factor with a negative coefficient that is not an explicit excluded linear factor is \(v^6-15v^5+195v^4+403v^3+1644v^2+624v+64\), or its reciprocal, with \(v=u^2>0\). Its first three terms are \(v^4(v^2-15v+195)>0\).
* At fixed finite rational \(t\notin\{0,\pm1,\pm1/3\}\), remove the cube denominator and a factor \(u=\lambda^3\) in branches (1,7) and (2,8). The remaining degree-nine polynomial \(P_t(u)\) has nonzero constant and leading coefficients and is squarefree. Substitution of \(u=\lambda^3\) gives 27 distinct branch points and genus 25. **fixed_t.py** prints the discriminants. Apart from the displayed linear factors, the residual factors have degrees 2, 6 and 40, and leading coefficients and all values at the eleven residue classes are nonzero modulo 11. At the exceptional parameters, including infinity, the original representations repeat. For instance at \(t=1\), \(F_1=F_3,F_2=F_4\). Exchanging positions of the same unordered pair then either repeats a column or introduces opposite signs.
* The search through joint rational functions \(t=P(\lambda^k)/Q(\lambda^k)\) screened all four corners modulo nine primes. Degree 1, coefficient bound 12, \(1\le k\le12\) gave 2,108,736 candidates and four survivors. Degree 2, bound 4, \(k\le6\) gave 1,519,488 and 26. Degree 3, bound 2, \(k\le4\) gave 734,336 and 28. Degree 4, bound 1, \(k\le6\) gave 155,520 and 16. Candidate counts include repeated rational functions. Every survivor cancels to one of the four forms \(\pm(u+1)/(u-1)\), \(\pm(u+1)/(3(u-1))\). Direct symbolic verification shows a repeated entire row for each closing orientation.
* In the (1,7) branch the four boundary sections with \(t=-1,1/3,(u+1)/(u-1),-(u+1)/(3(u-1))\) lie on a quadratic graph. Its residual two intersections satisfy \(3(u-1)t^2+u+1=0\). Reducing the eight roots modulo this quadratic gives \(F_6=-F_4\), hence a repeated entry. This rules out this additional exact algebraic closure even without assuming \(\lambda\) rational.

## Finite searches

The parameter height \(H(a/b)\) is \(\max(|a|,b)\) in lowest terms with positive denominator. Counts are of parameter tuples and orientations; symmetric duplicates are included.

| Construction | Bound | Counts | Result |
|---|---:|---|---|
| Reznick charts, all four corners | \(H(t),H(\lambda)\le250\) | 5,790,220,740 parameter pairs; 573,057,444 orientations with eight positive distinct roots after a common sign; 7,604 passed the modular sieve and ninth sign | No exact ninth cube |
| Euler–Binet seeds, one tangent from each direction | \(1\le r,q\le500,\ |p|\le500,\ \gcd(p,q,r)=1\) | 208,241,809 parameter triples; 49,111,155 positive distinct seed occurrences; 6,642,476 positive extensions; 5 passed the modular sieve | No witness |
| Euler–Binet seeds, both tangents and both chord classes for each direction | Same parameter definition with bound 280 | 36,583,521 triples; 8,613,805 positive distinct seed occurrences; 1,152,116 tangent–tangent, 11,695,742 mixed, and 12,964,395 chord–chord positive extensions | No witness |

The Euler–Binet seed with \(K=p^2+3q^2\) is the taxicab identity with roots \(r(r^3-(p-3q)K), r((p+3q)K-r^3), r^3(p+3q)-K^2, K^2-r^3(p-3q)\). Reorient signed summands to a positive seed when possible. To extend a gap \(Y^3-X^3=d\), take tangents at either seed point or the chord from the first point to either the second or its inverse \((-Y,-X)\). For a chord with coordinate increments \((e,f)\) from \((x,y)\), the third intersection has parameter \(3(y^2f-x^2e)/(f^3-e^3)\). Each resulting positive pair can be combined with the other axis; the remaining corner must be the cube of the lower coordinates cubed and added, minus the seed corner cubed. All results use exact integer sieving. The final positive rational ninth checks use GMP integer cube roots for the reduced numerator and denominator or their common cube-scaled integer radicand.

## Reproduction

Use a C++17 compiler, GMP including its C++ interface, and Python with SymPy. The results above do not require the generated executables to be retained.

```sh
python reznick_grid.py
python fixed_t.py
g++ -std=c++17 -O3 search_reznick.cpp -lgmpxx -lgmp -o search_reznick
./search_reznick 250 250
g++ -std=c++17 -O3 tangent_search.cpp -lgmpxx -lgmp -o tangent_search
./tangent_search 500
g++ -std=c++17 -O3 chord_search.cpp -lgmpxx -lgmp -o chord_search
./chord_search 280
g++ -std=c++17 -O3 section_search.cpp -o section_search
./section_search 1 12 12 > sections_linear.txt
./section_search 2 4 6 > sections_quadratic.txt
./section_search 3 2 4 > sections_cubic.txt
./section_search 4 1 6 > sections_quartic.txt
python sections_verify.py
python fast_secant.py
```
