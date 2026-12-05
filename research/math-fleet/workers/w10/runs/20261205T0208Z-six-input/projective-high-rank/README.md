# Testing 58 integral points on a published rank-four split elliptic curve

The Herrmann–Pethő–Zimmer calculation comes from *On Fermat's quadruple equations*, Abh. Math. Sem. Univ. Hamburg 69 (1999), 283–291. Dujella's survey identifies their curve, reports rank four and 208 integral points, and gives the short model

    y²=x³−9494304273243x+11224300076670688758
      =(x+3556701)(x−1696419)(x−1860282).

The change x=9X+1696419, y=27Y gives Y²=(X+583680)X(X−18207). All 58 tested inputs belong to the unbounded real component. Their exact abscissas, positive ordinates, and numeric indices in the sorted source set are in hpz-expanded.json. For example, the original model contains (8632179,23926771440) and (27743139,145262557440). Our Cartesian point indices refer to that sorted list and do not identify Mordell–Weil basis coefficients. The proof does not require a basis.

[Original paper DOI](https://doi.org/10.1007/BF02940880) · [Pethő's institutional bibliography, item 96](https://tudoster.unideb.hu/en/szerzok/163) · [Dujella's numerical source, §6.2](https://web.math.pmf.unizg.hr/~duje/coell.html)

**Result.** No six distinct points chosen among these 58 abscissas produce six positive integral solution inputs for MO511399 after giving each point an arbitrary sign, an independent rational 2-torsion translation, an arbitrary common rational translation of the entire set, any rational branch-point choice at infinity, and a common affine normalization to primitive positive integral slopes. Neither the translation nor the resulting input integers have height restrictions. Six other rational source points on the same elliptic curve remain possible.

### Source roster

Direct modularly sieved integer-square tests from the lowest root through x=30,000,000 gave 85 finite abscissas. Taking rational group sums and differences with integral source coordinates recovered 19 more, then stabilized under integral-output pair additions. Among the 104 exhibited abscissas, 58 outer and 43 bounded-component ones have nonzero ordinate. The remaining three are the branch roots. This is an independently computed roster. We do not infer an all-height enumeration from Dujella's aggregate count or from pair-addition closure.

An independent exact Pell projection certifies that the 58 abscissas include every outer integral abscissa up to 10^120 on the printed original model. Take a=−3556701, b=1860282, c=1696419. The square class d of x−c is supported on primes dividing (a−c)(b−c): an odd valuation outside that set could not be canceled by (x−a)(x−b). Thus (x−a)(x−b)=d Z². With U=2x−a−b and V=2Z, this implies U²−dV²=(b−a)². The preexisting exact continued-fraction norm solver enumerates positive U,V with U≤2·10^120−a−b. Testing parity and (x−c)/d square leaves exactly the 58 coordinates. There are 64 square classes and 75,981 norm records. Direct integer arithmetic verifies every resulting ordinate.

### How every six-subset is covered

Use the all-common-translation bound proved in ../projective/NOTES.md. For each pair of labels i,j the constant H_ij bounds the smaller of their two output abscissas if both become target inputs on the identity component. The threshold is independent of the common translation. A pair with a possible zero difference receives an infinite bound. Form a graph on the 58 source labels joining pairs with H_ij>H. At H=39811093897/9, explicit adjacency computation and direct clique joins give these counts.

| Clique size | Count |
|---:|---:|
| 1 | 58 |
| 2 | 59 |
| 3 | 32 |
| 4 | 9 |
| 5 | 1 |
| 6 | 0 |

Consequently each of the 40,475,358 six-subsets has at least one pair giving an eventual bounded mark. For origin O=u/v with v=d² the spacing inequality gives d≤485. For g=gcd(u,A), write u=gk. From lcm(u,u+Av)=(u+Av)k and u+lcm(u,u+Av)≤Hv we obtain

    g k²+(Av+g)k ≤ Hv,     Bv < gk,     k < (H−B)/(A+B).

Enumerating g over the divisors of A gives k≤7349. The full lcm of all three branch distances leaves 497 possible origins with a small mark before imposing square ordinates. Twenty-four origins have a rational ordinate, and two actually have a square-valued small mark. They give primitive coefficients (153,793,912) at x=3 with y=54740, and (1,33,18240) at x=35 with y=162996. Trying each possible preimage for the bounded mark gives 368 translations per triple. Exact group addition and bipartite matching find at most one distinct positive mark among the 58 at each tested translation. Other translations could realize fewer than six marks without satisfying this particular six-subset bound.

The separate single-anchor computation allows any one of the 101 non-torsion source abscissas on either real component, any of four branch poles, and five unrelated points. The torsion-closed pool contains 212 distinct abscissas, counted once each; 49 pass the denominator/spacing filter. The exact divisor equation of ../projective/NOTES.md yields only the two triples above. For each triple the independent coefficient-model Pell projection finds just the displayed mark through 10^120. This last conclusion is bounded in input height.

### Campbell image supplement

Before these computations the seven existing Campbell cubics had already been tested under branch transformations, and the new common-translation computation on their original points appears in ../projective/. The file campbell-images.jsonl also treats the six image labels under the doubling map. After independent signs and 2-torsion, arbitrary common translations and normalization, all seven such sextuples fail. At the translations that survive the six-mark bound, no original doubled sextuple gives more than two distinct integer inputs. The eighth signed calibration was also tested.

For each of the three rational order-two kernels separately, move that root e to zero and write y²=u³+au²+bu. The standard rational quotient has equation y'²=v(v²−2av+a²−4b) with nonzero roots a±2√b; the map on points outside the kernel is v=u+a+b/u, y'=y(1−b/u²). Thus the quotient splits over the rationals exactly when b is a rational square. None of the 21 quotients of the seven original models passes this necessary full-2-torsion condition. The extra calibration contributes three additional nonsplit quotients. Degree greater than two, other endomorphisms and different source curves remain outside this quotient test.

### Reproduction

Run the following in this directory with Python 3 and SymPy. The rank-four calculation takes the longest. No external computer-algebra solver is required.

```sh
python -B hpz_points.py > hpz-points.json
python -B rank_four.py > hpz-result.json
python -B hpz_fibers.py > hpz-outer-1e120.json
python -B hpz_singles.py > hpz-singles.json
python -B campbell_images.py > campbell-images.jsonl
python -B verify.py > verification.json
sha256sum -c prerequisites.sha256
sha256sum -c SHA256SUMS
```
