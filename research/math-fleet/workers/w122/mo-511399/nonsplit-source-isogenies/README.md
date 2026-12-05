# Rational points transferred from nonsplit Cremona sources

The Cremona ecdata repository snapshot 6fedd3ab463a70e52061ebc0b04832ad19fd2e01 supplies 50 files in intpts/, covering 3,064,705 elliptic-curve rows. The manifest stores the blob ID, row count and selection counts for each file. From the 114,403 rows listing at least eight integral abscissae, 39,420 have precisely one finite rational two-torsion point. Of these, 4,481 have a split rational 2-isogenous quotient. All sources in this count have nonsplit rational two-torsion.

For Cremona's coefficients set $X=4x$, $Y=8y+4a_1x+4a_3$ to obtain $Y^2=f(X)=X^3+AX^2+BX+C$. At the unique root $e$, define $z=X-e$, $L=3e+A$, $H=f'(e)$. The quotient is split exactly when $H$ is a positive square. Its roots are $0,L-2\sqrt H,L+2\sqrt H$. Map an eligible source point to $(z+L+H/z,\;Y(1-H/z^2))$ and verify the resulting rational point on the quotient. Include all integral points of the 3,899 direct split rows in the same isogeny classes whose normalized root triple occurs among those quotients. Translation of the least root to zero and maximal simultaneous square scaling identifies isomorphic models.

The resulting 3,622 root triples carry 55,052 distinct abscissae of points with nonzero ordinate, 18,511 of them absent from the native integral tables, on 3,594 models. For each model enumerate every signed sum with coefficient L1 norm at most three in the combined generator list, and its rational 2-torsion translates. Both signs of orientation in the all-origin filter are checked. Closure under all 2-torsion covers all four branch poles. The filter enumerates arbitrary rational normalization origins that admit a pair of the listed positive integral inputs. All final products are checked exactly on the original normalized polynomial.

| Word radius | Distinct abscissae across models | Candidate pairs | Exact gcd tests | Admissible origins |
|---|---:|---:|---:|---:|
| 2 | 453,212 | 10,378,036 | 155,894 | 193 |
| 3 | 988,876 | 63,058,462 | 314,121 | 193 |

After grouping normalized triples, both radii give 157 models with two inputs, 16 with three, three with four and one with five. The five-mark model is $(1,5,26)$. The adjoining results.json lists the exact marks of all 177 models. In comparison with the earlier 381-curve catalogue, 161 are new. Pell projection for all 161 new models through $x\le10^{1000}$ examined 577,627 norm candidates. The four with three marks are $(1,2,23),(1,19,39),(3,7,304),(3,10,253)$, with two marks on the remaining 157. All 161 height-bounded projections completed. The signed-word and height cutoffs delineate the scope of the result.

Run transfer.py on a checkout of the pinned ecdata intpts directory. It verifies the 50 blob IDs and writes the exact standard input to the existing general_indexed_ball.cpp driver. Compile ../external-saturation/general_indexed_ball.cpp with include directories ../rational-halving and ../two-saturation and GMP; invoke with arguments `3 origins.jsonl all` and the generated standard input. Repeat at radius two if desired.
