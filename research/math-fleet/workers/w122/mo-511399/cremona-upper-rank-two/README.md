# Positive product-square inputs from 5,085 split Cremona rank-two curves

For the 5,085 full-rational-two-torsion curves of rank two and conductor 100,000 through 499,999 in Cremona's pinned generator tables, two finite searches produce 651 primitive positive coefficient triples. For each triple we independently solved the product-square condition for every positive integer input through $10^{300}$. In that interval 531 triples have one input, 110 have two, nine have three and one has four. The four inputs for (1,17,120) are 1, 6, 161 and 1680, with square roots 66, 721, 92574 and 3111121.

The data use the 40 published allgens files at JohnCremona/ecdata commit `6fedd3ab463a70e52061ebc0b04832ad19fd2e01`. Each file passes its archived SHA-256 digest. After completing the square the extractor checks the transformed equations, two independent rational two-torsion points and all supplied generators. The torsion groups have orders 4, 8 and 12 on 5,027, 57 and one curve respectively.

For each source we form all signed sums of at most five of its supplied generators outside the two-torsion subgroup, close the resulting abscissas under the four rational two-torsion translations, and use all eight oriented charts from the four branch poles. The search covers 615,038 model-indexed abscissas and 40,680 charts. It exhausts every rational origin supporting at least two of those marks. For any two sample coordinates $z,w$, every valid origin $o$ satisfies $o-e=g/q$ at each of the two lower integral branch roots $e$, where $g$ is the positive rational gcd of $z-e,w-e$ and $1\le q<g/(e_{\max}-e)$. The gcd sieve finds 10,544 surviving edges. Direct origin and square checks leave 120 distinct normalized triples, including the four-input example.

The second search uses radius two and permits a single source mark. Its exact integral quotient/divisor test visits 3,707,335 candidates and produces 638 distinct normalized triples. It suffices to check both orientations of the original chart here. For a branch root $e$ with other roots $f,g$, the rational two-torsion translation acts as $z\mapsto e+(e-f)(e-g)/(z-e)$. It sends the pole chart with coordinates $1/(z-e)$ to the original chart by a nonzero affine transformation and permutes the closed sample. After choosing the orientation, positive affine transformations rescale the origin, root gaps and step together, giving the same integer slopes and marks.

Taking the union gives the 651 triples. For each triple, the independent projection selects a third factor $1+cx=dv^2$, enumerates its admissible squarefree classes and solves the corresponding norm equation $U^2-abdV^2=(b-a)^2$ by square-modulus roots and continued fractions. Every surviving $x=(U-a-b)/(2ab)$ passes an exact integer square test on the original product. All projections completed. These results quantify the specified finite group balls and input interval. Inputs on other normalized triples and inputs above the stated height remain open.

With Python 3 and SymPy installed, run the following from this directory.

```sh
python collect.py
python search.py 5 2
python search.py 2 1
python project.py --power 300
python receipt.py
```

The two compressed source ledgers name every checked curve. The compressed projection ledger records every triple, mark, class count and search bound. The receipt records their uncompressed SHA-256 digests. The unchanged earlier generator, normalization and norm-equation routines are included under `deps/` for reproducibility.
