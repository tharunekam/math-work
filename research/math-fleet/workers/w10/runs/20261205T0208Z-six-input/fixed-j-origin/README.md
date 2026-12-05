# Positive integral slopes with the seven Campbell branch configurations

The source is the first seven entries of the archived Campbell chord study, SHA-256 `5ec496561ac271be11143712cb4de18897a30832037061b0b996454e5e4ba72c` for `../literature/campbell-chords/curves.json`. The eighth entry is the signed control. The old study propagated rational points on these seven particular elliptic curves and tried to normalize subsets of their known abscissae. Here the three branch positions are fixed and the rational origin varies freely. Each resulting normalized model has its own ordinary integer inputs. The normalization divides by the value of the old polynomial at the origin, allowing every resulting quadratic twist.

## All rational origins with bounded smallest slope

Sort the three finite rational roots and translate and scale to \((0,B,C)\), where \(0<B<C\) and \(\gcd(B,C)=1\). Reflection replaces \(B\) by \(C-B\). Permuting all four branch points (including infinity) gives the six classical cross-ratios; the only ones in \((0,1)\) are \(B/C\) and \(1-B/C\). The seven original middle-root ratios are \(945/1352,7/8,125/133,4/119,115/119,104/125,135/143\). The fourth and fifth are reflections. This gives six distinct real branch configurations up to reflection. None has \(j=0\) or \(1728\).

For sorted positive integer slopes \(a<b<c\), an origin \(O>C\) and positive chart scale \(h\) must obey

$$
h=aO=b(O-B)=c(O-C).
$$

Eliminating \(h,O\) gives \(O=Bb/(b-a)\) and \(B/C=c(b-a)/(b(c-a))\). Put \(d=Ca-(C-B)b\). Then \(d=B ab/c\), so \(0<d<Ba\). Also \(d(C-B)c=B a(Ca-d)\), hence \(d\mid BCa^2\). Conversely, for each such divisor, set \(b=(Ca-d)/(C-B)\) and \(c=Bab/d\). Retain exactly the positive integral pairs. The strict divisor inequalities imply \(a<b<c\), and the displayed formula for \(O\) automatically gives \(O>C\). These maps are inverse. In particular the slope range imposes no extra height cutoff on \(O\), and the numerator and denominator in its saved reduced fraction are coprime.

We restrict to primitive triples \(\gcd(a,b,c)=1\). Any mark \(x\) on a model with common factor \(g\) becomes a mark \(gx\) on the divided model. This preserves existence of a six-input example when inputs are unbounded. The finite input limits in this packet refer to the primitive models themselves.

## Exact integer-point tests and independence

For each retained triple, the established W10 generalized Pell routine considers each possible isolated factor \(1+cx=d w^2\), with \(d\) squarefree dividing \((c-a)(c-b)\) in absolute value. Indeed a prime to odd exponent on that factor must divide one of the other two factors, hence divides the corresponding coefficient difference. Its deterministic local filters remove only impossible squareclasses modulo primes dividing \(c\). The other factors must satisfy \((1+ax)(1+bx)=d v^2\), giving

$$
(2abx+a+b)^2-abd(2v)^2=(b-a)^2.
$$

The retained library enumerates the bounded norm solutions by modular square roots, CRT and continued fractions, testing the remaining original factor and full ordinate exactly. Source hashes are `15ffc550a7656435e35d279df805a52ea24ae42753e68887787a2a32b0cdc790` for `../signature/prerequisites/follow.py` and `4408e1a282d4a2ab3afe5e0aee1adfd2b4eda24a4e8c2c5d195d87bc70a7df90` for `pell_fibers.py` in that directory.

The larger initial mark screen uses every positive \(x\le16384\), exact periodic square-residue masks and a final integer square root. A separate C++ implementation enumerates every integer \(a<b<Ca/(C-B)\) directly and computes the required \(c\) by exact division. For \(a>128\) it tests *every* positive \(x\le16384\), using a single modulo-256 prefilter and full 128-bit arithmetic; for \(a\le128\) it checks \(x\le1024\). The unsigned product used to select the low byte is exact modulo 256. All full products fit in 128 bits since \(a\le2048\), \(b<30a\), \(c\le1352ab\), and \(x\le16384\). The square-root approximation is corrected with exact integer comparisons before accepting or rejecting a point.

The old archived direct Pell inputs are reused when they cover the required bound. The verifier labels overlap with the earlier 210-model corpus. Historical large databases and point-pool searches do not certify that every individual coefficient triple is globally new. The demonstrably different scope here is the exhaustive rational-origin parametrization on these specific branch configurations, including all twists within the published bounds.

## Results

* For every \(1\le a\le512\), all 20,626 primitive triples have complete Pell records for \(1\le x\le10^{100}\). Two records came from earlier full projections. In that range 20,571 models have zero marks, 52 have one, one has two, one has three and one has five.
* The two-mark model is \((1,13,45)\) at \(15,299\). The three-mark model is \((2,17,23)\) at \(1,7,22\). The five-mark model is the published \((1,5,26)\) at \(1,4,24,97,17480760\). The checked summary supplies every ordinate.
* For \(129\le a\le2048\), all 93,159 primitive models were screened through \(x=16384\). Exactly 19 have a mark. Each of the 19 has exactly one mark through \(10^{120}\). Beyond \(a=512\), a model with no mark in the initial screen could still have one or more larger marks.
* The independent divisor-free enumeration generated exactly 97,436 distinct models for \(a\le2048\). Of these, 114 are rationally isomorphic to some corresponding source and 97,322 are genuine nontrivial twists of every corresponding source. The three models with two or more detected marks all lie in the isomorphic class.

For the twist test, let the old coordinate be \(w=w_0+\delta u\), where the orientation gives roots \(u=0,B,C\), and let \(\ell\) be the old leading coefficient. The chart \(u=O(1+aX)\) gives
$$
F_{\rm old}(w)=D(1+aX)(1+bX)(1+cX),\qquad D=\ell\delta^3O(O-B)(O-C).
$$
The tested \(j\)-invariants have automorphism group \(\{\pm1\}\) after fixing the group origin. The two models are isomorphic over \(\mathbb Q\) precisely when this \(D\) is a nonzero rational square. Replacing a rational branch point chosen as group origin is a rational isomorphism. The verifier tests both numerator and denominator of \(D\) by exact square root and checks the polynomial identity at four inputs for each multi-mark model.

No six-mark example emerged. The projections have finite \(x\) bounds; the whole family of rational origins has unbounded smallest integer slope.

## Reproduction

Run from this directory in the existing W10 tree with Python, SymPy and a C++17 compiler. The final verification requires the seven-cubic source and the two referenced W10 libraries.

```sh
python search.py 32 1 100 16000 low32.jsonl.gz
python search.py 128 33 100 16000 mid128.jsonl.gz
python search.py 512 129 100 25000 mid512.jsonl.gz
python marked_origins.py 129 2048 16384 high-seeds.tsv > high-sieve.json
python search.py 2048 129 120 200000 high-anchored.jsonl.gz --selected high-seeds.tsv
g++ -std=c++17 -O3 replay.cpp -o replay-local
./replay-local | gzip -n > independent-replay.tsv.gz
python verify.py > summary.json
```
