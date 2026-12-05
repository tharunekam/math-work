# Two polynomial families with four square inputs

Christopher Sadowski's July 6 and Alen Andrašek's July 9 families were published by Andrej Dujella in his 2026 MathOverflow question [511399](https://mathoverflow.net/questions/511399). The formulas and their four original marked inputs are defined in specialize.py. The Sadowski parameters start at k=2 and the Andrašek parameters at k=3.

Each curve is y²=(1+x)(1+bx)(1+cx). Use as generators (0,1) and the points above the four increasing positive marked abscissae, taking positive ordinates. The finite experiment considered all nonzero integer coefficient vectors of absolute coefficient sum at most four, modulo simultaneous sign reversal, with all four rational two-torsion translates. This is 340 vectors on each of 317 parameter fibers ending at k=160. Every integral positive abscissa was checked directly against the original product. All 317 fibers reproduced their four published inputs. Only the k=3 Andrašek fiber had an additional input in the group search. Its triple (1,55,276) has the previously published fifth mark 4,870,844. An independent generalized-Pell projection checked *every* positive input through 10^100 on all 17 fibers with k≤10, with identical results in that range. The 317-fiber group search has no input-height cutoff but uses only the specified words.

For the Andrašek family define P2, P3, P4 as the points above the second, third and fourth positive marks, in increasing order. The abscissa of P2−P3−P4 is integral for exactly one integer k≥3. That specialization is k=3 and the abscissa is 4,870,844. The symbolic calculation verifies the original curve for each generator and for the resulting rational section over Q(k). Its abscissa is Q+R/D with Q=k²+4k+11 and deg(R)=13<14=deg(D). Every coefficient in both R(T+44) and (D−R)(T+44) is nonnegative, and both constant terms are positive. Thus 0<R/D<1 for real k≥44. For integers 3≤k<44 direct division gives the unique integral value above. continuation.json contains the signed formulas and shifted coefficients. This statement concerns the indicated section only.

Reproduce from this directory. The generalized Pell code is in ../signature/prerequisites.

```sh
python3 -B specialize.py 160 4 models.jsonl.gz > group.json
python3 -B continuation.py > continuation.json
python3 -B deep.py --ceiling 10 --seconds 4 --output deep.jsonl
```
