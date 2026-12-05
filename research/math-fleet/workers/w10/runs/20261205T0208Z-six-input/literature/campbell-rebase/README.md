# Changing the infinity in the genus-two source

A rational coordinate change of the source sextic can give a different target cubic because Campbell's polynomial approximation is taken at infinity. Take a finite rational source coordinate s away from the six marks and set v=1/(x-s). The transformed monic branch polynomial is v⁶G(s+1/v)/G(s). A second source coordinate t supplies a nonzero rational ordinate precisely when G(t)/G(s) is a rational square. One may clear denominators and translate all transformed marks by an affine change, since this multiplies the branch values by a sixth power and preserves their square classes.

The first test chooses s among the partition-generated nonbranch rational points with G(s) square. All other known rational points and the original infinity then give available target branch candidates. New partition-generated points in the transformed coordinates are also tested. For the seven original split-sextic shapes, a search adding all reduced rationals of numerator magnitude and positive denominator at most 80 gave 63 candidate infinities and 639 branch points counted per transformed shape. For all 26,369 primitive shapes of diameter at most 25, the partition-generated points gave 18,694 transformed shapes and 53,394 branch tests. Neither test gave a new split target in the stated finite search.

Two families supply rational branch candidates on varying quadratic twists. For symmetric six-marks ±p,±q,±r the ratio G(−s)/G(s) is one for every s. The pilot used p=1 and q<r≤12 with 10,945 rational origins. For the order-three family take the union of two full rational orbits of the Möbius map M(x)=1/(1−x). The triple-orbit polynomial is x³−cx²+(c−3)x+1 and obeys (1−x)³P(M(x))=−P(x). Thus both M(s) and M²(s) lie on the same quadratic twist as s. The 171 shape pairs in the pilot gave 4,446 nonsingular origins and 8,892 verified branch values. Neither finite family test gave a new split cubic. These counts do not classify the two families.

The programs use the exact square root and four-pole checks in the sibling Campbell packages. Earlier origin results are kept in those packages.

```sh
python -B rebase.py source 30 80 --new-partitions > rebase-seven.json
python -B rebase.py all 25 0 --new-partitions > rebase-d25.json
python -B symmetric.py 12 32 10 --one > symmetric-12.json
python -B order_three.py 14 20 2 > cyclic3.json
```
