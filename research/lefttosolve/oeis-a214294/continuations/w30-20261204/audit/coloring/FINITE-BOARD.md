# Additive colorings of the finite V-pentomino board

For a rectangle of height H and width W, both at least four, every abelian-group cell weight whose sum on each legal V is zero has the following form. With 0-based coordinates,

    w(r,c) = t + (−1)^r u[c mod 3] + (−1)^c z[r mod 3],

where 5t = 0, u[0]+u[1]+u[2] = 0 and z[0]+z[1]+z[2] = 0. The group may have torsion. Both boundaries are part of the result. In particular all equality-based additive obstructions for a 33×33 packing depend solely on the area modulo five and the two signed residue triples below.

## Proof

1. Fix a placement bounding box with upper left corner (r,c), where 0 ≤ r ≤ H−3 and 0 ≤ c ≤ W−3. Compare Vs having the same vertical arm and opposite horizontal arms. Their difference gives equality of horizontal length-two sums in rows r and r+2. The vertical arm on the left gives columns c+1,c+2, and the vertical arm on the right gives c,c+1. Consequently the equality holds for every adjacent column pair j,j+1 with 0 ≤ j ≤ W−2. Transposition gives the analogous equality of vertical length-two sums in columns c and c+2 and all adjacent row pairs.
2. Write S(i,j) for the sum on the 2×2 square anchored at (i,j), where 0 ≤ i ≤ H−2 and 0 ≤ j ≤ W−2. The first equality gives S(i+1,j)=S(i,j) whenever i ≤ H−3. Its transpose gives S(i,j+1)=S(i,j) whenever j ≤ W−3. All such sums have one value h. Take one V in the top-left 3×3 box and its translates by (1,0),(0,1),(1,1). All four are legal because H,W ≥ 4. Their total equals zero. Grouping it by the five cells of the original V gives five adjacent square-sums. Thus 5h=0.
3. Put v=w+h pointwise. Each of its adjacent square sums is h+4h=0 and each of its V sums is 5h=0. Define u(c)=v(0,c) and z(r)=v(r,0)−(−1)^r v(0,0). The two arrays v(r,c) and (−1)^r u(c)+(−1)^c z(r) agree on row zero and column zero, and both have every adjacent square sum zero. Induction fills cell (r,c) from its three neighbors in the square anchored at (r−1,c−1) for all r,c ≥ 1.
4. Let A(c)=u(c)+u(c+1)+u(c+2), 0 ≤ c ≤ W−3, and B(r)=z(r)+z(r+1)+z(r+2), 0 ≤ r ≤ H−3. On a V with upper-left bounding-box corner (r,c), the first part of v contributes (−1)^r A(c). The sign at either horizontal-arm row is (−1)^r, and the vertical-arm sum equals its shared corner contribution. The second part contributes (−1)^c B(r) by transposition. Hence (−1)^r A(c)+(−1)^c B(r)=0 everywhere on the full range of valid anchors. Put T=A(0). Taking r=0 or c=0 gives A(c)=(−1)^c T and B(r)=−(−1)^r T.
5. Subtract (−1)^c T from u(c) and add (−1)^r T to z(r). This preserves v, while both length-three sums become zero. Subtracting adjacent zero triple sums now gives u(c+3)=u(c) for c ≤ W−4 and z(r+3)=z(r) for r ≤ H−4. The displayed classification follows with t=−h. Conversely, each displayed weight kills every V by the calculation in step 4 and 5t=0. The proof uses addition and subtraction only, so it covers every abelian group.

For a set E define S_j(E) = Σ_{(r,c)∈E, c≡j mod 3}(−1)^r and define U_i(E) by interchanging r and c. The board has S=U=(11,11,11), since each residue has 11 columns and the signed sum over 33 rows is one. If a packing leaves holes H₀, the necessary identities reduce to 1089−|H₀| ≡ 0 mod 5 and each of S(H₀), U(H₀) having three equal entries. Indeed, constant triples pair to zero against any three values with sum zero; conversely one can take values (1,−1,0) or (0,1,−1) in the integer group. With ω a primitive cube root, this recovers the two colorings (−1)^r ω^c and (−1)^c ω^r.

## Countermodel for the equality and mask conditions

The following 0-based cells have quadrant budget (NW,NE,SW,SE)=(3,4,4,3), leave row 16 and column 16 hole-free, and satisfy every coloring identity.

    (0,3)   (0,21)  (0,25)  (0,29)
    (3,2)   (3,30)  (4,5)   (28,27)
    (29,2)  (29,30) (32,3)  (32,7)
    (32,11) (32,29)

Their signed triples are (2,2,2) and (−2,−2,−2). They occupy the same pair of local offsets (0,3),(3,2) in each corner after reflection. The checker scanned all 33 original plus 27 lifted masks in each of four corners, obtaining 240 hits. This is a countermodel to those necessary conditions taken together. It is a hole pattern only.

## A small inequality separates this particular countermodel

The integer northeast-local weights in `check.py` have 23 nonzero entries, all supported on a 6×8 rectangle. Their sums on all 3,844 legal V placements are nonpositive by direct integer evaluation. The entire board has weight −38, so the holes of any packing have weight at least −38. The countermodel has weight −40. This rules out the countermodel even for nonnegative fractional tile placements and illustrates a geometric ingredient outside the equality classification. The single inequality concerns this candidate. It provides neither a proof for the whole q3443 class nor a Lean certificate.

## Reproduction

Use W10 commit `baff14066af3401d231f9ac785a589d1e6b4abf1` in `tharunekam/math-work`. The paths below are relative to `research/math-fleet/workers/w10/runs/20261203T2340Z-completion/`.

- `packing33/local-hole-cuts.json` has SHA-256 `2c51d0e8e1e1ccf37f7f2bbb55428671bbbb6518d001606cba26e68a20a4c662`.
- In `checkpoint-20261204T0026Z/packets.json`, concatenate the four binary parts of `verified-full-board-consequences.tar.xz` in listed order. The result has 6,126,832 bytes, SHA-256 `0fd822ed9765fe18e7ae6bc18c1857c5cf85f9d05bbe764ec7375d2d08dc4193`. The member ending in `lift17/nw-masks.json` has 11,208 bytes, SHA-256 `af1226c72798a25c1c290dc8e3d5280815309bfe9bedc0604721e649225d0754`.
- Run `python -I check.py path/to/local-hole-cuts.json path/to/lift17/nw-masks.json`. The archived receipt gives observed output and exit code. The two mask sets are inputs. Their prior physical derivations are outside this check.
