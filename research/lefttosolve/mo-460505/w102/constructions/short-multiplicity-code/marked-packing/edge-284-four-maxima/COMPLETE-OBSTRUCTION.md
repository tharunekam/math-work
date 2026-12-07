# The four-maximum histogram with square sum 284 is impossible

With a weight-twelve pivot, the nonpivot histogram of nine weight-one, one weight-two, twenty-three weight-three and four weight-four marks cannot occur in a regular ternary completion. The initial finite reduction in FOUR-MAXIMUM-SECTIONS.md gives 1,008 possibilities for the weighted hyperplane K. This note exhausts them.

## Twelve further compulsory sections

The 19 positive K marks comprise four maxima, nine lights, the three weight-three marks already present in the double-maximum planes, the weight-two mark, and two additional weight-three marks. There are 18 weight-three marks outside K. Call a nonpivot plane high-free if it contains no maximum. Each of the 30 high-free planes meets K in a projective line and has at most two K marks. Its K marks can only be among the five weight-three marks and the one weight-two mark. Indeed each light already occupies its three nonpivot planes, one double-maximum and two single-maximum.

For either additional weight-three K mark, four single-maximum planes account for eight distinct exterior neighbors. Its other five nonpivot planes are high-free. They account for another fifteen exterior incidences minus the number of occasions when a second K mark is present. A neighbor cannot appear twice because distinct planes share at most one point. The eighteen exterior marks therefore require a second K mark on all five occasions. The five K partners must be distinct, so this mark pairs with each of the other five. This applies to both additional weight-threes.

The unique weight-two mark has only two high-free planes after its four single-maximum incidences. Both of its high-free partners are now assigned, one to each additional weight-three mark. Each old weight-three K mark has four exterior neighbors on its two single-maximum planes, then six high-free planes and at least four necessary K partners by the same count. The weight-two mark has no free incidence with it. Its four partners must consequently be exactly the other four weight-three K marks.

There are thus twelve forced K-pair sections, all ten pairs of the five weight-threes and two additional-to-weight-two pairs. They belong to distinct planes because each such plane meets K on a line with at most two cap points. Together with the 36 single-maximum sections these give 48 planes with precisely two K marks and two exterior marks. The six singleton-K high-free planes through old weight-threes and the twelve K-empty high-free planes account for the remaining 18 nonpivot planes outside K.

Every one of the five weight-three K marks shares a nonpivot plane with all eighteen exterior marks. The old weight-threes each see exactly eighteen because four of their six high-free planes have a second K mark. The two additional weight-threes see exactly eighteen because all five high-free planes have a second mark. For each additional weight-three and for each maximum, its nine relevant two-K-mark planes match the entire exterior set in pairs. These six simultaneous perfect matchings will suffice.

## The two surviving hyperplane sections

A projective line spanned by two marked rays has two nonshort points. Both belong to the plane containing that marked pair and cannot already belong to a different plane. On 1,006 of the 1,008 sections one of the twelve forced lines repeats such a nonshort point. The file low-pairs-284.json identifies a point and both incident plane labels for every exclusion. The only remaining section IDs in the pinned symmetry-284.json ordering are 312 and 458. An independent JavaScript verifier generates entire projective lines and planes from coordinate bases and finds the same two IDs.

## Exterior matching obstruction

Represent K as the hyperplane at infinity and the pivot as the affine origin in six-dimensional ternary space. For a required K pair (h,x), its ambient plane has affine part a coset of the two-dimensional space spanned by h and x. Two exterior positive points y,v complete its four-point cap exactly when their difference has nonzero coefficients on both h and x. Its seven other affine points must be nonshort. A coset containing the origin is excluded. It cannot contain either sign of any of the nineteen K marks m, since these points are nonshort and already lie on the pivot plane through m. A proposed exterior endpoint y also cannot project from the origin to a known nonshort of the six K planes or 48 K sections, as that radial direction lies on its pivot plane. A ray projecting to a K positive mark would give three collinear shorts with the pivot.

The independent native checker uses the following restrictions on a partial collection of such cosets.

1. A selected coset cannot share any of its seven nonshort points with another selected coset. A required pair of a K mark and an exterior endpoint can occur on at most one selected plane.
2. For each exterior positive y the affine point −y is already occupied by its pivot plane and is nonshort. A candidate two-K-mark plane cannot contain it. The positive y itself can occur in a candidate plane only as one of its two specified endpoints.
3. For any of the four maxima or five weight-three K marks g, the nonshort affine points y+g and y−g lie on the mandatory nonpivot plane containing g and y. A candidate containing either point must have g among its K endpoints, because a nonshort has a unique vector host.
4. Three collinear shorts are forbidden. In particular the difference of two affine positives cannot be one of the nineteen marked K directions and a third chosen affine point cannot be the negative sum of two already chosen ones.
5. There are at most eighteen exterior positives. Every one must be paired at each of the four maxima and two additional weight-threes. Each of the 48 specified planes requires a pair of endpoints.

At every branch, choose an unfilled K pair or an unpaired endpoint at one of the six required matchings, then try every compatible candidate. Each accepted choice fixes a previously unassigned plane. The initial branch ranges over all signed possibilities for one compulsory pair. Finite depth and exhaustive branching give the following counts from independent-affine-284.cpp, with no node or timing limit.

| K section | Candidate affine planes with endpoints | Oriented choices at first pair | Search nodes | Terminal contradictions |
| --- | ---: | ---: | ---: | ---: |
| 312 | 17,116 | 294 | 27,965 | 17,095 |
| 458 | 16,982 | 284 | 30,871 | 18,670 |

A separately implemented Python search uses the global involution negating every exterior coordinate and adds a signed-crossing consequence. When differences of two present exterior points equal a signed sum of two saturated K marks, the corresponding two compulsory secants intersect at an affine nonshort, so the relevant pair plane is forced. This completes 147 and 142 unoriented branches in 8,440 and 9,306 nodes respectively, again with no surviving matching.

Both enumerations therefore exclude both remaining hyperplane sections. Together with the earlier signed local classification and the 1,006 direct nonshort collisions this eliminates the entire stated histogram.

## Reproduction

First run `python replay-284.py` to reproduce the signed local classification, including the exact normalized section list. In the same directory as the archived symmetry-284.json, run the following to reproduce the final two audits.

```sh
python low-pairs-284.py
python last-two-284.py
node independent-low-pairs-284.mjs
c++ -std=c++17 -O3 -Wall -Wextra -Werror independent-affine-284.cpp -o affine-audit
./affine-audit < last-two-284.txt
python complete-pairs-284.py 312 0 1000 1000000
python complete-pairs-284.py 458 0 1000 1000000
```

The independent C++ audit requires only the two lines of original ternary coordinates in last-two-284.txt. Upper bound 1,000 in the Python commands exceeds the complete first-pair domains; the recorded largest individual subtree is smaller than the supplied safety ceiling. A bounded interruption would be printed as open.
