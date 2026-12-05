# Conditional exclusion of an 18-point nonvector plane

Assume rooted Bose specimen 323 is completed to the translation-invariant linear space under study, with every noncollinear triple generating a plane of size 27. The previously certified membership of point 238 in plane P1 forces 18 specified points, and all other points of that plane belong to a 597-element set. The enumeration below proves that no such plane fits. No conclusion about all of specimen 323 follows from this conditional exclusion alone.

The three replays share all 615 physically eligible points and the original five masks. They test all 2,187 signed line sums at projective direction 1367. Common elementary tests remove 2,044; search eliminates the remaining 143, all of which occur in the initial historical list of 180. Thirty-seven of those initial 180 fail our immediate checks. No case hits the node limit. The three node counts are 83,998 with conditional point and intersection deductions, 84,698 after dropping every conditional point deduction, and 94,657 after additionally dropping every intersection and period deduction. The last replay only needs signed-line consistency, point-envelope constraints, a 27-point bound, and small-hull exclusion. All three retain the five optional points removed by the prior resume run.

## Completeness of the signed-line replay

Write F for the additive space of ternary dimension seven. For a translate-invariant line through x,y and its third point z, the sum t=x+y+z depends only on the difference r=x-y modulo sign. Swapping x,y preserves t and translation adds three times the translating vector. Write D(r)=t. Distinctness excludes t=r and t=-r. Writing [u] for the representative min(u,-u), the three arms [r],[r+t],[r-t] must receive the same value t; the code assigns all three together. It tests their conflicts against established positive or negative cells, and checks all three against the established nonshort list when t=0. A nonzero t cannot be short: together, its three nonshort block directions and the short direction [t] would give a closed nine-point affine flat. This flat contains a noncollinear triple, contradicting the size-27 hull axiom. The same nine-point argument makes every bare long orbit's missing direction nonshort.

The pair (1376,9) and the pair (670,1583) realize the same projective direction 1367 in the required set. For every t, both physical third points t-x-y must remain in the eligible domain. These tests are complete even when the pairs' signed differences have opposite orientation.

For each unresolved direction [r], orient every pair so that a and a-r lie in the current point set. If D(r)=t, its required third point equals a+r+t. As a varies this is injective, so counting third points presently absent gives the exact number of additional points forced by this group. We intersect a bitset for each translate's allowed values of t, remove incompatible assignments, and bound the number of new points by 27 minus the current size. The code ranks candidate direction groups by these bitset sizes and considers up to twelve of them when choosing which variable to branch on. It enumerates every remaining sum for the variable it actually selects. This ranking restricts variable order only. Descendant nodes inherit all old point and signed assignments. The set of known directions strictly increases at every search edge.

Once all directions realized in the current points have assignments, closure checks certify that every pair's third point is present. The required 18 points contain a noncollinear triple. Any such closed set must contain its complete 27-point generated plane. Consequently a smaller closed set is a contradiction. A closed 27-point set would be reported as a positive local candidate. None appears.

The two faster runs additionally use intersections with translates. The oriented tops a for a fixed r lie in P intersect (P+r). Distinct planes intersect in at most one line. Four different tops force equality, as do three tops if their signed sum is incompatible with a Steiner line. Equality forces translation by r to preserve P. Every orbit of this translation is an affine triple, and r must be short in a nonvector plane: the nonshort affine triple generates a full vector plane coset, which is inconsistent with the previously established affine rank of P. If the stabilized set would leave the eligible domain, or would exceed 27, or r cannot be short, then the three tops must form one Steiner line. These deductions, including the nonvector-specific conclusion, can all be turned off. The independent replay also omits the historical rule excluding two independent periods.

## Reproduction

The original input and first enumeration are pinned at math-work commit a6ed159266e05bdb087fe13f92b826d3cd6c70f1. In the commands below, POS is research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323. The files in this directory are the independent sources, with no compiled artifacts required. A POS path may be absolute. Use an empty work directory.

```sh
AUDIT="$POS/template-bank/joint-independent/p1-eighteen"
SRC="$POS/nonvector-plane-1/translated-line-search"
mkdir -p input prepared
cp "$SRC/input.json" input/signed-input-18.json
cp "$SRC/conditional-point-implications.json" input/
python3 "$AUDIT/prepare.py" input "$POS/short-domain" prepared
g++ -O3 -std=c++17 -Wall -Wextra -pedantic "$AUDIT/independent.cpp" -o independent
g++ -O3 -std=c++17 -Wall -Wextra -pedantic "$AUDIT/positive-control.cpp" -o positive-control
./positive-control prepared/data.txt prepared/forbid.bin
./independent prepared/data.txt prepared/forbid.bin 350000 1 1 with-arrows.tsv
./independent prepared/data.txt prepared/forbid.bin 2000000 0 1 without-arrows.tsv
./independent prepared/data.txt prepared/forbid.bin 2000000 0 0 signed-only.tsv
```

Input Git blob IDs are 8db34e53b17b5b2f3435c39a12c0e6d30f2754a2 (root), 8420dbc6dee89ee0ca66fe905ce9ba2205321da3 (conditional point implications), and 604bd65f0443ec1fc834ec13228738e8390426e9 (initial frontier). The normalized positive file and the union of the five certified masks plus the independent three-cell D(750)=28 orbit exclusion have SHA-256 digests in independent-closure.json. Its largest signed-mask input is 597872 uncompressed bytes; the union marks 387595 cells. Each of the three losslessly archived transcripts covers every signed root and includes any node-limit return. The status STATIC means direct two-pair root incompatibility, EXCLUDED means exhaustive rejection. Output columns after the node count record conditional-point failure, signed closure failure, translate contradiction, translate enlargement failure, closed-small-subsystem rejection, empty preliminary domain, empty refined domain, branch nodes, and four reserved zero columns.

The positive controls use the actual 27 points of the specimen's bare Bose plane and check every physical pair and third point before starting at an 18-point subset. With all, some, and none of its signed variables initially available, the same C++ closure, domain, and install functions recover precisely those 27 points. The latter two runs follow respectively 9 and 36 true branch assignments.
