# Five unique secondary choices under D(1297)=1834

For bare specimen 323, the secondary vector plane containing the compulsory long line with sum 850 had nine signed choices that were already uniquely determined by their value of D(850) in the 529-row catalogue and passed the earlier pencil test. Earlier translated-incidence arguments rejected 776, 1249, 1745, and 1777. The five new case archives in this directory reject the rest.

| D(850) | Compulsory native signed line | Signed third hosts after the primitive checks | Closing argument |
| ---: | --- | ---: | --- |
| 341 | D(35)=112 | 0 | Every signed host violates a necessary condition |
| 670 | D(17)=742 and D(33)=393 | 6 and 5 | Pencil capacity leaves 2 and 3. Every pairing forces collinear short directions 1359, 1413 and 1224 |
| 911 | D(17)=742 | 4 | Four components exceed the off-line capacity of 24. The earlier separated-plane proof provides the extra short direction 1271 |
| 1572 | D(17)=742 | 4 | All four components exceed 24 |
| 1820 | D(35)=112 | 2 | Both components exceed 24 |

The six native signed-line censuses visit all 121 three-dimensional vector extensions of the compulsory two-space in seven dimensions over the field of three elements. In coordinates with the first basis vector the given direction and the second the signed sum, exactly 108 of the 3,744 balanced local tables have the prescribed value. Opposite orders of quotient-space enumeration give identical physical signed tables. The directory stores an explicit reason for each excluded space or table plus each final positive pencil trace.

Distinct vector hosts cannot share a projective line. Every long signed orbit has three arm directions. Its fourth projective direction is also nonshort in every balanced local table, checked by the verifier. A vector host meeting that two-space must contain it. Every positive fragment used here has affine rank greater than three and lies in a mandatory plane. A vector host coset and its plane are therefore different from that fragment's plane. Four positive points in a coset are impossible. Three must be one geometric line, fixing their signed total. Other reasons check actual physical inclusion or exclusion, a preceding signed-cell certificate, or the absence of a projective line containing three short directions. These hypotheses are recorded in the W102 construction notes and the original nonvector fragment ledger.

## Reproduction from a fresh W102 checkout

Run the following from the short-domain directory. The first two commands restore the exact starting line tables, membership classes, and physical ledgers. The original 529-table census is validated against its durable receipt. The cold pipeline needs Node, NumPy, Python 3, and a C++17 compiler.

```sh
work=$(mktemp -d)
python replay-signed850-hosts.py --work "$work/cold"
python double-projection/prepare-double-projection.py "$work/cold" . "$work/prepared"
g++ -O2 -std=c++17 double-projection/project-double-incidences.cpp -o "$work/projector"
python double-projection/check-double-projection.py "$work/projector" "$work/cold/geometry45.bin" "$work/prepared" "$work/nine.json"
python - "$work/cold/geometry45.bin" "$work/geometry911.bin" <<'PY'
from pathlib import Path
import hashlib
import struct
import sys
b=bytearray(Path(sys.argv[1]).read_bytes())
assert hashlib.sha256(b).hexdigest()=='027f47481fc32adb7073733ff0e740df1432c302a331fbac08e132672e04a323'
d=1271
neg=sum(k*((2*(d//k))%3) for k in (1,3,9,27,81,243,729))
for u in (d,neg):
    assert struct.unpack_from('<h',b,2*u)[0] in (-1,0)
    struct.pack_into('<h',b,2*u,0)
Path(sys.argv[2]).write_bytes(b)
PY
prior=$(python -c 'import json,sys;print(json.load(open(sys.argv[1]))["case"]["prior"])' double-projection/unique-secondary-native/case-911.json)
"$work/projector" "$work/geometry911.bin" "$work/prepared/classes-$prior.bin" "$work/prepared/flags-$prior.bin" "$work/prepared/first-$prior.tsv" "$work/prepared/second-911.tsv" "$work/prepared/result-911.bin"
for t in 341 670 911 1572 1820; do
  node double-projection/unique-secondary-native/verify-case.mjs . "$work/prepared/result-$t.bin" "double-projection/unique-secondary-native/case-$t.json" || exit 1
done
```

The checker tests all 78,408 signed choices, rebuilds the balanced local table catalogue, checks the distinct physical status checksums, and verifies 405 positive off-line join events. The 670 certificate checks all six surviving pairings. The short 1271 consequence used for 911 is independently recorded in `double-projection/translated-triple-receipt.json` at 8481f7c72a5c654479ffe05f383e53bedada3cb0.

The summary `cumulative.json` combines these five exclusions with the already checked lower nonunique prefix [0,48) and two complete tertiary cases. The resulting 201 signed pairs allow at most 63 values for D(850). Exactly 24 additional signed cells disappear from all possible secondary hosts while meeting their compulsory long two-space. The conditional incremental mask has 143,128 cells over the frozen absolute 623,903-cell comparison and SHA256 8f3a1b3d98a48c96c94c2decd4e402e1fad55f8374081d39ec7d12dd0137a824. Every conclusion here assumes the marked bare specimen and D(1297)=1834.
