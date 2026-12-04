# Symbolic row transfer for OEIS A214294

The registered V pentomino occupies the union of a horizontal and a vertical arm in a 3 by 3 anchor box. Two orientations with the same anchor overlap, since each uses five of nine cells. For the group of tiles with a fixed anchor column, scan anchor rows from top to bottom. At a row choose no tile or one of the four orientations. Carry the occupied bits of the next two rows, each three columns wide. For a legal new tile with rows (a,b,c) and incoming carry (p,q), require p&a and q&b to be zero. Emit g=p|a and carry (q|b,c). Make two final empty choices and require empty carry. This enumerates all disjoint groups and their three columns of occupancy. The deterministic row machine has nine reachable sets of carries, including rejection, and represents 307,573 groups at height 16.

Represent an upper front as a layered four-way decision diagram for the two occupancy bits (u,v) at each row. Terminal 0 is the empty language; terminal 1 accepts the empty word. Intern nodes by equality of their level and four complete children. Each emitted group row g=x+2y+4z must satisfy (u&x)|(v&y)=0. On interior rows require u|x to match the target. The new front emits digit (v|y)+2z. The bottom two rows remain open and emit overhang labels. At the last two columns allow empty starts only. The initial and final board front is the all-zero word.

## Reproduction

Run with Python 3 and enabled assertions. All scripts use the standard library. Use the primary direct-cap result and both 60-mask source components with the SHA-256 values below. The source archives are already established independently in the same continuation's direct-cap and global-coverage directories.

| Input | SHA-256 or Git blob |
|---|---|
| direct-cap/result.json at ddf58ad40b07cd170c0f45ebe5ae5e0581337a29 | 248f9b8636ce1491ce58a770f56343d878ad9ec29382e0187dfeccb6ff43087b |
| Original W10 northwest masks, Git blob aa130d783365bece2a4efd90301c729195781b8f | 2c51d0e8e1e1ccf37f7f2bbb55428671bbbb6518d001606cba26e68a20a4c662 |
| Lifted W10 masks at direct-seven/q3443/lifted-nw-masks.json, commit 885eb7a75406e9bbadccf3ddf814df1cc9eebf1b | af1226c72798a25c1c290dc8e3d5280815309bfe9bedc0604721e649225d0754 |
| direct-six/upper-{23,24,33}.json and receipt.json | commit 4c1e3728ea5048f1688fe51a8aa819bed9146fd1 |

```sh
mkdir -p out
python column_machine.py
python certify_caps.py result.json old.json lifted.json out
python verify_row_mdd.py result.json old.json lifted.json out
python rejection_schedule.py result.json old.json lifted.json out
python symbolic_interfaces.py result.json out
python family_interfaces.py ../direct-six out
```

The first full cap run reproduces the rejection height of every one of the 16 four-hole and 13,744 five-hole candidates. Exactly six upper caps survive. The independent checker rebuilds physical shapes from the two arm choices, follows nondeterministic carry directly, and checks each image inclusion against every source digit and legal tile. Empty destination languages suffice to exclude a candidate. The six live cases obtain their full interfaces from a separate backwards viability pass and an exact endpoint-and-output-label pass. The six cases produce 8, 75, 15, 21, 165 and 15 distinct masks. All 299 agree individually with the primary source and their union has 299 members.

The full witness requires 102,849 retained nodes and 8,883 column inclusions. A rejection-only schedule tests one certified failing height per negative candidate and height sixteen for the survivors. Its 4,529 inclusions use 62,091 nodes, 373,405 bytes in the binary format and 279,807 after DEFLATE compression. The weights, nodes and transition records are reproducible from the source. The receipts retain their hashes.

For the three minimum-six families, the symbolic backwards path construction independently produced the full mask list SHA-256 for each primary catalogue of 9, 311 and 318 surviving caps. Their unioned two-row overhang languages contain 701, 15,865 and 19,379 masks and use 339, 3,747 and 4,366 four-way nodes.

These are supplementary native algorithm cross-checks and resource measurements. They do not instantiate Lean transfer soundness, establish the physical corner-mask lemmas, exclude lower completions, or prove the original theorem. The direct-six comparison starts from the three previously produced cap catalogues.
