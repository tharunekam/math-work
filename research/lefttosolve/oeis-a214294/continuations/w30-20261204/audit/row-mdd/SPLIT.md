# Minimum-five upper-cap certificate

The witness covers all 16 four-hole and 13,744 five-hole candidates generated from the two registered northwest corner mask sets. It leaves six five-hole cap patterns with indices 2427, 4728, 5235, 5670, 11149 and 11635. It checks the upper strip only.

Partition physical tile anchors by column. The west group uses columns 0 through 15. Its footprints end at or before column 17. The east group uses anchor columns 16 through 30. Reflect its column coordinates by c ↦ 32−c, which converts those anchors to 0 through 14. It can occupy the original columns 16 through 32 only. The west group therefore finalizes columns 0 through 15 and the east group finalizes columns 32 through 18. Both read their full tile shapes and allow protrusion into the exact same two seam columns 16 and 17. West-order seam digits refer to (16,17); east-order digits refer to (17,16).

For a tested height h, both sides use anchors from measured rows 0 through h−1 and retain both protruding rows h and h+1. A completed height-16 cap restricts to this model at every h from 1 through 16 by deleting tiles whose top is at least h. The removed tiles occupy no measured cells. At each row, the seam entries on the two sides must have at most one contribution per cell. Each measured seam cell must be either uncovered or covered exactly once according to its prescribed hole pattern. The two protruding rows need only disjointness. Two nonoverlapping half-packings passing these conditions form a valid h-row open strip.

The binary envelope starts with RSC1. Each of five sections has an unsigned little-endian base-128 length prefix. The sections are the four-way MDD node table, one-column supersets, reflected two-column join records, 16 four-hole height tags, and 13,744 five-hole height tags. A tag in 1 through 16 must give a verified empty join at that height. Tag 17 must pass the explicit full-height join and enter the enumerated survivor list. No choice of tag is accepted on its own.

The verifier reads only the binary envelope and the two frozen mask inputs. It independently regenerates the complete normalized cap families from all ordered cells in each 16-by-16 corner and tests every candidate. It checks table bounds, child-level synchronization, acyclicity, lexical record uniqueness, exhaustive physical NFA inclusion, every numeric seam comparison and all cap outcomes. Each steps table entry overapproximates one complete physical column image. The six retained cases have a separate exact constructive interface replay in symbolic_interfaces.py.

    python verify_split.py output/split-five.rsc.zlib old.json lifted.json output/verified-split.json
    python split_caps.py result.json old.json lifted.json output

The complete packet, including all untrusted height tags and framing, is 179,284 bytes raw and 125,473 bytes with DEFLATE. It contains 30,305 retained nodes, 5,049 one-column inclusions and 527 seam comparisons. The independent finite verifier checks 92,873 distinct recursive physical inclusion obligations and 1,813 seam-subproblem pairs. The compressed packet SHA-256 is 50759d8fe2d5c594b888e605c750c0c2acd46db650adaae3b4b66ea00d7553ff.

Decoding, global table coverage, the anchor split, corner-mask prerequisites, and the prefix restriction still need a Lean assembly. The located small kernel control checks two concrete column obligations. A separate fixed-height run at 16 reproduces all survivor indices without per-candidate hints and needs 883,684 raw certificate bytes.
