# Reproducing the 66-witness candidate

Use Node with the literal generator in this directory. Create an `inputs` directory containing the original objects listed below. With the branch available locally, run `git cat-file blob <object> > inputs/<filename>` for each row.

| Filename | Git blob |
| --- | --- |
| old19.lean | c0e7acef16b8fb9d3ab9ed17a4158b0d612e7028 |
| fixture.json | e162822112ab0fdbd33f63186889384d7b800bb1 |
| clip-sound.lean.inc | 4e18f06861bea11b85d047a1bc74cde50598c264 |
| witnesses-00-09.jsonl | 02e8813d77824725664a72f613edacd14ecfd830 |

Run `node emit-66.mjs inputs generated.lean`. The generator returned 170,215 bytes, SHA-256 `0114c7ad89c796bad4c1766962673fdde9ead373bd83d628aebb557b87399703`, with stride 8,952,879,122,460, bitmap width 11,170, depth 14 and 54 group-complement masks. A Linux byte comparison against the immutable candidate and all four input Git checks passed. The original per-file Lean stock checker for this candidate is run 48171283985. It pins the separately accepted reduction blob 0157684385578417e6d6891a8e007ca78f0be708.
