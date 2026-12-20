# Universal twelve-color parents

Every original mask geometry on three- through five-point lines at ranks six through nine passes the 23-pair-loss census and has a physically checked twelve-color assignment. The archived replay validates 272,764 geometries, 15,678,219 color assignments, 148,591,918 intersections and exactly one block on each of 21,275,592 point pairs. All original smaller-support and five-colorable entries are included. Its original enumerator order, all priority uses and the per-1,000-model code digests appear in `original-replay.json`.

The rank-six selector tape addresses the same 4,823 rows as the original W632 indexed archive, in the same order. Each byte chooses a fixed priority for a greedy construction of an actual color word. The native checker reads these assignments back with `E19Packed.Fast.quick 12`. The distribution yields 285,357 physical assignments and 2,721,128 intersecting pairs at rank six. `E19SixUnconditional.original` links the same selected words directly to the full `E19CensusFirst6` geometric class theorem. This geometric linkage and the numerical bank have separate native dependencies.

The exact six- and nine-row candidate child statements for the registered fallback reduction are bound in `E19ExactPartialChildren.lean`. A positive parent model colors every old physical block even after deleting part of a matching. The proof uses only the stated support bound and pair savings for partial families.

Replay any rank with `node check-all.mjs ORIGINAL_MODEL_FOLDER original-replay.json RANK output`. The original source commit is `72dcb59b57adc64d1d728485c065d18789731e6c`.
