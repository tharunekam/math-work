# Exact-cover search for the five-path upper cap

The row catalogue is exactly that of the pinned four-row CP-SAT model. Its integer-midpoint choices are all enumerated neutral rows of three or four distinct directed arcs. Its only crossing is one arbitrary neutral four-edge row with the prescribed direction. Several disjoint rows can share an integer midpoint. Caps requiring other row sizes or reverse crossings are outside this search.

Each free outgoing and incoming high slot is a primary exact-cover column. A final primary column is present in all and only the odd quartet rows. A row covers its tail columns followed by its head columns, and optionally the quartet column. The serialized solver input also stores its ordered directed pairs of already-contracted component IDs.

After the low4 splice, every fixed component is a directed path, including singletons. The only available outgoing slot of a component is its tail, and the only incoming slot is its head. Exact cover gives them degree at most one throughout the search and covers them at completion, with exceptions exactly the five physical starts and five ends. The current real directed graph therefore consists of paths and possibly cycles. Joining different undirected components adds a directed edge between two paths. Joining the tail and head of the same connected component closes a directed cycle. The rollback disjoint-set forest applies this test to every edge of the candidate row, including edges later in the same row. It also handles an already complete source-to-exit component; it has no free slot. At a completed forest the finite graph covers all vertices by exactly five terminal paths, with arbitrary routing. Conversely any allowed five-path cover survives these checks in every row order.

The native program uses Algorithm X with dancing links and selects the smallest remaining column. Seed 0 preserves the original row order. A positive seed shuffles initial row order once using the recorded native build. The search stops at the first exact cover. The Python runner independently checks rational row sums, the single quartet and all slot equalities, then calls the established degree, physical-routing and 48-base replay. A wiring outside the archived 30 is recorded as a physical upper witness only. The runner always retains the candidate for inspection before replay.

Build and operate from the workspace root.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -pedantic cap-search/row-dlx/row_dlx.cpp -o cap-search/row-dlx/row_dlx
python cap-search/row-dlx/run.py 90 0 10 --build-only --out cap-search/row-dlx/controls/C90
python cap-search/row-dlx/check.py
```

A search uses the same runner without `--build-only`. Options `--seconds`, `--nodes`, `--seed`, and `--core` control the search budget, node cap, row order and fixed correction. Zero nodes means no node limit. The generated problem, source and input hashes, slot-label and component arrays, and search result are saved beside the specified output prefix. FOUND requires downstream replay. BUDGET gives no negative result. EXHAUSTED means the implemented finite row catalogue and acyclicity test returned no cover, subject to independent review; the receipt always leaves formal-exclusion and full-problem claims false.

The C90 build-only control matches the frozen baseline row hash and all eight compared model statistics. The independent small-graph test enumerates all row subsets and traverses directed paths to compare with the native search. Neither control searched C78 or C90.
