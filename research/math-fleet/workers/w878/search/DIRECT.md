# Direct 35-by-35 symmetry transcript

The full C++ run branches on normalized Fin 35 point and line indices, with exactly the fixed positive and negative tail seed of each of the 22 representatives. The unsymmetrized base case fixes no attachments. The ordinary and symmetry-aware decisions use the dead-side predicate and rooted block actions of Sean McLellan’s (Oceanswave’s) 31–34 certificate, extended to a four-vertex excess on each side.

The row root is point 20, incident to column root 26. Heap A on the point-root side has root 20. Its successive levels are line 24–25, point 16–19, line 16–23 and point 0–15. The line-root B has successive levels line 26, point 21–22, line 27–30, point 23–30 and line 0–15. Excess vertices are 31–34 on each bipartite side. Swapping which endpoint is distinguished as point transposes the input relation; the positive witness records that possibility by its own `flip` field. The generator needs no preliminary transpose. A directed decision `split p l` always selects input row p and column l. The bit at offset `4*i+j` records the incidence of point 31+i with line 31+j.

The unconditioned direct run explored 81,184,334 decision-tree nodes, including 40,591,546 dead leaves and 632 cubic completions. It used 12,711,018 symmetry split nodes across all 22 masks. These totals are recorded per mask in `sym-enumeration.json`. The independent attachment-canonical enumeration has a different leaf multiplicity because it identifies a different collection of labels. It independently produces the same six nonempty mask classes.

Run one fresh proof trace with

```sh
c++ -O3 -std=c++17 sym_search.cpp -o sym_search
./sym_search 4458 0 sym-4458
python sym_render.py 4458 sym-4458.tokens
python pack_sym.py 4458 sym-4458.tokens --witness ../models/sym/mask-4458.witnesses.jsonl --json packet-4458.json --lean Packet4458.lean
python shard_proofs.py packet-4458.json Glue4458.lean
```

For large outputs, `python sym_stream.py ./sym_search 4680 sym-4680` writes the gzip token stream and raw model rows atomically after completion. The binary preorder uses one unsigned little-endian 16-bit token per raw node. The independent reader recomputes every selected automorphism and exclusion update and checks any serialized model against its actual adjacency state. The packer changes raw positive markers into a checked model index, partitions the preorder into bounded fragments, and replaces fragment roots by references. Every fragment boundary carries the packed initial adjacency and exclusion matrices `adjP, adjL, forbP, forbL` in order. Each matrix has 35 bits in each of its 35 rows. Only running the Lean kernel on the complete acceptance theorems establishes the final formal claim.

The optional reroot experiments are separate from the unconditioned 22-case run. `reroot` searches for a fully determined radius-four rooted ball with nonmatching tail. `excess` uses the number of collinear pairs among a center's four excess vertices. Enabling either redirects branches to other mask classes and requires a Lean proof of the corresponding transport implication. The default run uses only the ordinary and symmetry certifier opcodes.
