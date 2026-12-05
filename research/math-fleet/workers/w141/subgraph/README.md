# A 35-configuration proof for the bounded Erdős 64 step

A graph that realizes a partial configuration also realizes each of its subgraphs. The existing Lean lemma `realizes_relabel` proves this for any injective list of vertex names that preserves the recorded edges. Of 57 partial configurations in the original certificate, 35 suffice after allowing a successor to contain a smaller, already refuted configuration. Each reference points to an earlier refutation in the emitted source.

The standalone file contains 234 forbidden-neighbor paths, 293 cycles and 290 transitions. The independent source decoder checked all of them against the Lean literals and accounted for every allowed set of neighbors. The stock linter recognized the exact target. Eight isolated Lean 4.33.1 kernel probes also passed, including the row with 232 allowed sets of neighbors. The command, dependency revisions and outcomes are recorded in `../checker/numeric-47513299867.json`. The official result for the entire theorem is tracked in `../STATE.json`.

To reproduce from the worker directory, use these commands.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror cert/subgraph_covers.cpp -o /tmp/w141-subgraph-covers
python cert/collect_subgraph_embeddings.py cert/quotient-0.json /tmp/w141-subgraph-covers /tmp/w141-embeddings.json
python cert/minimize_subgraph_cover.py cert/quotient-0.json /tmp/w141-embeddings.json /tmp/w141-cover.json
python cert/assemble_subgraph.py cert/quotient-0.json /tmp/w141-cover.json /tmp/w141-subgraph.lean /tmp/w141-subgraph-audit.json
cmp /tmp/w141-subgraph.lean subgraph/proofs/Erdos64.erdos_64.R4.H1.R1.H1.R1.H1.lean
```
