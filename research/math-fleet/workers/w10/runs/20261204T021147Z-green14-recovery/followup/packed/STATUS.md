# Packed Green14 replay checkpoint

Work stopped after the coordinator confirmed that minimumnz’s open canonical PR 187285 already contains the exact child and its three siblings. The independent computation is preserved as an audit record. Publication priority belongs to the existing filing.

The width-256 Python replay verified the original search tree in stable breadth-first order. It matched all 718,940 split sites and 718,941 conflict leaves and consumed all 831,407 rank bits. It used 5,642 batches and 31,134 packed sweeps. The identical synchronous single-lane semantics required 3,481,354 sweeps. The width-256 run took 95.07 seconds in this environment. Its exact width-64 projection requires 108,702 packed sweeps. These are native Python measurements. Packed lane-to-frontier soundness and pure Lean kernel execution were unfinished when the duplicate was discovered.

`breadth_manifest.cpp` reorders the verified scalar rank data. `child1-bfs.rank` contains the resulting 103,926-byte payload. `replay.py` performs packed arithmetic-progression propagation and rank decoding. `breadth-levels.json`, `width64-pilot.json` and `width256-full.json` record the checked coverage and costs. The optional node-by-node reference `child1-bfs.nodes` can be regenerated from the original rank stream and raw split hints.
