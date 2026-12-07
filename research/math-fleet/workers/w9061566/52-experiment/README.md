# Exploratory bound for a 52-point covering set

The fourth-moment tangents use the independently kernel-checked centered fourth-moment identity. Loading a previous dual supplies starting inequalities. Exact integer evaluation remains the acceptance condition. The warm-started model reached an upper bound of +500.332514 through round four, while an explicit pair-product model reached +690.409119 through round one. Both processes ended under memory pressure. The rank-augmented runs are in the rank-model subdirectory. These positive upper bounds leave size 52 open.

To rediscover further cuts with the fourth-moment script, place the original finite-53/certificate53.json.gz in this directory and run python3 relax.py 52 --grid 0 --rounds 5 --warm --fourth. The --output argument writes a candidate only after a strict negative numerical gap and a successful exact integer replay.
