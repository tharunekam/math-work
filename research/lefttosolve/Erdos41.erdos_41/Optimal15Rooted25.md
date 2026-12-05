# Cubic minimax at rank 25 after the fixed optimal fifteen entries

The exact rooted price is 3763/2662. Append 4883, 5843, 8232, 8979, 10543, 12491, 15052, 17025, 19398, 22052. The witness has 2,925 distinct unordered triple sums and attains the cubic deadline at rank 22.

The adaptive triple-mask solver explored 3,636,229 recursive nodes. The independent pair-difference search, held to the strict price throughout, returned successive layer sizes 1, 863, 32,003, 268,699, 795,902, 1,025,471, 538,191, 106,324, 6,880, 156, 0. This verifies optimality conditional on the prescribed 15-point prefix. Run `node optimize_from_optimal15.mjs 25` and `node verify_optimal15_pair_frontiers.mjs` from the problem directory. The integer witness check and every strict level count appear in the accompanying receipt.
