# The rank-21 minimum for the nine-point prefix

For all increasing ordinary B₃ rows with first nine points `[0,6,14,23,47,68,120,252,324]`, the exact minimum of max aᵢ/i³ at length 21 is **5284/4913**. No tenth point is prescribed. The attaining row `[0,6,14,23,47,68,120,252,324,540,725,1513,1930,2779,3532,4370,5284,6097,7145,8294,9358]` has 1,771 distinct unordered triple sums. Its seventeenth entry attains equality.

At a strictly smaller rational price, the $i$th point must be at most ⌊(5284 i³−1)/4913⌋. Exactly 284 tenth entries are compatible with the prescribed prefix and this cap. The complete enumeration exhausted 819,944 twelfth-rank subtrees and visited 1,044,650,353 nodes from rank 12 downward. None reaches rank 21 under the strict cap. The general whole-row witness remains an upper bound without the prescribed prefix. The new lower bound is a native computation, with a supplied deterministic replay and per-fiber counts.

Run `node verify_twentyone_prescribed_nine.mjs`. The driver first recomputes all legal tenth entries by independently enumerating triple sums, then starts the previously committed exact bitset checker for each. The procedure takes substantial CPU time. The companion JSON supports restart by manually replaying a single tenth entry with `node verify_twentyone_prescribed_ten.mjs X`.
