# Resumable depth-15 cubic deadline search

The 15-term strictly increasing row

    0 1 8 31 48 134 169 258 446 660 671 1130 1448 1865 2254

has 680 distinct unordered triple sums with repetition. Its maximum a_i/i³ is 1865/2744, attained at index 14. The depth-14 uniqueness certificate gives the lower bound 405/686. The search below tests intervening rational deadlines by minimizing exactly.

Compile and run from this directory:

    c++ -std=c++17 -O3 -march=native -Wall -Wextra depth15_seed.cpp -o depth15_seed
    python depth15_search.py --state depth15-run.json

For a short run add --count 25. A state file can be copied from the most recent receipt before continuing. Each completed seed is checkpointed with a temporary-file rename. The source runs one native process at a time.

The Python driver generates every increasing normalized B₃ five-term row strictly below the witnessed initial deadline and orders them by a reproducible SHA-256 key. Every potential improvement has one such prefix. The C++ search fixes that prefix and exhausts all legal increasing completions subject to the current upper bound using the old-triple-sum occupancy predicate documented in Depth14Optimal.md. An improved witness can only reduce the bound; a subtree searched earlier cannot contain a row cheaper than the new incumbent. Every recorded witness is checked directly against all unordered triple sums in Python. The receipt only establishes complete optimality if next_seed equals seed_total. Intermediate receipts document exactly how much of the partition was exhausted and the best verified upper witness.

The hosted search resumes the first 80 locally exhausted seeds, ending with the 169/256 witness in receipts/depth15-progress.json. Depth15HostedRequest.json freezes the input hashes and assigns the remaining 38,610 seeds to four disjoint contiguous ranges. The work-branch workflow w48-depth15-search.yml gives each range up to 75 minutes per invocation. Each runner pushes only its own checkpoint after at most four minutes of work or immediately upon finding a better witness. Concurrent commits use ordinary fast-forward pushes with bounded fetch/retry. Final aggregation validates the witness, checks that all intervals abut the local prefix and one another, and writes receipts/depth15-exhaustive.json only if all 38,690 seeds have been covered. A further bounded invocation, if needed, resumes durable shard offsets by incrementing trigger in the request file.
