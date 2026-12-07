# Partitioned skyline search

The frozen checkpoint retains 580,000 visited nodes for each of twelve 198-square inventories. Its 6,960,000 nodes are counted once. The twelve original depth-first workers are retired at that checkpoint. Search now proceeds in 718 disjoint root-choice intervals.

For an active root child, its parent has already advanced the cursor. That interval retains its full descendant stack and truncates the root choice list immediately after the active choice. For each later root choice i, the search starts with the frozen root alone, retains its ordered choices through i, and sets its cursor to i. Upon returning from that one choice, its cursor equals the retained list length and the root closes. An earlier exhausted choice stays exhausted. A cached choice excluded by a proven boundary margin exhausts its own interval immediately. The retained indices use the exact original ordering.

Each partition starts its own node and pruning counters at zero. The complete accounting is the frozen node count plus the sum of post-partition nodes. An impossibility conclusion for an inventory requires exhaustion of every delegated interval and every earlier root choice. Any complete candidate is replayed cell by cell.

The reference enumeration agreed at 148 frozen frontiers across 37 small inventories. The controls completed 761 resulting subtrees and reproduced all 22 known complete squares with square symmetries enabled and disabled.

The following command starts a selected root choice. Passing its output as the next input resumes that same interval.

```sh
node resume-partition.mjs skyline-frontiers-v4-6960000.json inventory11-choice20.json 11 20 100000
```

The partition and search factories ran in the JavaScript runtime. The command-line file wrapper awaits execution after the native executor reconnects.
