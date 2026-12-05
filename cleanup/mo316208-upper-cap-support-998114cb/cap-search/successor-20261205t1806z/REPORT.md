 # P-adic pruned primitive neutral-row candidate search

Frozen scoped checkpoint ef4d14018d99a95d253bc55eb28d74826a0ded61; parent a3289b66ed180d4eceab5be226c11a175bdf00ac. Every neutral row partitions into inclusion-minimal neutral rows: if it is not minimal, remove a nonempty proper neutral subset, and the remainder is neutral; induction on cardinality gives the partition. Subsets preserve the original slot disjointness and forest property, so a complete primitive catalogue suffices for physical cap construction. Iterative unique-maximal p-adic pruning deletes only denominators excluded from every legal zero sum; multiplying by the common denominator and reducing modulo the prime proves the exclusion. The independent exact controls compare 67697 rational assignments in 400 synthetic domains, and the incidence-indexed subset lookup checks each decomposition. The expanded exact integer MITM enumerates both directions; on complete poles it retains only inclusion-minimal rows and checks exact decomposition of every raw neutral mask and of prior compatible rows. On truncated poles it retains all discovered compatible rows and the old library. Rational checks validate every retained row, and four independent rational Cartesian-product controls compare the primitive sets. The existing rollback DLX chooses the least-supported remaining slot and checks physical acyclicity. No formal exclusion follows from any solver status in this packet. Exact candidate and 48-case replay, if present, are retained; no canonical proof/checker acceptance or publication is asserted.

Results: 

[
  {
    "command": [
      "/home/runner/work/math-work/math-work/.venv/bin/python",
      "cleanup/mo316208-upper-cap-support-998114cb/cap-search/row-dlx/primitive_pole_mitm_adic.py",
      "106",
      "20",
      "30",
      "5",
      "--out",
      "cleanup/mo316208-upper-cap-support-998114cb/cap-search/successor-20261205t1806z/C106-core5-s20-z30",
      "--binary",
      "row_dlx"
    ],
    "exit_code": 0,
    "elapsed": 197.972887308,
    "status": "BUDGET",
    "rows": 1136550,
    "base_rows": 3378,
    "all_poles_complete": false,
    "rows_by_arity": {
      "3": 735,
      "4": 2643,
      "5": 4029,
      "6": 8678,
      "7": 15914,
      "8": 28137,
      "9": 44046,
      "10": 66235,
      "11": 92321,
      "12": 121163,
      "13": 144721,
      "14": 155538,
      "15": 147182,
      "16": 121540,
      "17": 86855,
      "18": 53069,
      "19": 27403,
      "20": 11574,
      "21": 3751,
      "22": 875,
      "23": 131,
      "24": 10
    },
    "exact_upper_verified": false,
    "cap_full_replay": false,
    "formal_exclusion": false
  }
]

Next: C106 core5 was previously interrupted before producing a receipt. This distinct configuration uses the p-adic pruning and longer budget, with deterministic lossless packing for oversized files and explicit git failure diagnostics. C98 core3 returned BUDGET with 632884 rows in the previous log; do not repeat it. Check actual completeness and any witness; no unrestricted impossibility follows from incomplete enumeration. If a cap is found, independently replay all 48 paths and the exact official checker.
