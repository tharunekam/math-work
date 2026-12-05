 # New-width primitive neutral-row candidate search

Frozen scoped checkpoint 3a1413625c4656e7997bd154289983763a332654; parent a3289b66ed180d4eceab5be226c11a175bdf00ac. Every neutral row partitions into inclusion-minimal neutral rows: if it is not minimal, remove a nonempty proper neutral subset, and the remainder is neutral; induction on cardinality gives the partition. Subsets preserve the original slot disjointness and forest property, so a complete primitive catalogue suffices for physical cap construction. The expanded exact integer MITM enumerates both directions; on complete poles it retains only inclusion-minimal rows and checks exact decomposition of every raw neutral mask and of prior compatible rows. On truncated poles it retains all discovered compatible rows and the old library. Rational checks validate every retained row, and four independent rational Cartesian-product controls compare the primitive sets. The existing rollback DLX chooses the least-supported remaining slot and checks physical acyclicity. No formal exclusion follows from any solver status in this packet. Exact candidate and 48-case replay, if present, are retained; no canonical proof/checker acceptance or publication is asserted.

Results: 

[
  {
    "command": [
      "/home/runner/work/math-work/math-work/.venv/bin/python",
      "cleanup/mo316208-upper-cap-support-998114cb/cap-search/row-dlx/primitive_pole_mitm.py",
      "98",
      "20",
      "30",
      "5",
      "--out",
      "cleanup/mo316208-upper-cap-support-998114cb/cap-search/successor-20261205t1419z/C98-core5-s20-z30",
      "--binary",
      "row_dlx"
    ],
    "exit_code": 0,
    "elapsed": 150.937110281,
    "status": "BUDGET",
    "rows": 100784,
    "base_rows": 2124,
    "all_poles_complete": false,
    "rows_by_arity": {
      "3": 507,
      "4": 1617,
      "5": 2840,
      "6": 5371,
      "7": 8496,
      "8": 12440,
      "9": 15227,
      "10": 16110,
      "11": 14166,
      "12": 10702,
      "13": 6874,
      "14": 3715,
      "15": 1703,
      "16": 739,
      "17": 237,
      "18": 39,
      "19": 1
    },
    "exact_upper_verified": false,
    "cap_full_replay": false,
    "formal_exclusion": false
  },
  {
    "command": [
      "/home/runner/work/math-work/math-work/.venv/bin/python",
      "cleanup/mo316208-upper-cap-support-998114cb/cap-search/row-dlx/primitive_pole_mitm.py",
      "98",
      "14",
      "24",
      "3",
      "--out",
      "cleanup/mo316208-upper-cap-support-998114cb/cap-search/successor-20261205t1419z/C98-core3-s14-z24",
      "--binary",
      "row_dlx"
    ],
    "exit_code": -9,
    "elapsed": 155.679440633,
    "status": "INTERRUPTED_OR_ERROR_NO_RECEIPT",
    "formal_exclusion": false,
    "exact_upper_verified": false,
    "cap_full_replay": false
  },
  {
    "command": [
      "/home/runner/work/math-work/math-work/.venv/bin/python",
      "cleanup/mo316208-upper-cap-support-998114cb/cap-search/row-dlx/primitive_pole_mitm.py",
      "106",
      "20",
      "30",
      "5",
      "--out",
      "cleanup/mo316208-upper-cap-support-998114cb/cap-search/successor-20261205t1419z/C106-core5-s20-z30",
      "--binary",
      "row_dlx"
    ],
    "exit_code": -9,
    "elapsed": 155.775128897,
    "status": "INTERRUPTED_OR_ERROR_NO_RECEIPT",
    "formal_exclusion": false,
    "exact_upper_verified": false,
    "cap_full_replay": false
  },
  {
    "command": [
      "/home/runner/work/math-work/math-work/.venv/bin/python",
      "cleanup/mo316208-upper-cap-support-998114cb/cap-search/row-dlx/primitive_pole_mitm.py",
      "106",
      "14",
      "24",
      "3",
      "--out",
      "cleanup/mo316208-upper-cap-support-998114cb/cap-search/successor-20261205t1419z/C106-core3-s14-z24",
      "--binary",
      "row_dlx"
    ],
    "exit_code": -9,
    "elapsed": 156.174474991,
    "status": "INTERRUPTED_OR_ERROR_NO_RECEIPT",
    "formal_exclusion": false,
    "exact_upper_verified": false,
    "cap_full_replay": false
  }
]

Next: Inspect new widths C98/C106 and their exact completeness flags. The earlier C90 core5 exhausted its complete primitive catalogue; C90 core3 was budget-limited. These new widths preserve the mod-8 phase while adding residual slots. Do not repeat unchanged models. If a cap is found, independently verify all 48 paths and the full original with the unchanged checker; otherwise investigate adaptive primitive row generation. No truncated or budget-limited result is an unrestricted exclusion.
