# Balanced complete-cover palette descent with unequal tag quotas

Pinned input: 48ed53cce6b865563273aca02733afe8379f1066, complementary-slot-results.json. The prior complementary-slot construction imposes equal quotas. Here each point may move to another point in the same permitted CRT coset, or in a second experiment to any occupied same-color tag provided every tag remains nonempty. No thinning or unbalanced color sizes. Candidate points are all permitted coset points enumerated in a disk of squared radius ceil(1.5 times prior height); integer offsets bounded by 2 sqrt(H/P)+3 suffice since original representatives lie in that disk. Both searches use 12000 deterministic proposals per scope. Acceptance is strict palette reduction or equal palette and strictly reduced moved-point norm. All pair counts include all mixed pairs. Result is heuristic, not a global optimum. Same-worker separately written BigInt recount verifies disjointness, all oriented residue memberships, every block coverage, complete histogram, gcd and quotas. No Lean or official root check of experiment.

{
  "scopes": 15,
  "pairCount": 130944,
  "entries": 12226,
  "slotChecks": 13888,
  "primitive": 30,
  "improved": 23,
  "variableBetter": 4,
  "summaries": [
    {
      "blocks": [
        [
          5,
          13
        ],
        [
          41,
          53
        ]
      ],
      "n": 8,
      "fixed": {
        "initial": 28,
        "palette": 28,
        "gcd": 1,
        "minQuota": 2,
        "maxQuota": 2,
        "accepted": 0,
        "attempted": 1136,
        "height": 86993
      },
      "flexible": {
        "initial": 28,
        "palette": 28,
        "gcd": 1,
        "minQuota": 2,
        "maxQuota": 2,
        "accepted": 0,
        "attempted": 4439,
        "height": 86993
      }
    },
    {
      "blocks": [
        [
          5,
          13
        ],
        [
          41,
          53
        ]
      ],
      "n": 16,
      "fixed": {
        "initial": 80,
        "palette": 72,
        "gcd": 1,
        "minQuota": 4,
        "maxQuota": 4,
        "accepted": 1,
        "attempted": 1011,
        "height": 183545
      },
      "flexible": {
        "initial": 80,
        "palette": 76,
        "gcd": 1,
        "minQuota": 4,
        "maxQuota": 4,
        "accepted": 1,
        "attempted": 4165,
        "height": 249930
      }
    },
    {
      "blocks": [
        [
          5,
          13
        ],
        [
          41,
          53
        ]
      ],
      "n": 32,
      "fixed": {
        "initial": 197,
        "palette": 186,
        "gcd": 1,
        "minQuota": 8,
        "maxQuota": 8,
        "accepted": 2,
        "attempted": 1071,
        "height": 524978
      },
      "flexible": {
        "initial": 197,
        "palette": 186,
        "gcd": 1,
        "minQuota": 7,
        "maxQuota": 9,
        "accepted": 6,
        "attempted": 4101,
        "height": 389960
      }
    },
    {
      "blocks": [
        [
          5,
          13
        ],
        [
          41,
          53
        ]
      ],
      "n": 64,
      "fixed": {
        "initial": 418,
        "palette": 412,
        "gcd": 1,
        "minQuota": 16,
        "maxQuota": 16,
        "accepted": 1,
        "attempted": 1023,
        "height": 731105
      },
      "flexible": {
        "initial": 418,
        "palette": 412,
        "gcd": 1,
        "minQuota": 16,
        "maxQuota": 16,
        "accepted": 1,
        "attempted": 3970,
        "height": 728712
      }
    },
    {
      "blocks": [
        [
          5,
          13
        ],
        [
          41,
          53
        ]
      ],
      "n": 128,
      "fixed": {
        "initial": 909,
        "palette": 905,
        "gcd": 1,
        "minQuota": 32,
        "maxQuota": 32,
        "accepted": 2,
        "attempted": 980,
        "height": 1465000
      },
      "flexible": {
        "initial": 909,
        "palette": 894,
        "gcd": 1,
        "minQuota": 31,
        "maxQuota": 33,
        "accepted": 5,
        "attempted": 4052,
        "height": 1491305
      }
    },
    {
      "blocks": [
        [
          5,
          17
        ],
        [
          73,
          89
        ]
      ],
      "n": 8,
      "fixed": {
        "initial": 32,
        "palette": 28,
        "gcd": 1,
        "minQuota": 2,
        "maxQuota": 2,
        "accepted": 1,
        "attempted": 1010,
        "height": 420616
      },
      "flexible": {
        "initial": 32,
        "palette": 28,
        "gcd": 1,
        "minQuota": 2,
        "maxQuota": 2,
        "accepted": 1,
        "attempted": 4260,
        "height": 420616
      }
    },
    {
      "blocks": [
        [
          5,
          17
        ],
        [
          73,
          89
        ]
      ],
      "n": 16,
      "fixed": {
        "initial": 72,
        "palette": 72,
        "gcd": 1,
        "minQuota": 4,
        "maxQuota": 4,
        "accepted": 0,
        "attempted": 257,
        "height": 611865
      },
      "flexible": {
        "initial": 72,
        "palette": 72,
        "gcd": 1,
        "minQuota": 4,
        "maxQuota": 4,
        "accepted": 0,
        "attempted": 968,
        "height": 611865
      }
    },
    {
      "blocks": [
        [
          5,
          17
        ],
        [
          73,
          89
        ]
      ],
      "n": 32,
      "fixed": {
        "initial": 203,
        "palette": 182,
        "gcd": 1,
        "minQuota": 8,
        "maxQuota": 8,
        "accepted": 8,
        "attempted": 964,
        "height": 1628434
      },
      "flexible": {
        "initial": 203,
        "palette": 182,
        "gcd": 1,
        "minQuota": 7,
        "maxQuota": 9,
        "accepted": 17,
        "attempted": 3899,
        "height": 2012932
      }
    },
    {
      "blocks": [
        [
          5,
          17
        ],
        [
          73,
          89
        ]
      ],
      "n": 64,
      "fixed": {
        "initial": 440,
        "palette": 416,
        "gcd": 1,
        "minQuota": 16,
        "maxQuota": 16,
        "accepted": 3,
        "attempted": 1034,
        "height": 3049826
      },
      "flexible": {
        "initial": 440,
        "palette": 406,
        "gcd": 1,
        "minQuota": 15,
        "maxQuota": 17,
        "accepted": 8,
        "attempted": 4308,
        "height": 3199477
      }
    },
    {
      "blocks": [
        [
          5,
          17
        ],
        [
          73,
          89
        ]
      ],
      "n": 128,
      "fixed": {
        "initial": 912,
        "palette": 910,
        "gcd": 1,
        "minQuota": 32,
        "maxQuota": 32,
        "accepted": 1,
        "attempted": 1051,
        "height": 5653917
      },
      "flexible": {
        "initial": 912,
        "palette": 901,
        "gcd": 1,
        "minQuota": 31,
        "maxQuota": 33,
        "accepted": 6,
        "attempted": 4125,
        "height": 7125946
      }
    },
    {
      "blocks": [
        [
          5,
          13
        ],
        [
          41,
          53
        ],
        [
          101,
          109
        ]
      ],
      "n": 8,
      "fixed": {
        "initial": 48,
        "palette": 44,
        "gcd": 1,
        "minQuota": 1,
        "maxQuota": 1,
        "accepted": 1,
        "attempted": 529,
        "height": 581772049
      },
      "flexible": {
        "initial": 48,
        "palette": 44,
        "gcd": 1,
        "minQuota": 1,
        "maxQuota": 1,
        "accepted": 1,
        "attempted": 494,
        "height": 581772049
      }
    },
    {
      "blocks": [
        [
          5,
          13
        ],
        [
          41,
          53
        ],
        [
          101,
          109
        ]
      ],
      "n": 16,
      "fixed": {
        "initial": 144,
        "palette": 144,
        "gcd": 1,
        "minQuota": 2,
        "maxQuota": 2,
        "accepted": 0,
        "attempted": 870,
        "height": 1520654210
      },
      "flexible": {
        "initial": 144,
        "palette": 144,
        "gcd": 1,
        "minQuota": 2,
        "maxQuota": 2,
        "accepted": 0,
        "attempted": 6639,
        "height": 1520654210
      }
    },
    {
      "blocks": [
        [
          5,
          13
        ],
        [
          41,
          53
        ],
        [
          101,
          109
        ]
      ],
      "n": 32,
      "fixed": {
        "initial": 328,
        "palette": 296,
        "gcd": 1,
        "minQuota": 4,
        "maxQuota": 4,
        "accepted": 3,
        "attempted": 390,
        "height": 2699380525
      },
      "flexible": {
        "initial": 328,
        "palette": 296,
        "gcd": 1,
        "minQuota": 4,
        "maxQuota": 4,
        "accepted": 5,
        "attempted": 3084,
        "height": 2699380525
      }
    },
    {
      "blocks": [
        [
          5,
          13
        ],
        [
          41,
          53
        ],
        [
          101,
          109
        ]
      ],
      "n": 64,
      "fixed": {
        "initial": 812,
        "palette": 724,
        "gcd": 1,
        "minQuota": 8,
        "maxQuota": 8,
        "accepted": 8,
        "attempted": 581,
        "height": 5889565466
      },
      "flexible": {
        "initial": 812,
        "palette": 735,
        "gcd": 1,
        "minQuota": 7,
        "maxQuota": 9,
        "accepted": 21,
        "attempted": 4265,
        "height": 4752992765
      }
    },
    {
      "blocks": [
        [
          5,
          13
        ],
        [
          41,
          53
        ],
        [
          101,
          109
        ]
      ],
      "n": 128,
      "fixed": {
        "initial": 1710,
        "palette": 1710,
        "gcd": 1,
        "minQuota": 16,
        "maxQuota": 16,
        "accepted": 0,
        "attempted": 601,
        "height": 8496736965
      },
      "flexible": {
        "initial": 1710,
        "palette": 1693,
        "gcd": 1,
        "minQuota": 15,
        "maxQuota": 17,
        "accepted": 3,
        "attempted": 4672,
        "height": 8860112500
      }
    }
  ]
}
