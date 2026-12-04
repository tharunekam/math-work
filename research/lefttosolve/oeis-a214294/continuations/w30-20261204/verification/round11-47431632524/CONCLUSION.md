# Isolated integration, round 11

[
  {
    "profile": "upper-stack",
    "passed": false,
    "axiom_declarations": 0,
    "artifact": 15894355162,
    "commands": [
      {
        "module": "UpperStack",
        "exit": 137,
        "seconds": 106.52360847900002,
        "peak_kib": 14863748
      }
    ]
  },
  {
    "profile": "wcf-seam",
    "passed": true,
    "axiom_declarations": 2,
    "artifact": 15893494131,
    "commands": [
      {
        "module": "AuditWCFSeam",
        "exit": 0,
        "seconds": 3.472133265000025,
        "peak_kib": 7188532
      },
      {
        "module": "WCFSeamIsolated",
        "exit": 0,
        "seconds": 3.7727153799999655,
        "peak_kib": 7211216
      }
    ]
  },
  {
    "profile": "physical-stack",
    "passed": true,
    "axiom_declarations": 5,
    "artifact": 15893324209,
    "commands": [
      {
        "module": "AuditPhysicalStack",
        "exit": 0,
        "seconds": 3.7234087550000083,
        "peak_kib": 7189752
      },
      {
        "module": "PhysicalStack",
        "exit": 0,
        "seconds": 5.326526199,
        "peak_kib": 7238296
      }
    ]
  },
  {
    "profile": "shared-c09",
    "passed": true,
    "axiom_declarations": 6,
    "artifact": 15891599020,
    "commands": [
      {
        "module": "AuditSharedC09",
        "exit": 0,
        "seconds": 2.469951954999999,
        "peak_kib": 7182544
      },
      {
        "module": "WCF16B2SharedC09",
        "exit": 0,
        "seconds": 27.567219179000006,
        "peak_kib": 11389376
      }
    ]
  },
  {
    "profile": "corner-signatures",
    "passed": true,
    "axiom_declarations": 9,
    "artifact": 15893408798,
    "commands": [
      {
        "module": "AuditCornerSignatures",
        "exit": 0,
        "seconds": 2.369449086000003,
        "peak_kib": 7180984
      },
      {
        "module": "CornerSignatures",
        "exit": 0,
        "seconds": 4.322474353000018,
        "peak_kib": 7415348
      }
    ]
  },
  {
    "profile": "diagonal-local",
    "passed": false,
    "axiom_declarations": 0,
    "artifact": 15893483737,
    "commands": [
      {
        "module": "DiagonalLocal",
        "exit": 1,
        "seconds": 5.22552096199999,
        "peak_kib": 7211932
      }
    ]
  }
]

UpperStack exited 137 at 14,863,748 KiB peak RSS without compiler diagnostics. Its components are now checked separately to isolate proof elaboration costs. DiagonalLocal has only two invalid rw uses of a proposition proof; these are repaired with simp only and are being rechecked. All artifacts here were downloaded by exact ID and their ZIP SHA256 was verified before archival. The canonical full theorem is not yet proved or submitted.
