# Gap 112 import and memory review

Removing `import Mathlib` from the proof leaves the same transitive import in the official check. The target reduction itself imports the whole library, and the catalog linter requires that reduction's module as the proof's first import.

| File | Source evidence |
| --- | --- |
| `reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.lean` | The target reduction explicitly imports `Mathlib` on line 2. Git blob `3c13ae02855a990d0a05c3d0dac4b8d1aaae58c6`. |
| `reductions/Green14.W_3_15.R1.H1.R1.H2.R1.lean` | Its parent also imports `Mathlib` on line 2. Git blob `b9169c32e794034c197ca9dca3be91a88f1ba81d`. |
| `reductions/Green14.W_3_15.R1.H1.R1.lean` | The next ancestor imports `Mathlib` on line 2. Git blob `2c0a6376e4d2cce51693752cfa4972e207118cfc`. |
| `reductions/Green14.W_3_15.R1.lean` | Root reduction imports `FormalConjectures.GreensOpenProblems.«14»`. Git blob `0606a2112a68884673db272b1bc8ec28829c34e0`. |
| `FormalConjectures/GreensOpenProblems/14.lean` | Line 18 publicly imports `FormalConjecturesUtil`. Git blob `5722a99ac326d0c33b5e1585d23860ff07a61603`. |
| `FormalConjecturesUtil.lean` | Line 18 publicly imports `Mathlib`. Git blob `3ef5aa095bc3148f063574f108e2d42f51513ff7`. |
| `tools/lint.py` | Lines 321–330 require the target reduction module as the first import and restrict further imports to Mathlib modules. |
| `tools/check.sh` | Lines 42–52 prepare and build that target module. The script appends a root-qualified target guard before running the submission. |

The corrected endpoint's measured peak was 6,820,892 KiB, approximately 6.50 GiB. That run elaborated endpoint lemmas and a finite blank-mask check in addition to importing Mathlib. The foundation's 7,675,420 KiB peak, approximately 7.32 GiB, includes its entire generic prefix. These measurements cover complete invocations. Neither identifies the cost of imports alone.

For an isolated computational benchmark, the state, fixed bit operations, packed hints and Boolean search can be checked using their core dependencies. That can measure the cost of a terminal without loading the entire catalog. A minimal-import benchmark has a different memory baseline from the official endpoint verification. Its timing and successful Boolean result must be reported separately from acceptance of `OMA.solution`.
