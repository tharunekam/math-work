# Replaying the negative-deficit cases

Run `node verify-negative-cases.cjs START END` to check the half-open interval [START, END) of the 351 pointed roots of deficit −2. The ordering is lexicographic in the original zero-based catalogue indices (A,B). The program reconstructs that list and checks its length before use. It emits a separate JSON line immediately after each completed root. Partial receipts only cover the roots explicitly present in them.

The indexed edge solver completed the 24 additional A44 roots in `indexed-one-next-24.json`. Its incidence recursion reached 1,916,345 nodes, with 20,128 complete physical graphs and no solution. Together with the preceding 25 recorded roots, this yields 49 individually reproducible deficit −2 exclusions. The source also supports unrecorded roots that may require longer computation.
