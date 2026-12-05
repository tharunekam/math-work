# Four fixed signs suffice for the H1 chain argument

On the ordered vertices 0 through 15, keep the packet clauses, both monochromatic-chain exclusions and the negations of both joined configurations from the W126 H1 encoding. Retain just the following fixed triple colors in their original order.

| Triple | Color |
| --- | --- |
| (6, 7, 9) | true |
| (3, 4, 5) | false |
| (10, 11, 12) | true |
| (7, 9, 10) | true |

The 35,748 resulting clauses are inconsistent. Thus the three remaining prescribed triple colors can be removed from this finite chain argument. The certificate proves sufficiency of this choice. Minimality remains open in this experiment.

The independent C checker verifies all 26,594 trimmed additions and the final empty clause. The replay script rebuilds the CNF from the original geometric encoder, verifies the four retained signs explicitly and checks the full trace. From this directory on Linux run `python3 verify_four.py ../geometric_cnf.py four-pin.core.lrat.xz /path/to/lrat-check`. The separate full-size Lean source covers the original seven-sign theorem. This research certificate is additional mathematical evidence and has no independent upstream submission status.
