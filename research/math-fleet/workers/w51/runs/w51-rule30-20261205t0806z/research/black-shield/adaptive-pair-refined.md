# Adaptive reset bound of 169/20

Refining the 37 critical classes of the previous 93/11 partition leaves 1,048,815 classes with maximum width 29. Bellman iteration on 318,319 active classes and 1,936,150 edges gives an integer score V from 0 through 82 satisfying 20 d + V(next) ≤ 169 + V(current). A 20-edge cycle totals 169 ticks. The matching lower bound applies to scores on this finite partition. Each edge has its own concrete completion.

The separate causal prefix traversal compares the score on an input and its actual Rule 30 reset. Its 1,711,092 terminal prefixes cover all 429,496,729,600 forty-bit words with delay at least five. Smaller delays satisfy the bound immediately since 20·4+82≤169. The source, decision diagram, cycle, and complete prefix census are reproducible with `node adaptive-pair-refined.mjs strict-pair-29.json adaptive-critical-lift.json W51BlackPairDelay.lean output`.

The proposed stock Lean declarations relate this law to singleton-center periodicity through a prescribed end-run. They give the deadline floor((169n+82)/20) and exclude a period P with an end-run of length r when 129P+796≤209r. The physical transfer assumes the finite score law. The 20-edge cycle supplies a partition lower bound. A single physical trajectory following that cycle has not been established. The center-column theorem is open.
