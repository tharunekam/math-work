# Refining the remaining sparse-half cells

The historical W160 computation enumerates extreme feasible halves at each endpoint, uses coordinate descent to propose joint policies, and verifies positive integer mixtures by exact inequalities. This research implementation retains that construction and independent endpoint and weighted pair checks. It searches beyond the historical depth cap when each integer midpoint is still representable. Floating pricing and simplex bases propose mixtures. Integer arithmetic selects exact masses on active constraints and verifies every final capacity and weighted edge bound.

A typical research command is `node search.mjs 171 candidate.json 2 75 255`. Output records every historical certified leaf and reports the unresolved leaves separately. A partial tree adds no new whole simplex until all its leaves have passed the separate replayer. The 951 completed record remains in the sibling proper-leaf-950 folder.
