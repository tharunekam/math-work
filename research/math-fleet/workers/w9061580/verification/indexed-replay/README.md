# Direct lookup for initial clauses

Computing a clause from its ordered four- or five-tuple avoids initializing the replay from a list of every clause. Each tuple is checked for strict increase before inclusion. The soundness argument works with arbitrary lookup tables. The compact variant reconstructs tuples by the binomial recurrence. An independent exhaustive comparison matched all 4,368 tuples and all 19,657 initial clauses, including the symmetry unit, to the original CNF in its exact order.

Pinned Lean 4.33.1 checked the semantic translation to the canonical 15-point problem and the exact masks after the first 1, 4, 16 and 48 learned rows using kernel reduction. The prefix equalities depend only on propext. The logs record the individual theorem checks. The full direct-index proof still needs a final kernel and stock verdict. Inputs are the worker's canonical proof, the matching parent reduction, and the recorded generator scripts.
