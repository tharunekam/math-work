# Individual residue tests at every cubic price

`HereditaryFailureMoment.product` passed native Lean 4.33.1 with warnings fatal; see the four-module receipt at c3d10471f1ba2d08c92cfa44c9a02af6a8e27820. It bounds a product of actual sitewise tests while allowing different failed prime conditions at every site.

`SoftPaletteZero.lean` takes an integer lower bound W for that product at individual sites. If the full product denominator times W exceeds (8D+10) times the independent upper budget, it excludes every row of cubic price D as soon as its site count reaches the joint modulus. Taking a finite test panel satisfying that inequality for each D gives an eventual strict count-cube bound at every D. This version does not require any one residue condition to hold on the entire site set.

`CountCubicTendsto.lean` states the direct real-variable implication from all eventual cubic count bounds to ordinary convergence to zero. `IndividualPaletteUpstream.lean` gives this stronger endpoint for both the global covering palette condition and the individual-site condition, against the original `NtupleCondition` and positive-interval `Set.ncard`. The source of these additional wrappers is staged for the pinned checker; their receipts are separate from the verified physical moment. The main problem remains the unrestricted class where all these arithmetic tests can have small loss.
