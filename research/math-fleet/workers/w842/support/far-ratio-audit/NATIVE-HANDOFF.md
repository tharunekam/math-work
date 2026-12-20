# Native handoff: weighted occupancy comparison

The original packet at af831fc474270dd9790cda8d7a03ae292d1dbc37 has been natively compiled and freshly imported in run 48144520414, including the predecessor ForwardOccupancy.lean. See occupancy-sum-native-48144520414.json for exact log lines and artifact digest. Both new printed declarations use only propext, Classical.choice and Quot.sound. No Lean source has changed. The two source blob identities match the originals.

This handoff is for owner review of the exact two Lean modules and their reproduction evidence. The original OCCUPANCY-SUM-INTERVAL.md described them as unchecked when written; the later receipt supersedes that status. The bound is the original sufficient slope, not the newer sharp occupancy proposals in PR #787 and its descendants. The list and coefficients must be independent of q. This verifies the weighted comparison and interval rule, not the probabilistic model or entire graph conjecture.

Original constructions and attribution remain with Stacey, Weidl, Ranđelović, @ordinarybob and the contributors recorded by W842. The original author packet remains reachable at fea258d0d031fa157adfb4298331a2049fb63f6e. Independent owner review is required before integration; no official submission or root solved status.
