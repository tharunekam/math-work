# Branching phases along the eastern row

If the singleton center has a period `p>0` from some time onward, fix any clock phase and any interval of `p` consecutive eastern prefix depths. At one of those depths a single recurrent spatial prefix, read only at that phase, has both one-cell extensions at arbitrarily late times. To find that depth, take two fixed recurrent extensions from the existing `each_phase` theorem and locate their first different bit.

This yields a dichotomy. Either two distinct clock phases have such forks together at arbitrarily large depths, or, beyond a fixed depth, each depth has exactly one forking phase and the phases repeat a permutation of all `p` residues. The second statement follows from the sliding intervals: each length-`p` interval contains all `p` phases, so a unique phase assignment admits no vacancy or repeated residue. Sliding one place forces the entering residue to equal the departing residue.

The independent finite check covers all 126125 partial single-phase assignments through `p=6` and 409112 one-place extensions of the 46233 permutations through `p=8`. Both structural statements concern a hypothetical periodic center. The stock-kernel receipt establishes formal acceptance when available.

The sponsor's `Rule30PhaseCensus.phase_fork_budget` bounds a supplied finite collection of space-time fork pairs whose ages are separated by the candidate period. The one-cell forks here are found in every width-`p` interval for each phase and describe recurring extensions at a fixed eastern prefix. [Sponsor phase-fork budget](https://github.com/WolframInstitute/Rule30PrizeKit/blob/b388c9f17e1091323cd7f8d31d58ca67730a2c6e/lean/Ruliology/CellularAutomata/Rule30Certificates/PhaseCensusForks.lean)
