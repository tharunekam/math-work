# Corrected finite five-mark example

The live Erdős 30 agent brief read on 2026-12-04 quotes an earlier note with A={0,1,4,9,11} and an incorrect positive-difference list. Direct subtraction gives

    Delta+(A) = {1,2,3,4,5,7,8,9,10,11}.

In particular 9-4=5 is present and 6 is absent. For M=21, the empty antipodal class is {6,15}, while {10,11} is doubly selected. The earlier B={0,1,4,9} hole classes {2,6,7,10} and extension distances from 11 with classes {10,10,7,2} remain correct.

This correction was found in the independent collision-graph lane. It does not change the qualitative counterexample to automatic perfect-difference-set completion. FiniteSidonChecks.lean records exact finite statements for strict ordering, injectivity of positive differences, the corrected difference set, and the failure of all 21 residues to extend B to an indexed cyclic Sidon set of five distinct marks. An actual five-element Sidon extension would have the tested injective indexed difference property, so its failure is sufficient.

Formal status at this checkpoint: candidate source; the separate research kernel run must succeed before these statements are described as Lean checked. This finite example is not a counterexample to the asymptotic Erdős 30 root.
