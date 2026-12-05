# Sharp starting ages for two fixed monochromatic-run deficits

For the single black seed, let a run of one color have length n and start at time a, with time 0 the initial row. The finite replay and the spatial marker lemmas give the following two statements.

* At every a ≥ 87838 a white run satisfies n ≤ a − 87835. The five white cells starting at 87835 include a three-cell white run at 87837, where the proposed upper bound would be two.
* At every a ≥ 87848 a black run satisfies n ≤ a − 87845. The three black cells at 87847, 87848, 87849 give a counterexample one starting time earlier.

For times at least 117324, both claims follow from the 32-period closure of the low 87868 bits and all-phase markers recorded in deep-prefix-marks.json. For the intervening finite range, the script evolves the low 87932 bits exactly. At an age a it tests offsets i with i+2 ≤ a and i inside the retained register. A marker is the bit pair 0,1 at offsets i,i+2 in that row. Among offsets at least 87835, every age from 87843 through 117355 has at least two white-run markers. Among offsets at least 87845, every age from 87851 through 117355 has at least one black-run marker. The exact generic Lean lemmas white_two_marks and black_one_mark then apply. The remaining few starts are checked directly against the actual center bits in the same autonomous register. Position a holds the center at age a. These cutoffs are sharp for their specified additive constants.

The exact minimal time after which the entire low 87868-bit register has period 32 is also 117324. Its rows at times 117323 and 117355 differ, then its rows at 117324 and 117356 agree, and its deterministic autonomous update propagates that equality.

The finite arithmetic here is checked by a replay program. The kernel gate for numerical block verification is tracked separately. The estimates concern long single-color runs. They do not determine the center's limiting frequency.
