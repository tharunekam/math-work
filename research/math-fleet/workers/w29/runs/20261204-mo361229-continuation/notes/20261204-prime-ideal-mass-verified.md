# Actual number-field prime-ideal mass verified

The pinned Lean 4.33.1 run 47412267538 proves the unconditional limit of the sum of actual prime-ideal norm weights N(p)^(-(1+t)), divided by log(1/t), as t approaches zero from above: the limit is one for every number field.

The proof combines the independently checked finite-prime-support Euler identity with the class-number residue and a summable N(p)^(-2) majorant for the logarithmic remainder. All requested axiom reports contain only propext, Classical.choice, and Quot.sound, and the complete receipt manifest has been independently verified. This discharges the arithmetic number-field pole input; spreading geometric estimates and assembling the general component mass remain necessary for MO-361229.
