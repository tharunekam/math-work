# Degree-46 proper-subfield census

This stage computes every admissible restriction to GF(2^23) and verifies all negative six-input field witnesses, all surviving maxima, and exact coverage of the entire unit group. It is a prerequisite for counting the degree-46 orbits. Twelve independent search jobs partition the ordered unit Frobenius orbits by their index modulo twelve. The independent checker reassembles a strictly ordered union and verifies every unit residue. Regression checks at degrees 6, 8 and 11 compared the seven-way partition against the original complete search, with exact equality in all 6, 16 and 176 rows respectively.

[Search workflow](../../../../../../.github/workflows/w104-degree46-base.yml) · [Independent aggregate](combine-base.py)
