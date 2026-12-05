# The full degree-46 unit-circle Frobenius census

Let q = 2²³. Among all permutation exponents on GF(q²) whose restriction to the subgroup of order q+1 is a Frobenius power, exactly three Frobenius orbits have differential uniformity four. They are inverse, Gold with exponent 2²²+1, and the inverse of that Gold power.

CRT allows the base and unit-circle exponents to vary independently. The unit-circle Frobenius orbit has length 46, so fixing that residue to one gives exactly one representative per full orbit. The original class therefore has φ(q−1) = 8,210,080 orbits. Restriction to the base field excludes every failed base exponent by the same six inputs. The twelve-part base census independently checked in ../degree46/PHASE2.md covers all 356,960 base orbits and allows exactly 47 normalized representatives. In the coordinates of verify_finished.py each gives 23 distinct Frobenius unit-circle residues after fixing the base representative. Thus exactly 1,081 full classes require the quadratic-extension check.

The CSV supplies three increment-one pairs for each of 539 directly tested exponents. The replay evaluates all 3,234 original field inputs using the tower GF(2)[T]/(T²³+T⁵+1) and U²+U+1 over that field. The inverse-permutation equivalence for differential uniformity supplies the other orientation of each rejection. The replay checks the orbit normalization and set equality, covering exactly 1,078 of the 1,081 classes. The other three are the named four-uniform permutations.

Run from this directory with Python 3:
    
    python verify_dyadic_complete.py ../degree46/positive-base23.csv complete-dyadic-witnesses.csv

The checker pins the restricted census by its SHA-256. The separate 24-slice census treats general unit-circle exponents in the full degree-46 problem.
