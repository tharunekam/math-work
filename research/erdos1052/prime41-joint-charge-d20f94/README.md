# Exact two-sector valuation and binary witnesses

Two distinct factor-five sectors with 41-exponents **1,029,055** and **1,035,689** attain a sum of **2,064,744** under the original joint ambient Euler inequality. They also realize binary parameters **b = 11,061,974** and **a = 11,061,978** with the required gap and residue modulo four. The denominator binary powers are **5,513,218** and **5,548,760**, and both numerator binary powers are zero.

The Lean construction checks positivity and the two individual inequalities, then compares the product against the exact forced-prime budget. The two ordinary ratios are 35,701/35,700 and 36,901/36,900. These witnesses establish attainment within the admissible-sector model. Constructing a unitary-perfect number would additionally require the underlying multiplicative and support constraints.

The module `Prime41JointChargeAttained` gives the two rows. The module `Prime41JointBinaryAttained` proves the strict binary bracket and the simultaneous existence statement. The bracket is axiom-free. Both existence results use only `propext`. The `receipts` directory records the successful warnings-as-errors compiles on Lean 4.33.1 and the independent kernel replays. `dependency-blobs.txt` pins the six original dependencies at shared commit f1e592466e7e7a26fe5c2d98bf077f3d22be8e96.

Session `sess-20261208-2247-d20f94`.
