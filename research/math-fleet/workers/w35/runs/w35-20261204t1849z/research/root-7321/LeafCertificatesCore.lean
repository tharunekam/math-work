import Lean

namespace OMA.W35

-- Single division checks suffice: no primality of any witness is required.
-- The 19-digit divisor was retrieved from FactorDB for M15683 and is
-- independently verified here by the kernel.
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem w35_leaf_numerical_certificates :
    (1 < 7 ∧ 7 < 2^14643-1 ∧ (2^14643-1) % 7 = 0) ∧
    (1 < 3 ∧ 3 < 2^14644-1 ∧ (2^14644-1) % 3 = 0) ∧
    (1 < 6167864008544327737 ∧ 6167864008544327737 < 2^15683-1 ∧
      (2^15683-1) % 6167864008544327737 = 0) ∧
    (1 < 3 ∧ 3 < 2^15684-1 ∧ (2^15684-1) % 3 = 0) ∧
    ((2^14642+1) % 25 = 5 ∧ (2^15682+1) % 25 = 5) := by
  decide +kernel

#print axioms w35_leaf_numerical_certificates

end OMA.W35
