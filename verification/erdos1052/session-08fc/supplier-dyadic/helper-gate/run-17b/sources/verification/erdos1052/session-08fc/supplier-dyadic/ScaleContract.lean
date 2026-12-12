import SupplierDyadic08fc.Scale

/-!
Independent explicit contracts for conversion from concrete Euler-gap estimates
to the weak and strict scaled dyadic mass thresholds. No desired mass conclusion
is assumed. Session sess-20261211-2258-08fc; original mathematics W154.
-/

namespace SupplierDyadic08fcContract

theorem scaled_mass_lt (M E P H L : Nat) (lower : P ≤ E)
    (cap : 2 ^ L * E < (2 ^ L + 1) * P)
    (weighted : M * P ≤ 2 ^ (H + L) * (E - P)) : M < 2 ^ H :=
  SupplierDyadic08fc.scaled_mass_lt M E P H L lower cap weighted

theorem scaled_mass_near (M E P H L : Nat) (positive : 0 < E) (lower : P ≤ E)
    (level : L ≤ H)
    (threshold : (2 ^ L) ^ 2 * P ≤ ((2 ^ L) ^ 2 - 2 ^ L + 1) * E)
    (telescope : 2 ^ (H + L) * (E - P) ≤ M * E) :
    2 ^ H - 2 ^ (H - L) ≤ M :=
  SupplierDyadic08fc.scaled_mass_near M E P H L positive lower level threshold telescope

theorem scaled_mass_near_strict (M E P H L : Nat) (positive : 0 < E)
    (lower : P ≤ E) (level : L ≤ H)
    (threshold : (2 ^ L) ^ 2 * P < ((2 ^ L) ^ 2 - 2 ^ L + 1) * E)
    (telescope : 2 ^ (H + L) * (E - P) ≤ M * E) :
    2 ^ H - 2 ^ (H - L) < M :=
  SupplierDyadic08fc.scaled_mass_near_strict M E P H L positive lower level threshold telescope

end SupplierDyadic08fcContract

#print axioms SupplierDyadic08fc.scaled_mass_lt
#print axioms SupplierDyadic08fc.scaled_mass_near
#print axioms SupplierDyadic08fc.scaled_mass_near_strict
#print axioms SupplierDyadic08fcContract.scaled_mass_lt
#print axioms SupplierDyadic08fcContract.scaled_mass_near
#print axioms SupplierDyadic08fcContract.scaled_mass_near_strict
