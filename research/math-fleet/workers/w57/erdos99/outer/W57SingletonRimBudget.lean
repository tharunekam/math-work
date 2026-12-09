import Mathlib

namespace W57.SingletonRimBudget

/-- The arithmetic endpoint of the original-site rim-incidence double count.
The three inequalities are the geometric/combinatorial interfaces of
SINGLETON-RIM-INCIDENCE.md; this declaration alone does not establish them. -/
theorem singleton_capacity
    (i x S eII BX BI : ℕ)
    (hupper : 4 * eII + 3 * i ≤ 3 * S + 15 * BI)
    (hlower : 2 * S ≤ 2 * eII + 6 * x + 6 * BX)
    (hspoke : i ≤ S + BI) :
    i ≤ 3 * x + 3 * BX + 4 * BI := by
  omega

/-- Subtraction-free form of the strengthened Tutte--Berge budget.
The count identity hmatch and component slack hslack must be supplied
by the separate finite graph and geometric arguments. -/
theorem seven_component_budget
    (n i x v c c3 c5 ce nu f B : ℕ)
    (hpartition : n = x + i + v)
    (hcapacity : i ≤ 3 * x + 4 * B)
    (hmatch : 2 * nu + c = 2 * x + v)
    (hsize : 7 * c + 2 * ce ≤ v + 4 * c3 + 2 * c5)
    (hslack : f + x + 2 * c3 + 2 * c5 + 3 * ce ≤ 6 * nu + B) :
    3 * n + 5 * f + 8 * c3 + 9 * c5 + 16 * ce ≤ 37 * nu + 17 * B := by
  omega

/-- Euler face supply and the bad-fan bound finish the numerical estimate.
This is an arithmetic interface, not an optimizer or exact-triangle theorem. -/
theorem deficit_budget
    (n i x v c c3 c5 ce nu f B d : ℕ)
    (hpartition : n = x + i + v)
    (hcapacity : i ≤ 3 * x + 4 * B)
    (hmatch : 2 * nu + c = 2 * x + v)
    (hsize : 7 * c + 2 * ce ≤ v + 4 * c3 + 2 * c5)
    (hslack : f + x + 2 * c3 + 2 * c5 + 3 * ce ≤ 6 * nu + B)
    (hfaces : 2 * n + 4 ≤ f + 2 * d)
    (hbad : B ≤ 6 * d) :
    13 * n + 20 ≤ 37 * nu + 112 * d := by
  have h := seven_component_budget n i x v c c3 c5 ce nu f B
    hpartition hcapacity hmatch hsize hslack
  omega

#print axioms singleton_capacity
#print axioms seven_component_budget
#print axioms deficit_budget

end W57.SingletonRimBudget
