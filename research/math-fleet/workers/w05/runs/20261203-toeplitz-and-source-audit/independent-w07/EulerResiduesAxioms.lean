import Std

/-!
# Finite residue obstructions for the Euler component

These theorems concern natural-number residues modulo 8 and modulo 3.
The connection to the Euler identity, including the deduction of the
congruences from a hypothetical rational square, is in the accompanying
mathematical note. The statements here do not assert that deduction or
the McCranie conjecture.
-/

namespace EulerResidues

/-- For e = 9, the odd square terms would give this impossible congruence
when the Euler prime is 1 modulo 4. -/
theorem exponentNineModEight :
    ∀ q v : Fin 8, q.val % 4 = 1 →
      (5 + q.val) % 8 ≠ ((1 + q.val) * v.val ^ 2) % 8 := by
  decide

/-- In the case e = 5 modulo 12, the modulo-3 test would require twice
a square to be 1 modulo 3. -/
theorem exponentFiveModThree :
    ∀ v : Fin 3, (2 * v.val ^ 2) % 3 ≠ 1 := by
  decide

/-- For e = 4t + 1, this lists the necessary parity and residue classes
when the modulo-8 equality holds. Here t represents its residue modulo 4,
and q and v represent their residues modulo 8. -/
theorem necessaryClassesModEight :
    ∀ (t : Fin 4) (q v : Fin 8), q.val % 4 = 1 →
      ((1 + q.val) * v.val ^ 2) % 8 = (2 * t.val + 1 + q.val) % 8 →
      (v.val % 2 = 1 ∧ t.val = 0) ∨
      (v.val % 2 = 0 ∧
        ((q.val = 1 ∧ t.val = 3) ∨ (q.val = 5 ∧ t.val = 1))) := by
  decide

end EulerResidues

#print axioms EulerResidues.exponentNineModEight
#print axioms EulerResidues.exponentFiveModThree
#print axioms EulerResidues.necessaryClassesModEight
