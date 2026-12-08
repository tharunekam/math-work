import Repeated41TailRowsSmall

namespace Repeated41TailLower
open Repeated41TailRowsSmall

/-- Each candidate residue below 131 has an explicit forbidden divisor. -/
private theorem cover : ∀ d : Fin 131, 2 ≤ d.val → (d.val%8=1 ∨ d.val%8=3) →
    3 ∣ d.val ∨ 5 ∣ d.val ∨ 7 ∣ d.val ∨
      rows00.any (fun r => decide (d.val % r.1 = 0)) = true := by decide +kernel

/-- No nontrivial divisor of the odd half-exponent is below 131. -/
theorem divisor_lower {u : Nat} (no3 : ¬3∣u) (no5 : ¬5∣u) (no7 : ¬7∣u)
    (residues : ∀ d, d∣u → d%8=1 ∨ d%8=3)
    (rows : ∀ r ∈ rows00, ¬ r.1 ∣ u) {d : Nat} (hd : d∣u) (nontrivial : 2≤d) : 131≤d := by
  by_cases lt : d<131
  · rcases cover ⟨d,lt⟩ nontrivial (residues d hd) with h|h|h|h
    · exact (no3 (Nat.dvd_trans h hd)).elim
    · exact (no5 (Nat.dvd_trans h hd)).elim
    · exact (no7 (Nat.dvd_trans h hd)).elim
    · obtain ⟨r,hr,hdiv⟩ := List.any_eq_true.mp h
      exact (rows r hr (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (of_decide_eq_true hdiv)) hd)).elim
  · omega

theorem exponent_lower {a : Nat} (ha : a%4=2) (h20 : a%20≠10) (h28 : a%28≠14)
    (h64 : 64≤a) (h3 : ¬3∣a)
    (residues : ∀ d, d ∣ a/2 → d%8=1 ∨ d%8=3)
    (rows : ∀ r ∈ rows00, ¬ r.1 ∣ a/2) :
    (∀ d, d ∣ a/2 → 2≤d → 131≤d) ∧ 262≤a := by
  have lower := fun {d : Nat} (hd : d∣a/2) (hn : 2≤d) =>
    divisor_lower (u:=a/2) (by omega) (by omega) (by omega) residues rows hd hn
  have m := lower (Nat.dvd_refl (a/2)) (by omega)
  exact ⟨fun _ => lower, by omega⟩

end Repeated41TailLower
