import OMAReductions.R_oeis_a292570_R1

namespace A292570
open OMA.S_oeis_a292570

/-- Below `10^10`, a pandigital decimal expansion uses each digit exactly once. -/
theorem input_perm (N : ℕ) (hN : N < 10 ^ 10) (hp : IsPandigital N) :
    (Nat.digits 10 N).Perm (List.range 10) := by
  have covers : List.range 10 ⊆ Nat.digits 10 N := by
    intro d hd
    exact hp d (List.mem_range.mp hd)
  have hlen : (Nat.digits 10 N).length ≤ 10 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) N).2 hN
  apply List.Perm.symm
  apply (List.subperm_of_subset List.nodup_range covers).perm_of_length_le
  simpa only [List.length_range] using hlen

/-- `Nat.digits` lists the units first, so its last entry is the leading digit. -/
theorem input_lead (N : ℕ) (hp : IsPandigital N) :
    (Nat.digits 10 N).getLast? ≠ some 0 := by
  have nz : N ≠ 0 := by
    rintro rfl
    simpa using hp 1 (by decide)
  rw [List.getLast?_eq_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr nz)]
  exact fun h => Nat.getLast_digit_ne_zero 10 nz (Option.some.inj h)

end A292570
