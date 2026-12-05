import FieldWindowCore
import Mathlib.Data.Nat.Prime.Basic

/-! The field-order obstruction with mathlib's ordinary predicate Nat.Prime. -/
namespace Ramsey552.FieldWindow

private theorem native_prime {p : Nat} (hp : p.Prime) : FieldWindowCore.Prime p :=
  ⟨hp.two_le,fun _ h => (Nat.dvd_prime hp).mp h⟩

theorem field_range {n k c q : Nat} (large : (c+2)^2≤k+1)
    (lo : (k+c+1)^2≤n) (hi : n<(k+c+3)^2)
    (start : (k+1)*q≤n) (stop : n≤q^2) : k+c+1≤q ∧ q≤k+2*c+5 :=
  FieldWindowCore.field_range large lo hi start stop

theorem not_prime_power {u t : Nat} (hu : 2≤u) (ht : 0<t)
    {p e : Nat} (hp : p.Prime) : u*(u*t+1)≠p^e :=
  FieldWindowCore.not_prime_power hu ht (native_prime hp)

theorem infinitely_many_uncovered_bands (c K : Nat) :
    ∃ k : Nat, K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ n q : Nat,
      (k+c+1)^2≤n → n<(k+c+3)^2 → (k+1)*q≤n → n≤q^2 →
      ∀ p e : Nat, p.Prime → q≠p^e := by
  obtain ⟨k,high,two,even,none⟩ := FieldWindowCore.infinitely_many_uncovered_bands c K
  exact ⟨k,high,two,even,fun n q lo hi start stop p e hp =>
    none n q lo hi start stop p e (native_prime hp)⟩

theorem example_138 {n q : Nat} (lo : 19881≤n) (hi : n≤20448)
    (start : 139*q≤n) (stop : n≤q^2) {p e : Nat} (hp : p.Prime) : q≠p^e :=
  FieldWindowCore.example_138 lo hi start stop (native_prime hp)

#print axioms infinitely_many_uncovered_bands
#print axioms example_138
end Ramsey552.FieldWindow
