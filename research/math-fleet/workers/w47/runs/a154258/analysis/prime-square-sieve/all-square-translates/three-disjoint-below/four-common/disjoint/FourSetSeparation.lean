import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

namespace A154258.FourSetSeparation

def off (k : Fin 4) : ℕ :=
  match k.val with
  | 0 => 2
  | 1 => 3
  | 2 => 11
  | _ => 27

theorem off_le (k : Fin 4) : off k ≤ 27 := by fin_cases k <;> decide

def W (m : ℕ) (k : Fin 4) (p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ ∃ i j : ℕ, 1 < i ∧ 1 < j ∧
    (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) ∧ p+Nat.fib i+(Nat.fib j)^2=m^2+off k

def row (m : ℕ) (tag : ℕ → ℕ) (k : Fin 4) (i j : ℕ) : Prop :=
  let f := Nat.fastFib i
  let g := Nat.fastFib j
  let p := m^2 + off k - (f+g^2)
  let t := tag p
  1 < i → 1 < j → (f%2=1 ∨ g%2=1) → p%2=1 → 3 ≤ p →
    t=k.val ∨ (4 < t ∧ t-4 < p ∧ p%(t-4)=0 ∧ 1 < t-4)

instance (m : ℕ) (tag : ℕ → ℕ) (k : Fin 4) (i j : ℕ) : Decidable (row m tag k i j) := by
  unfold row
  infer_instance

def NoShared (m : ℕ) : Prop := ∀ p k l, W m k p → W m l p → k=l

theorem owner_of_rows {m : ℕ} (bound : m ≤ 1000000) (tag : ℕ → ℕ)
    (checked : ∀ k : Fin 4, ∀ i : Fin 60, ∀ j : Fin 31, row m tag k i.val j.val)
    {k : Fin 4} {p : ℕ} (w : W m k p) : tag p=k.val := by
  obtain ⟨hp,ho,i,j,si,tj,eligible,eq⟩ := w
  have pm := Nat.odd_iff.mp ho
  have pos := hp.two_le
  have cap := Nat.pow_le_pow_left bound 2
  have oh := off_le k
  have bi : i < 60 := by
    by_contra! high
    have up : 1548008755920 ≤ Nat.fib i := Nat.fib_mono high
    omega
  have bj : j < 31 := by
    by_contra! high
    have up : 1346269 ≤ Nat.fib j := Nat.fib_mono high
    have sq := Nat.pow_le_pow_left up 2
    omega
  have v := checked k ⟨i,bi⟩ ⟨j,bj⟩
  simp only [row,Nat.fastFib_eq] at v
  have resid : m^2+off k-(Nat.fib i+(Nat.fib j)^2)=p := by omega
  rw [resid] at v
  rcases v si tj (eligible.imp Nat.odd_iff.mp Nat.odd_iff.mp) pm (by omega) with own | bad
  · exact own
  · obtain ⟨_,less,rem,gt⟩ := bad
    rcases hp.eq_one_or_self_of_dvd (tag p - 4) (Nat.dvd_of_mod_eq_zero rem) with one | same <;> omega

theorem no_shared_of_rows {m : ℕ} (bound : m ≤ 1000000) (tag : ℕ → ℕ)
    (checked : ∀ k : Fin 4, ∀ i : Fin 60, ∀ j : Fin 31, row m tag k i.val j.val) : NoShared m := by
  intro p k l a b
  exact Fin.ext ((owner_of_rows bound tag checked a).symm.trans (owner_of_rows bound tag checked b))

#print axioms owner_of_rows
#print axioms no_shared_of_rows
end A154258.FourSetSeparation
