import SeparatedGluing

/-! Three lifts of a modular ruler. An arc shorter than a third of a turn
contains at most one lifted label, and distinct modular labels transfer
Sidonicity to their ordinary integer representatives. -/

namespace SidonPhaseLift

open SidonGluing

theorem sidon_of_injective_modular_labels (B R : Nat → Prop) (v : Nat)
    (labels : ∀ x, B x → R (x % v))
    (inj : ∀ x y, B x → B y → x % v = y % v → x = y)
    (modular : ∀ a b c d, R a → R b → R c → R d →
      (a + b) % v = (c + d) % v → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    Sidon B := by
  intro a b c d ha hb hc hd hsum
  have heq := congrArg (fun n : Nat => n % v) hsum
  change (a + b) % v = (c + d) % v at heq
  rw [Nat.add_mod a b v, Nat.add_mod c d v] at heq
  rcases modular _ _ _ _ (labels a ha) (labels b hb) (labels c hc) (labels d hd) heq with h | h
  · exact Or.inl ⟨inj _ _ ha hc h.1, inj _ _ hb hd h.2⟩
  · exact Or.inr ⟨inj _ _ ha hd h.1, inj _ _ hb hc h.2⟩

private theorem one_wrap {n m : Nat} (h : n < 2*m) :
    n % m = if n < m then n else n-m := by
  by_cases hn : n < m
  · simp [hn, Nat.mod_eq_of_lt hn]
  · rw [if_neg hn, Nat.mod_eq_sub_mod (by omega : m ≤ n),
      Nat.mod_eq_of_lt (by omega : n - m < m)]

theorem one_of_three_lifts {v b k l : Nat} (_hv : 0 < v) (hb : b < 3*v)
    (hk : k < 3) (hl : l < 3)
    (h₁ : (b+k*v) % (3*v) < v) (h₂ : (b+l*v) % (3*v) < v) : k = l := by
  have alternatives (i : Nat) (hi : i < 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have band (x : Nat) (hx : x < 2*(3*v)) (ha : x % (3*v) < v) :
      x < v ∨ (3*v ≤ x ∧ x < 4*v) := by
    rw [one_wrap hx] at ha
    split at ha <;> omega
  rcases alternatives k hk with rfl | rfl | rfl <;>
    rcases alternatives l hl with rfl | rfl | rfl <;>
    simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at * <;>
    first | rfl | (have := band _ (by omega) h₁; have := band _ (by omega) h₂; omega)

theorem affine_phase_on_lift (r t c k v : Nat) :
    ((3*c+1)*(r+k*v)+t) % (3*v) =
      (((3*c+1)*r+t) % (3*v)+k*v) % (3*v) := by
  have heq : (3*c+1)*(r+k*v)+t = ((3*c+1)*r+t+k*v)+(c*k)*(3*v) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    ac_rfl
  rw [heq]
  simp

theorem injective_lift_index {r t c k l v : Nat} (hv : 0 < v) (hk : k < 3) (hl : l < 3)
    (h₁ : ((3*c+1)*(r+k*v)+t) % (3*v) < v)
    (h₂ : ((3*c+1)*(r+l*v)+t) % (3*v) < v) : k = l := by
  rw [affine_phase_on_lift] at h₁ h₂
  exact one_of_three_lifts hv (Nat.mod_lt _ (by omega)) hk hl h₁ h₂

end SidonPhaseLift
