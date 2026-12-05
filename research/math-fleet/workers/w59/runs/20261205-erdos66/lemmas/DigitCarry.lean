import Mathlib.Tactic

namespace Erdos66Digits

/-- There are precisely two carry cases for a sum in radix q. -/
theorem split_carry {q t m i j s : ℕ} (hi : i < q) (hj : j < q) (hs : s < q) :
    q*t + (i+j) = q*m + s ↔
      (t = m ∧ i+j = s) ∨ (t+1 = m ∧ i+j = q+s) := by
  constructor
  · intro h
    have htm : t ≤ m := by
      by_contra! ht
      have hstep := Nat.mul_le_mul_left q (show m+1 ≤ t by omega)
      rw [Nat.mul_add, Nat.mul_one] at hstep
      omega
    have hmt : m ≤ t+1 := by
      by_contra! ht
      have hstep := Nat.mul_le_mul_left q (show t+2 ≤ m by omega)
      rw [Nat.mul_add, Nat.mul_two] at hstep
      omega
    by_cases he : t = m
    · subst m
      exact Or.inl ⟨rfl, by omega⟩
    · have he' : m = t+1 := by omega
      subst m
      rw [Nat.mul_add, Nat.mul_one] at h
      exact Or.inr ⟨rfl, by omega⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · rw [h]
    · rw [h, Nat.mul_add, Nat.mul_one]
      omega

/-- The digit-restricted lift contains q*a+i for a in A and i in D. -/
def digitLift (q : ℕ) (A D : Set ℕ) : Set ℕ :=
  {x | x / q ∈ A ∧ x % q ∈ D}

abbrev Reps (A : Set ℕ) (n : ℕ) :=
  {p : ℕ × ℕ // p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n}

abbrev CarryRows (q m s : ℕ) (A D : Set ℕ) :=
  {p : (ℕ × ℕ) × (Fin q × Fin q) //
    p.1.1 ∈ A ∧ p.1.2 ∈ A ∧ p.2.1.val ∈ D ∧ p.2.2.val ∈ D ∧
    ((p.1.1 + p.1.2 = m ∧ p.2.1.val + p.2.2.val = s) ∨
     (p.1.1 + p.1.2 + 1 = m ∧ p.2.1.val + p.2.2.val = q+s))}

/-- Split every ordered representation into its high pair and its two digits,
retaining the ordinary integer carry, including at the initial boundary m=0. -/
def representationEquiv {q m s : ℕ} (hs : s < q) (A D : Set ℕ) :
    Reps (digitLift q A D) (q*m+s) ≃ CarryRows q m s A D where
  toFun := by
    rintro ⟨⟨x,y⟩, h⟩
    have hx := h.1
    have hy := h.2.1
    have hsum : x+y=q*m+s := h.2.2
    have hq : 0 < q := by omega
    refine ⟨((x/q,y/q),⟨x%q,Nat.mod_lt _ hq⟩,⟨y%q,Nat.mod_lt _ hq⟩),
      hx.1, hy.1, hx.2, hy.2, ?_⟩
    apply (split_carry (Nat.mod_lt x hq) (Nat.mod_lt y hq) hs).mp
    dsimp
    rw [Nat.mul_add]
    have hx' := Nat.div_add_mod x q
    have hy' := Nat.div_add_mod y q
    omega
  invFun := by
    rintro ⟨⟨⟨u,v⟩,i,j⟩, hh⟩
    have hu := hh.1
    have hv := hh.2.1
    have hi := hh.2.2.1
    have hj := hh.2.2.2.1
    have h := hh.2.2.2.2
    have hq : 0 < q := by omega
    have hr : q*(u+v)+(i.val+j.val)=q*m+s := (split_carry i.isLt j.isLt hs).mpr h
    refine ⟨(i.val + q*u, j.val + q*v), ?_, ?_, ?_⟩
    · change (i.val + q*u)/q ∈ A ∧ (i.val + q*u)%q ∈ D
      simpa [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt] using And.intro hu hi
    · change (j.val + q*v)/q ∈ A ∧ (j.val + q*v)%q ∈ D
      simpa [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt] using And.intro hv hj
    · dsimp
      rw [Nat.mul_add] at hr
      omega
  left_inv := by
    rintro ⟨⟨x,y⟩,h⟩
    apply Subtype.ext
    exact Prod.ext (Nat.mod_add_div x q) (Nat.mod_add_div y q)
  right_inv := by
    rintro ⟨⟨⟨u,v⟩,i,j⟩,h⟩
    have hq : 0 < q := by omega
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · change (i.val+q*u)/q = u
        rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
      · change (j.val+q*v)/q = v
        rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    · apply Prod.ext
      · apply Fin.ext
        exact (Nat.add_mul_mod_self_left i.val q u).trans (Nat.mod_eq_of_lt i.isLt)
      · apply Fin.ext
        exact (Nat.add_mul_mod_self_left j.val q v).trans (Nat.mod_eq_of_lt j.isLt)

end Erdos66Digits

#print axioms Erdos66Digits.representationEquiv
