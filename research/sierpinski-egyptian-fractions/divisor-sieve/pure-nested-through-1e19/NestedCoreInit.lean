import Init
namespace Sierpinski.NestedCore

def Nested (p : Nat) : Prop :=
  ∀ s d : Nat, 0<s → 0<d → d∣s*p+1 → ¬(5*s∣d+1 ∨ 5*s∣p+d)

def Adaptive (p : Nat) : Prop :=
  ∀ r : Nat, r%5=4 → ¬(r∣p+1 ∨ r∣p+5 ∨ r∣p^2+5)

private theorem transfer {p r s b : Nat} (pp : p%5=1)
    (bp : b%5=4) (eq : 5*(s*p+1)=r*(p+b)) : r∣s*p+1 := by
  have pb : (p+b)%5=0 := by omega
  obtain ⟨m,hm⟩ := Nat.dvd_of_mod_eq_zero pb
  rw [hm] at eq
  exact ⟨m,by simpa only [Nat.mul_left_comm r 5 m] using Nat.eq_of_mul_eq_mul_left (by decide : 0<5) (by simpa only [Nat.mul_left_comm r 5 m] using eq)⟩

private theorem qmod {p r b : Nat} (pp : p%5=1) (rp : r%5=4)
    (eq : (r*b)%5=p%5) : b%5=4 := by
  rw [Nat.mul_mod,rp,pp] at eq
  omega

theorem adaptive_of_nested {p : Nat} (pp : p%5=1) (h : Nested p) : Adaptive p := by
  intro r rp bad
  have rpos : 0<r := by omega
  rcases bad with h1 | h5 | hq
  · apply h 1 r (by decide) rpos (by simpa using h1)
    exact .inl (by simp only [Nat.mul_one]; exact Nat.dvd_of_mod_eq_zero (by omega))
  · obtain ⟨b,hb⟩ := h5
    have bp := qmod pp rp (show (r*b)%5=p%5 by rw [←hb]; omega)
    let s := (r+1)/5
    have s5 : 5*s=r+1 := by dsimp [s]; omega
    have sp : 0<s := by omega
    have eq : 5*(s*p+1)=r*(p+b) := calc
      5*(s*p+1) = (5*s)*p+5 := by simp [Nat.mul_add,Nat.mul_assoc]
      _ = (r+1)*p+5 := by rw [s5]
      _ = r*p+(p+5) := by simp [Nat.add_mul,Nat.add_assoc]
      _ = r*(p+b) := by rw [hb,Nat.mul_add]
    apply h s r sp rpos (transfer pp bp eq)
    exact .inl ⟨1,by simpa only [Nat.mul_one] using s5.symm⟩
  · obtain ⟨b,hb⟩ := hq
    have p2 : p^2%5=1 := by rw [Nat.pow_two,Nat.mul_mod,pp]
    have bp := qmod pp rp (show (r*b)%5=p%5 by rw [←hb]; omega)
    let s := (p+r)/5
    have s5 : 5*s=p+r := by dsimp [s]; omega
    have sp : 0<s := by omega
    have eq : 5*(s*p+1)=r*(p+b) := calc
      5*(s*p+1) = (5*s)*p+5 := by simp [Nat.mul_add,Nat.mul_assoc]
      _ = (p+r)*p+5 := by rw [s5]
      _ = r*p+(p^2+5) := by simp [Nat.add_mul,Nat.pow_two,Nat.add_assoc,Nat.add_left_comm]
      _ = r*(p+b) := by rw [hb,Nat.mul_add]
    apply h s r sp rpos (transfer pp bp eq)
    exact .inr ⟨1,by simpa only [Nat.mul_one] using s5.symm⟩

theorem nested_at_one : Nested 1 := by
  intro s d hs hd sd wrong
  have bound : d≤s+1 := Nat.le_of_dvd (by omega : 0<s+1) (by simpa using sd)
  rcases wrong with h | h
  · have five := Nat.le_of_dvd (by omega : 0<d+1) h
    omega
  · have five := Nat.le_of_dvd (by omega : 0<1+d) h
    omega

#print axioms adaptive_of_nested
#print axioms nested_at_one
end Sierpinski.NestedCore
