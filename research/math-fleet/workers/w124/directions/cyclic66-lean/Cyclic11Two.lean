import Std

/-! With two transversal block orbits deleted from a C11 direction design,
a fibre consisting only of singletons and pairs retains exactly one
singleton. Its dot product with each other fibre, on the residual rows, is
nine. The row of its remaining singleton must therefore be transversal. -/
namespace MO460505.Cyclic11Two

abbrev OtherRow := Nat × (Fin 5 → Nat)

def dotOutside (i : Fin 5) : List OtherRow → Nat
  | [] => 0
  | (a, y) :: rs => a * y i + dotOutside i rs

theorem evenOutside (i : Fin 5) (rs : List OtherRow)
    (h : ∀ r ∈ rs, r.1 = 0 ∨ r.1 = 2) :
    ∃ n, dotOutside i rs = 2 * n := by
  induction rs with
  | nil => exact ⟨0, rfl⟩
  | cons r rs ih =>
    obtain ⟨a, y⟩ := r
    have ht : ∀ r ∈ rs, r.1 = 0 ∨ r.1 = 2 := by
      intro r hr
      exact h r (List.mem_cons_of_mem _ hr)
    obtain ⟨n, hn⟩ := ih ht
    have hd := h (a,y) (by simp)
    change a = 0 ∨ a = 2 at hd
    rcases hd with rfl | rfl
    · exact ⟨n, by simp [dotOutside, hn]⟩
    · exact ⟨y i + n, by simp [dotOutside, hn, Nat.mul_add]⟩

/-- In the unique residual row containing one point from the distinguished
fibre, the other five fibre multiplicities must also all equal one. -/
theorem singletonRowIsTransversal (pivot : Fin 5 → Nat) (outside : List OtherRow)
    (evenEntries : ∀ r ∈ outside, r.1 = 0 ∨ r.1 = 2)
    (crossPairs : ∀ i, pivot i + dotOutside i outside = 9)
    (rowSize : 1 + pivot 0 + pivot 1 + pivot 2 + pivot 3 + pivot 4 = 6) :
    ∀ i, pivot i = 1 := by
  have pos (i : Fin 5) : 0 < pivot i := by
    obtain ⟨n, hn⟩ := evenOutside i outside evenEntries
    have hp := crossPairs i
    omega
  have p0 := pos 0
  have p1 := pos 1
  have p2 := pos 2
  have p3 := pos 3
  have p4 := pos 4
  have all : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  intro i
  rcases all i with rfl | rfl | rfl | rfl | rfl <;> omega

#print axioms singletonRowIsTransversal

end MO460505.Cyclic11Two
