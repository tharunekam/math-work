import Mathlib

/-! # Integral maximum principle and incidence transport for distance components
Session sess-20261210-0059-a615. -/
namespace Cage70.Fiber
open Matrix Finset
abbrev V := Fin 35
abbrev Mat := Matrix V V ℤ
abbrev Vec := V → ℤ

def Flat (D : Mat) (v : Vec) : Prop := ∀ i j, D i j ≠ 0 → v i = v j

structure Regular (D : Mat) : Prop where
  symm : ∀ i j, D i j = D j i
  nonneg : ∀ i j, 0 ≤ D i j
  rows : ∀ i, ∑ j, D i j = 4

theorem flat_eigen {D : Mat} (h : Regular D) {v : Vec} (hv : Flat D v) :
    D *ᵥ v = (4 : ℤ) • v := by
  ext i
  change ∑ j, D i j * v j = (4 : ℤ) * v i
  rw [← h.rows i, Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases e : D i j = 0
  · simp [e]
  · rw [hv i j e]

theorem eigen_flat {D : Mat} (h : Regular D) {v : Vec}
    (hv : D *ᵥ v = (4 : ℤ) • v) : Flat D v := by
  have hx (i : V) : ∑ j, D i j * v j = 4 * v i := congrFun hv i
  have energy : ∑ i, ∑ j, D i j * (v i - v j)^2 = 0 := by
    have swap : ∑ i, ∑ j, D i j * (v j)^2 = ∑ i, ∑ j, D i j * (v i)^2 := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.symm j i]
    have expand (i j : V) :
        D i j * (v i - v j)^2 =
        D i j * (v i)^2 + D i j * (v j)^2 - D i j * v j * (2 * v i) := by ring
    simp only [expand, sum_sub_distrib, sum_add_distrib]
    rw [swap]
    simp only [← Finset.sum_mul, h.rows, hx]
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_eq_zero fun i _ => by ring
  have hn (i j : V) : 0 ≤ D i j * (v i - v j)^2 := mul_nonneg (h.nonneg i j) (sq_nonneg _)
  intro i j dij
  have row := (sum_eq_zero_iff_of_nonneg
    (fun k _ => sum_nonneg fun l _ => hn k l)).mp energy i (mem_univ _)
  have e := (sum_eq_zero_iff_of_nonneg (fun l _ => hn i l)).mp row j (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left dij))

theorem transport {D E B : Mat} (hd : Regular D) (he : Regular E)
    (comm : D * B = B * E) {v : Vec} (hv : Flat E v) : Flat D (B *ᵥ v) := by
  apply eigen_flat hd
  rw [Matrix.mulVec_mulVec, comm, ← Matrix.mulVec_mulVec, flat_eigen he hv, Matrix.mulVec_smul]

def ind (A : Finset V) : Vec := fun i => if i ∈ A then 1 else 0
def Closed (D : Mat) (A : Finset V) : Prop := Flat D (ind A)

lemma level_closed {D : Mat} {v : Vec} (hv : Flat D v) (k : ℤ) :
    Closed D (univ.filter fun x => v x = k) := by
  intro i j dij
  simp [ind, hv i j dij]

lemma inter_closed {D : Mat} {A B : Finset V} (ha : Closed D A) (hb : Closed D B) :
    Closed D (A ∩ B) := by
  intro i j dij
  have prod (u : V) : ind (A ∩ B) u = ind A u * ind B u := by
    by_cases h : u ∈ A <;> simp [ind, h]
  rw [prod, prod, ha i j dij, hb i j dij]

theorem minimal_constant {D : Mat} {A : Finset V} (ha : Closed D A)
    (mn : ∀ T, Closed D T → T.Nonempty → A.card ≤ T.card)
    {v : Vec} (hv : Flat D v) {i j : V} (hi : i ∈ A) (hj : j ∈ A) : v i = v j := by
  let S := univ.filter fun x => v x = v j
  have hj' : j ∈ A ∩ S := by simp [S, hj]
  have e : A ∩ S = A := eq_of_subset_of_card_le inter_subset_left
    (mn _ (inter_closed ha (level_closed hv _)) ⟨j,hj'⟩)
  have hi' : i ∈ A ∩ S := by rw [e]; exact hi
  exact (mem_filter.mp (mem_inter.mp hi').2).2

end Cage70.Fiber
#print axioms Cage70.Fiber.transport
#print axioms Cage70.Fiber.minimal_constant
