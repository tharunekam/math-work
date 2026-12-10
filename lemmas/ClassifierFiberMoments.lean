import ClassifierFibers

/-! # Moment identities of a closed set from the excess polynomial
Session sess-20261210-0059-a615. -/
namespace Cage70.Fiber
open Matrix Finset

def adj (B : Mat) := B * Bᵀ - (3 : ℤ) • (1 : Mat)
def allOne : Mat := Matrix.of fun _ _ => 1

structure Frame (B D E : Mat) : Prop where
  rows : ∀ i, ∑ j, B i j = 3
  cols : ∀ j, ∑ i, B i j = 3
  binary : ∀ i j, B i j = 0 ∨ B i j = 1
  points : Regular D
  lines : Regular E
  commute : D * B = B * E
  dual : E * Bᵀ = Bᵀ * D
  square : adj B ^ 2 = allOne + (5 : ℤ) • (1 : Mat) - D

theorem mass {B : Mat} {k : ℤ} (col : ∀ j, ∑ i, B i j = k) (v : Vec) :
    ∑ i, (B *ᵥ v) i = k * ∑ j, v j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_comm, mul_sum]
  simp only [← sum_mul, col]

theorem sum_ind (A : Finset V) : ∑ i, ind A i = (A.card : ℤ) := by simp [ind]

theorem swap_sum (B : Mat) (u v : Vec) :
    ∑ i, (B *ᵥ u) i * v i = ∑ j, u j * (Bᵀ *ᵥ v) j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma proj (A : Finset V) (v : Vec) :
    ∑ i, ind A i * v i = ∑ i ∈ A, v i := by simp [ind, ite_mul]

theorem adj_vec (B : Mat) (v : Vec) :
    adj B *ᵥ v = B *ᵥ (Bᵀ *ᵥ v) - (3 : ℤ) • v := by
  simp only [adj, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec]

theorem adj_flat {D E B : Mat} (h : Frame B D E) {A : Finset V} (ha : Closed D A) :
    Flat D (adj B *ᵥ ind A) := by
  have h1 := transport h.lines h.points h.dual ha
  have h2 := transport h.points h.lines h.commute h1
  rw [adj_vec]
  intro i j hij
  simp only [Pi.sub_apply, Pi.smul_apply, h2 i j hij, ha i j hij]

theorem adj_sq {D E B : Mat} (h : Frame B D E) {A : Finset V} (ha : Closed D A) (i : V) :
    (adj B *ᵥ (adj B *ᵥ ind A)) i = (A.card : ℤ) + ind A i := by
  rw [Matrix.mulVec_mulVec, ← pow_two, h.square, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, flat_eigen h.points ha]
  have q : (allOne *ᵥ ind A) i = (A.card : ℤ) := by
    simp [Matrix.mulVec, dotProduct, allOne, sum_ind]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, q]
  ring

theorem adj_mass {D E B : Mat} (h : Frame B D E) (A : Finset V) :
    ∑ i, (adj B *ᵥ ind A) i = 6 * (A.card : ℤ) := by
  have ht : ∀ j, ∑ i, Bᵀ i j = 3 := h.rows
  rw [adj_vec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib,
    ← mul_sum, mass h.cols, mass ht, sum_ind]
  ring

theorem adj_second {D E B : Mat} (h : Frame B D E) {A : Finset V} (ha : Closed D A) :
    ∑ i, (adj B *ᵥ ind A) i ^ 2 = (A.card : ℤ) * (A.card + 1 : ℤ) := by
  have tr : (adj B)ᵀ = adj B := by simp [adj]
  simp only [sq]
  rw [swap_sum, tr, proj]
  have e (i : V) (hi : i ∈ A) : (adj B *ᵥ (adj B *ᵥ ind A)) i = (A.card : ℤ) + 1 := by
    simp [adj_sq h ha, ind, hi]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul]

end Cage70.Fiber
#print axioms Cage70.Fiber.adj_flat
#print axioms Cage70.Fiber.adj_second
#print axioms Cage70.Fiber.adj_mass
