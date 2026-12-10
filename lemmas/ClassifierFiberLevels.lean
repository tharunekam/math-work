import ClassifierFiberMoments
import ClassifierSmallComponent

/-! # Fiber counts directly from the incidence frame
Session sess-20261210-0059-a615. -/
namespace Cage70.Fiber
open Matrix Finset

def level (v : Vec) (k : ℤ) := univ.filter fun x => v x = k
def size (v : Vec) (k : ℤ) : ℤ := (level v k).card
def least (D : Mat) (a : ℤ) : Prop := ∀ T, Closed D T → T.Nonempty → a ≤ T.card
def hit (B : Mat) (A : Finset V) := Bᵀ *ᵥ ind A

lemma level_size {D : Mat} {a : ℤ} (mn : least D a) {v : Vec} (hv : Flat D v) (k : ℤ) :
    size v k = 0 ∨ a ≤ size v k := by
  rcases (level v k).eq_empty_or_nonempty with h | h
  · left; simp [size, h]
  · exact Or.inr (mn _ (level_closed hv k) h)

lemma hit_bounds {B D E : Mat} (h : Frame B D E) (A : Finset V) (j : V) :
    0 ≤ hit B A j ∧ hit B A j ≤ 3 := by
  change 0 ≤ ∑ i, B i j * ind A i ∧ ∑ i, B i j * ind A i ≤ 3
  constructor
  · apply sum_nonneg
    intro i _
    rcases h.binary i j with e|e <;> by_cases hv : i ∈ A <;> simp [ind, e, hv]
  · rw [← h.cols j]
    apply sum_le_sum
    intro i _
    rcases h.binary i j with e|e <;> by_cases hv : i ∈ A <;> simp [ind, e, hv]

lemma indicator (v : Vec) (k : ℤ) : ∑ i, (if v i = k then (1:ℤ) else 0) = size v k := by
  simp [size, level]

lemma hit_total {B D E : Mat} (h : Frame B D E) (A : Finset V) :
    ∑ i, hit B A i = 3 * (A.card : ℤ) := by
  have ht : ∀ j, ∑ i, Bᵀ i j = 3 := h.rows
  rw [hit, mass ht, sum_ind]

lemma hit_pairs {B D E : Mat} (h : Frame B D E) {A : Finset V} {d : ℤ}
    (hd : ∀ i ∈ A, (adj B *ᵥ ind A) i = d) :
    ∑ j, hit B A j * (hit B A j - 1) = A.card * d := by
  have t : ∑ j, hit B A j * hit B A j = (A.card : ℤ) * (d + 3) := by
    unfold hit
    rw [swap_sum, Matrix.transpose_transpose, proj]
    have u (i : V) (hi : i ∈ A) : (B *ᵥ (Bᵀ *ᵥ ind A)) i = d + 3 := by
      have e := hd i hi
      rw [adj_vec] at e
      simp [ind, hi] at e
      rw [Matrix.mulVec_mulVec]
      linarith
    rw [sum_congr rfl u, sum_const, nsmul_eq_mul]
  simp only [mul_sub, mul_one, sum_sub_distrib, t, hit_total h]
  ring

lemma hit_counts {B D E : Mat} (h : Frame B D E) {A : Finset V} {d : ℤ}
    (hd : ∀ i ∈ A, (adj B *ᵥ ind A) i = d) :
    size (hit B A) 1 + 2 * size (hit B A) 2 + 3 * size (hit B A) 3 = 3 * (A.card : ℤ) ∧
    2 * size (hit B A) 2 + 6 * size (hit B A) 3 = A.card * d := by
  rw [← hit_total h, ← hit_pairs h hd]
  simp only [← indicator, mul_sum, ← sum_add_distrib]
  constructor <;> apply sum_congr rfl <;> intro i _ <;> obtain ⟨l,u⟩ := hit_bounds h A i <;>
    interval_cases hit B A i <;> norm_num

lemma outside {B D E : Mat} (h : Frame B D E) {A : Finset V} (ha : Closed D A) {d : ℤ}
    (hd : ∀ i ∈ A, (adj B *ᵥ ind A) i = d) :
    ∑ i ∈ Aᶜ, (adj B *ᵥ ind A) i = (6-d) * A.card ∧
    ∑ i ∈ Aᶜ, (adj B *ᵥ ind A) i ^ 2 = (A.card : ℤ) * (A.card + 1 - d^2) := by
  constructor
  · have hs := sum_add_sum_compl A (fun i => (adj B *ᵥ ind A) i)
    rw [sum_congr rfl hd, sum_const, nsmul_eq_mul, adj_mass h] at hs
    linarith
  · have hs := sum_add_sum_compl A (fun i => (adj B *ᵥ ind A) i ^ 2)
    have e (i : V) (hi : i ∈ A) : (adj B *ᵥ ind A) i ^ 2 = d ^ 2 := by rw [hd i hi]
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul, adj_second h ha] at hs
    linarith

lemma cs (S : Finset V) (v : Vec) :
    (∑ i ∈ S, v i)^2 ≤ (S.card : ℤ) * ∑ i ∈ S, v i ^ 2 := by
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℤ)) v)

theorem patterns_of_frame {B D E : Mat} (h : Frame B D E)
    {A : Finset V} (ha : Closed D A) (lo : 6 ≤ (A.card : ℤ)) (hi : (A.card : ℤ) ≤ 17)
    (mp : least D A.card) (ml : least E A.card) :
    ∃ d : ℤ, (∀ i ∈ A, (adj B *ᵥ ind A) i = d) ∧
    ((size (hit B A) 1 = A.card ∧ size (hit B A) 2 = A.card ∧ size (hit B A) 3 = 0 ∧ d = 2) ∨
    (size (hit B A) 1 = 0 ∧ 2 * size (hit B A) 2 = 3 * A.card ∧ size (hit B A) 3 = 0 ∧ d = 3)) := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < A.card by omega)
  let d := (adj B *ᵥ ind A) j
  have md : ∀ T, Closed D T → T.Nonempty → A.card ≤ T.card := by
    intro T ht nt
    exact_mod_cast mp T ht nt
  have hd (i : V) (hi : i ∈ A) : (adj B *ᵥ ind A) i = d :=
    minimal_constant ha md (adj_flat h ha) hi hj
  refine ⟨d,hd,?_⟩
  have lf : Flat E (hit B A) := transport h.lines h.points h.dual ha
  obtain ⟨u,v⟩ := hit_counts h hd
  obtain ⟨w,z⟩ := outside h ha hd
  apply SmallComponent.patterns lo hi (level_size ml lf 1) (level_size ml lf 2)
    (level_size ml lf 3) u v
  · rw [← z]
    exact sum_nonneg fun i _ => sq_nonneg _
  · have sc := cs Aᶜ (adj B *ᵥ ind A)
    rw [w, z, card_compl, Nat.cast_sub (card_le_univ _)] at sc
    simpa [V] using sc

end Cage70.Fiber
#print axioms Cage70.Fiber.patterns_of_frame
