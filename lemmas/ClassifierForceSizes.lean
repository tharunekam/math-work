import ClassifierExterior

/-! # Forcing the 14+21 partition without enumerating quotient matrices
Session sess-20261210-0059-a615. -/
namespace Cage70.Fiber
open Finset Matrix

lemma hit_partition {B D E : Mat} (h : Frame B D E) (A : Finset V) :
    size (hit B A) 0 + size (hit B A) 1 + size (hit B A) 2 + size (hit B A) 3 = 35 := by
  have total : ∑ _i : V, (1:ℤ) = 35 := by simp [V]
  rw [← total]
  simp only [← indicator, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  obtain ⟨l,u⟩ := hit_bounds h A i
  interval_cases hit B A i <;> norm_num

lemma sharp {A : Finset V} {v : Vec} (avoid : ∀ i ∉ A, v i ≠ 1) :
    2 * (∑ i ∈ Aᶜ, v i) ≤ ∑ i ∈ Aᶜ, v i ^ 2 ∧
    (2 * (∑ i ∈ Aᶜ, v i) = ∑ i ∈ Aᶜ, v i ^ 2 → ∀ i ∉ A, v i = 0 ∨ v i = 2) := by
  have hn (i : V) (hi : i ∈ Aᶜ) : 0 ≤ v i ^ 2 - 2 * v i := by
    have he := avoid i (mem_compl.mp hi)
    rcases (show v i ≤ 0 ∨ 2 ≤ v i by omega) with h|h
    · nlinarith [sq_nonneg (v i)]
    · nlinarith
  constructor
  · rw [mul_sum]
    exact sum_le_sum fun i hi => sub_nonneg.mp (hn i hi)
  · intro e i hi
    have hz : ∑ i ∈ Aᶜ, (v i ^ 2 - 2 * v i) = 0 := by
      rw [sum_sub_distrib, ← mul_sum, e, sub_self]
    have h := (sum_eq_zero_iff_of_nonneg hn).mp hz i (mem_compl.mpr hi)
    have q : v i * (v i - 2) = 0 := by linarith
    exact (mul_eq_zero.mp q).imp_right sub_eq_zero.mp

lemma zero_count {A : Finset V} {v : Vec} {d : ℤ}
    (hd : ∀ i ∈ A, v i = d) (nz : d ≠ 0)
    (off : ∀ i ∉ A, v i = 0 ∨ v i = 2) :
    (∑ i ∈ Aᶜ, v i) + 2 * size v 0 = 2 * (35 - (A.card : ℤ)) := by
  have sub : level v 0 ⊆ Aᶜ := by
    intro i hi
    apply mem_compl.mpr
    intro h
    exact nz ((hd i h).symm.trans (mem_filter.mp hi).2)
  have sz : size v 0 = ∑ i ∈ Aᶜ, (if v i = 0 then (1:ℤ) else 0) := by
    rw [sum_boole]
    have e : (Aᶜ.filter fun i => v i = 0) = level v 0 := by
      ext i
      simp only [mem_filter]
      exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,h.2⟩,
        fun h => ⟨sub h,(mem_filter.mp h).2⟩⟩
    rw [e]; rfl
  have sizeO : (∑ _i ∈ Aᶜ, (2:ℤ)) = 2 * (35 - (A.card : ℤ)) := by
    rw [sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ _)]
    simp [V, mul_comm]
  rw [sz, mul_sum, ← sum_add_distrib, ← sizeO]
  apply sum_congr rfl
  intro i hi
  rcases off i (mem_compl.mp hi) with h|h <;> simp [h]

theorem force_sizes {B D E : Mat} (h : Frame B D E) (ht : Frame Bᵀ E D)
    {A : Finset V} (ha : Closed D A) (lo : 6 ≤ (A.card : ℤ)) (hi : (A.card : ℤ) ≤ 17)
    (mp : least D A.card) (ml : least E A.card) :
    A.card = 14 ∧ size (hit B A) 2 = 21 ∧ size (hit B A) 1 = 0 ∧
    size (hit B A) 3 = 0 ∧ ∀ i ∉ A, (adj B *ᵥ ind A) i = 2 := by
  obtain ⟨d,hd,p⟩ := patterns_of_frame h ha lo hi mp ml
  obtain ⟨m,q⟩ := outside h ha hd
  obtain ⟨b,eq⟩ := sharp (v := adj B *ᵥ ind A) (A:=A)
    (fun _ hi => exterior_ne_one h ht ha lo (by omega) mp ml hi)
  rw [m,q] at b eq
  have lc := level_size ml (show Flat E (hit B A) from transport h.lines h.points h.dual ha) 0
  have pc := level_size mp (adj_flat h ha) 0
  have n := hit_partition h A
  rcases p with ⟨b1,b2,b3,rfl⟩|⟨b1,b2,b3,rfl⟩
  · have up : (A.card : ℤ) ≤ 11 := by omega
    have a : (A.card : ℤ) = 11 := by
      by_contra hne
      have neg : (A.card : ℤ) * (A.card - 11 : ℤ) < 0 :=
        mul_neg_of_pos_of_neg (by omega) (by omega)
      nlinarith
    have off := eq (by rw [a]; norm_num)
    have z := zero_count hd (by decide) off
    rw [m] at z
    omega
  · have a : (A.card : ℤ) = 14 := by
      have up : (A.card : ℤ) ≤ 14 := by omega
      by_contra hne
      have neg : (A.card : ℤ) * (A.card - 14 : ℤ) < 0 :=
        mul_neg_of_pos_of_neg (by omega) (by omega)
      nlinarith
    have off := eq (by rw [a]; norm_num)
    have z := zero_count hd (by decide) off
    rw [m] at z
    refine ⟨by omega, by omega, b1, b3, ?_⟩
    intro i hi
    rcases off i hi with e|e
    · have ne : (level (adj B *ᵥ ind A) 0).Nonempty :=
        ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
      have pos : 0 < size (adj B *ᵥ ind A) 0 := by
        unfold size
        exact_mod_cast card_pos.mpr ne
      omega
    · exact e

end Cage70.Fiber
#print axioms Cage70.Fiber.force_sizes
