import ClassifierFiberLevels

/-! # A minimal component cannot have exterior collinearity multiplicity one
Session sess-20261210-0059-a615. -/
namespace Cage70.Fiber
open Finset Matrix

lemma min_nat {D : Mat} {A : Finset V} (m : least D A.card) :
    ∀ T, Closed D T → T.Nonempty → A.card ≤ T.card := by
  intro T h nt
  exact_mod_cast m T h nt

lemma hit_swap (B : Mat) (A L : Finset V) :
    ∑ i ∈ A, hit Bᵀ L i = ∑ j ∈ L, hit B A j := by
  rw [← proj A, ← proj L]
  unfold hit
  rw [Matrix.transpose_transpose]
  conv_lhs => arg 2; ext; rw [mul_comm]
  rw [swap_sum]

lemma layer_reversed {B D E : Mat} (h : Frame B D E) (ht : Frame Bᵀ E D)
    {A : Finset V} (ha : Closed D A) (lo : 6 ≤ (A.card : ℤ)) (hi : (A.card : ℤ) ≤ 17)
    (mp : least D A.card) (ml : least E A.card)
    (sz : size (hit B A) 1 = A.card) :
    level (hit Bᵀ (level (hit B A) 1)) 1 = A := by
  let L := level (hit B A) 1
  have hl : Closed E L := level_closed (transport h.lines h.points h.dual ha) _
  have e : L.card = A.card := by exact_mod_cast (show (L.card : ℤ) = A.card from sz)
  have fl : Flat D (hit Bᵀ L) := transport ht.lines ht.points ht.dual hl
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < A.card by omega)
  have eq (i : V) (h' : i ∈ A) : hit Bᵀ L i = hit Bᵀ L j :=
    minimal_constant ha (min_nat mp) fl h' hj
  have counts := hit_swap B A L
  have onL (l : V) (hl : l ∈ L) : hit B A l = 1 := (mem_filter.mp hl).2
  rw [sum_congr rfl eq, sum_congr (s₁:=L) rfl onL,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, e] at counts
  have one : hit Bᵀ L j = 1 := mul_left_cancel₀ (by omega : (A.card : ℤ) ≠ 0) counts
  have sub : A ⊆ level (hit Bᵀ L) 1 := fun i h' =>
    mem_filter.mpr ⟨mem_univ _, (eq i h').trans one⟩
  have lo' : 6 ≤ (L.card : ℤ) := by omega
  have hi' : (L.card : ℤ) ≤ 17 := by omega
  obtain ⟨d,_,pat⟩ := patterns_of_frame ht hl lo' hi' (by rwa [e]) (by rwa [e])
  apply Eq.symm
  apply eq_of_subset_of_card_le sub
  rcases pat with u|u <;> have h' := u.1 <;> unfold size at h' <;> omega

lemma exterior {B D E : Mat} (h : Frame B D E)
    {A : Finset V} {i : V} (hi : i ∉ A) :
    (adj B *ᵥ ind A) i = ∑ j, B i j * hit B A j ∧
    ∀ j, 0 ≤ B i j * hit B A j := by
  constructor
  · rw [adj_vec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show ind A i = 0 by simp [ind, hi], mul_zero, sub_zero]
    rfl
  · intro j
    exact mul_nonneg (by rcases h.binary i j with e | e <;> omega) (hit_bounds h A j).1

theorem exterior_ne_one {B D E : Mat} (h : Frame B D E) (ht : Frame Bᵀ E D)
    {A : Finset V} (ha : Closed D A) (lo : 6 ≤ (A.card : ℤ)) (hi : (A.card : ℤ) ≤ 17)
    (mp : least D A.card) (ml : least E A.card) {i : V} (off : i ∉ A) :
    (adj B *ᵥ ind A) i ≠ 1 := by
  intro one
  obtain ⟨s,nn⟩ := exterior h off
  rw [one] at s
  let L := level (hit B A) 1
  have rev : hit Bᵀ L i = 1 := by
    unfold hit
    rw [Matrix.transpose_transpose, s]
    change ∑ j, B i j * ind L j = _
    apply sum_congr rfl
    intro j _
    have le := single_le_sum (s := univ) (f := fun j => B i j * hit B A j)
      (fun j _ => nn j) (mem_univ j)
    rw [← s] at le
    rcases h.binary i j with e|e
    · simp [e]
    · rw [e, one_mul] at le
      have ge := (hit_bounds h A j).1
      have he : hit B A j = 0 ∨ hit B A j = 1 := by omega
      rcases he with v|v <;> simp [ind, L, level, v]
  obtain ⟨_,_,pat⟩ := patterns_of_frame h ha lo hi mp ml
  rcases pat with p|p
  · apply off
    rw [← layer_reversed h ht ha lo hi mp ml p.1]
    exact mem_filter.mpr ⟨mem_univ _,rev⟩
  · have z : L = ∅ := card_eq_zero.mp (by exact_mod_cast (show (L.card : ℤ) = 0 from p.1))
    simp [z, hit, ind, Matrix.mulVec, dotProduct] at rev

end Cage70.Fiber
#print axioms Cage70.Fiber.layer_reversed
#print axioms Cage70.Fiber.exterior_ne_one
