import FleetHelpers.StarIncidence

namespace FleetHelpers.UnorderedCodegree
open Finset FleetHelpers.StarIncidence
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem triples_through {F : Finset (Finset V)} (hu : ∀ e∈F,e.card=3) {C : Finset V}
    (hc : C.card=2) : completions F C 1 = F.filter (C ⊆ ·) := by
  classical
  ext T
  constructor
  · intro ht
    obtain ⟨hsub,h1,hF⟩ := literal.mp ht
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp h1
    have mem : z ∈ T \ C := by simp [hz]
    have edge := hF z mem
    have hT : insert z C = T := by
      ext x
      have h : x ∈ T \ C ↔ x = z := by rw [hz,mem_singleton]
      simp only [mem_sdiff] at h
      simp only [mem_insert]
      by_cases hx : x ∈ C
      · simp [hx,hsub hx]
      · simp [hx] at h ⊢
        exact h.symm
    exact mem_filter.mpr ⟨hT ▸ edge,hsub⟩
  · intro ht
    obtain ⟨hf,hsub⟩ := mem_filter.mp ht
    have h1 : (T \ C).card = 1 := by rw [card_sdiff_of_subset hsub,hu T hf,hc]
    refine literal.mpr ⟨hsub,h1,?_⟩
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp h1
    intro x hx
    have ex : x=z := by simpa only [hz,mem_singleton] using hx
    subst x
    have hT : insert z C = T := by
      ext y
      have h : y ∈ T \ C ↔ y = z := by rw [hz,mem_singleton]
      simp only [mem_sdiff] at h
      simp only [mem_insert]
      by_cases hy : y ∈ C
      · simp [hy,hsub hy]
      · simp [hy] at h ⊢
        exact h.symm
    rwa [hT]

theorem sum_codegrees (F : Finset (Finset V)) (hu : ∀ e∈F,e.card=3) :
    (∑ C∈univ.powersetCard 2,(leaves F C).card) = 3 * F.card := by
  classical
  have row (C : Finset V) (hC : C ∈ univ.powersetCard 2) :
      (leaves F C).card = ∑ t∈F,if C ⊆ t then 1 else 0 := by
    have h := completion_count F C 1
    rw [triples_through hu (mem_powersetCard.mp hC).2,Nat.choose_one_right] at h
    rw [← h]
    simp
  rw [sum_congr rfl row,sum_comm]
  have col (T : Finset V) (ht : T ∈ F) :
      (∑ C∈univ.powersetCard 2,if C ⊆ T then 1 else 0) = 3 := by
    have eq : (univ.powersetCard 2).filter (· ⊆ T) = T.powersetCard 2 := by
      ext C
      simp [Finset.mem_powersetCard,and_comm]
    rw [← sum_filter,eq]
    simp [hu T ht]
  rw [sum_congr rfl col]
  simp [Nat.mul_comm]

theorem codegree_le (F : Finset (Finset V)) {C : Finset V} (hc : C.card=2) :
    (leaves F C).card ≤ Fintype.card V - 2 := by
  have du := Finset.card_union_of_disjoint (separate (F:=F) (C:=C) (show leaves F C ⊆ leaves F C from fun _ h => h))
  have cap := (C ∪ leaves F C).card_le_univ
  rw [du,hc] at cap
  omega

theorem binomial_fifth {m d : ℕ} (hm : 5 ≤ m) (hd : d ≤ m) :
    ((d:ℝ)/(m:ℝ))^5 ≤ (d.choose 5:ℝ)/(m.choose 5:ℝ) + 10/(m:ℝ) := by
  have positive : (0:ℝ) < (m.choose 5:ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hmpos : (0:ℝ) < m := by exact_mod_cast (by omega : 0<m)
  have hp : (0:ℝ) < (m:ℝ)^5 := by positivity
  have hh := FleetHelpers.CodegreeSampling.normalized_loss (by omega : 0<m) hd
  apply hh.trans
  apply add_le_add_right
  apply (div_le_div_iff₀ hp positive).mpr
  have power := Nat.descFactorial_le_pow m 5
  rw [Nat.descFactorial_eq_factorial_mul_choose] at power
  have realPow : (Nat.factorial 5 : ℝ) * (m.choose 5 : ℝ) ≤ (m:ℝ)^5 := by exact_mod_cast power
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left realPow (show 0 ≤ (d.choose 5:ℝ) by positivity)]

end FleetHelpers.UnorderedCodegree
