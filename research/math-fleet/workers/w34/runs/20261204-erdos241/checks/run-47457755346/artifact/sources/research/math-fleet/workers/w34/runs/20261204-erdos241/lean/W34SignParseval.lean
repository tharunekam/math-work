import W34GroupFourier

/-! # Parseval and integer counting for a real sign profile -/

open scoped BigOperators ComplexConjugate

namespace W34SignParseval

variable {B : Type*} [AddCommGroup B] [Fintype B]

noncomputable def coeff (s : B → ℤ) (χ : AddChar B ℂ) : ℂ :=
  ∑ i : B, (s i:ℂ)*χ i

noncomputable def quad (s : B → ℤ) (χ : AddChar B ℂ) : ℂ :=
  coeff s χ * conj (coeff s χ)

theorem quad_zero (s : B → ℤ) : quad s 0 = ((∑ i : B, s i):ℂ)^2 := by
  simp [quad,coeff,pow_two]

theorem quad_pairs (s : B → ℤ) (χ : AddChar B ℂ) :
    quad s χ = ∑ i : B, ∑ j : B, ((s i:ℂ)*(s j:ℂ))*χ (i-j) := by
  unfold quad coeff
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, mul_comm,
    mul_assoc, mul_left_comm]

theorem parseval (s : B → ℤ) :
    (∑ χ : AddChar B ℂ, quad s χ)=(Fintype.card B:ℂ)*((∑ i : B, (s i)^2):ℂ) := by
  classical
  calc
    _ = ∑ i : B, ∑ j : B, ∑ χ : AddChar B ℂ, ((s i:ℂ)*(s j:ℂ))*χ (i-j) := by
      simp_rw [quad_pairs]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = ∑ i : B, ∑ j : B, ((s i:ℂ)*(s j:ℂ))*(if i=j then (Fintype.card B:ℂ) else 0) := by
      simp only [← Finset.mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
    _ = _ := by
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp [mul_ite, pow_two, mul_comm, mul_left_comm, mul_assoc]

theorem two_level_count (s : B → ℤ) (c : ℤ)
    (hlevel : ∀ χ : AddChar B ℂ, χ≠0 → quad s χ=0 ∨ quad s χ=(c:ℂ)) :
    ∃ n : ℤ, 0≤n ∧ n<(Fintype.card B:ℤ) ∧
      (Fintype.card B:ℤ)*(∑ i : B, (s i)^2)=(∑ i : B, s i)^2+n*c := by
  classical
  let T := Finset.univ.filter (fun χ : AddChar B ℂ => χ≠0 ∧ quad s χ≠0)
  have h0 : (0 : AddChar B ℂ) ∉ T := by simp [T]
  have hT : T ⊆ (Finset.univ.erase (0 : AddChar B ℂ)) := by
    intro χ hχ
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hχ).2.1, Finset.mem_univ _⟩
  have hle := Finset.card_le_card hT
  have hlen := Finset.card_erase_add_one (Finset.mem_univ (0 : AddChar B ℂ))
  rw [Finset.card_univ] at hlen
  have hdual := AddChar.card_addChar_le B ℂ
  have hlt : T.card < Fintype.card B := by omega
  refine ⟨(T.card:ℤ), by positivity, by exact_mod_cast hlt, ?_⟩
  have hone (χ : AddChar B ℂ) : quad s χ =
      (if χ=0 then ((∑ i : B, s i):ℂ)^2 else 0) + (if χ∈T then (c:ℂ) else 0) := by
    by_cases hχ : χ=0
    · subst χ; simp [quad_zero, h0]
    · rcases hlevel χ hχ with hz | he
      · simp [T,hχ,hz]
      · by_cases hc : (c:ℂ)=0 <;> simp [T,hχ,he,hc]
  have hsumT : (∑ χ : AddChar B ℂ, if χ∈T then (c:ℂ) else 0)=(T.card:ℂ)*(c:ℂ) := by
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun χ : AddChar B ℂ => χ∈T)=T := by ext χ; simp
    rw [hf]
    simp [nsmul_eq_mul]
  have h : (Fintype.card B:ℂ)*((∑ i : B, (s i)^2):ℂ) =
      ((∑ i : B, s i):ℂ)^2+(T.card:ℂ)*(c:ℂ) := by
    rw [← parseval]
    simp only [hone, Finset.sum_add_distrib, hsumT]
    simp
  exact_mod_cast h

end W34SignParseval
