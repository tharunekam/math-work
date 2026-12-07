import FrequencyPairMargin

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators
open Classical

private theorem fiber_mean {X Y Ω : Type*} [Fintype X] [Fintype Y] [Fintype Ω]
    [Nonempty X] [Nonempty Y] (E : Y×X ≃ Ω) (A : Finset Ω) {β : ℝ}
    (mass : β*(Fintype.card Ω : ℝ) ≤ A.card) :
    β ≤ 𝔼 y:Y, 𝔼 x:X, if x∈frequencyFiber E A y then (1:ℝ) else 0 := by
  classical
  have c : (Fintype.card Ω:ℝ)=(Fintype.card Y:ℝ)*(Fintype.card X:ℝ) := by
    rw [← Fintype.card_congr E,Fintype.card_prod,Nat.cast_mul]
  have ypos : 0 < (Fintype.card Y:ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Y)
  have xpos : 0 < (Fintype.card X:ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X)
  have row (S : Finset X) : (𝔼 x:X, if x∈S then (1:ℝ) else 0) =
      (S.card:ℝ)/(Fintype.card X:ℝ) := by simp [Fintype.expect_eq_sum_div_card,Finset.sum_boole]
  have sum : (∑ y, ((frequencyFiber E A y).card:ℝ))=(A.card:ℝ) := by
    exact_mod_cast sum_frequency_fiber_sizes E A
  simp only [row,Fintype.expect_eq_sum_div_card,← sum_div,sum]
  apply (le_div_iff₀ ypos).mpr
  apply (le_div_iff₀ xpos).mpr
  rw [c] at mass
  linarith only [mass]

private theorem exists_large_fiber {X Y Ω : Type*} [Fintype X] [Fintype Y] [Fintype Ω]
    [Nonempty Y] (E : Y×X ≃ Ω) (A : Finset Ω) {β : ℝ} (mass : β*(Fintype.card Ω : ℝ) ≤ A.card) :
    ∃ y:Y, β*(Fintype.card X:ℝ) ≤ (frequencyFiber E A y).card := by
  classical
  by_contra bad
  push_neg at bad
  have sum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (univ:Finset Y).Nonempty)
    (fun y _ => bad y)
  have eq : (∑ y, ((frequencyFiber E A y).card:ℝ))=(A.card:ℝ) := by
    exact_mod_cast sum_frequency_fiber_sizes E A
  rw [eq] at sum
  simp only [sum_const,card_univ,nsmul_eq_mul] at sum
  rw [← Fintype.card_congr E,Fintype.card_prod,Nat.cast_mul] at mass
  linarith only [mass,sum]

/-- Expose two distinct derivative shifts of ONE fixed lower tail. The
two rows share the same positive-density further-shift set, with density
at least half the square of the global density. -/
theorem fixed_tail_two_frequency_sections {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin (n+2) → ZMod p)) {β : ℝ} (βpos : 0 < β)
    (mass : β*(Fintype.card (Fin (n+2) → ZMod p):ℝ) ≤ A.card) (margin : 4 ≤ β^2*(p:ℝ)) :
    ∃ (t : Fin n → ZMod p) (u v : ZMod p) (C : Finset (ZMod p)), u≠v ∧ C.Nonempty ∧
      β^2/2 ≤ density C ∧ ∀ h∈C, Fin.cons h (Fin.cons u t) ∈ A ∧ Fin.cons h (Fin.cons v t) ∈ A := by
  classical
  let E : ((Fin n → ZMod p) × (ZMod p × ZMod p)) ≃ (Fin (n+2) → ZMod p) :=
    { toFun := fun z => Fin.cons z.2.2 (Fin.cons z.2.1 z.1)
      invFun := fun w => (Fin.tail (Fin.tail w),(Fin.tail w 0,w 0))
      left_inv := by rintro ⟨t,u,h⟩; simp
      right_inv := by intro w; simp }
  obtain ⟨t,size⟩ := exists_large_fiber E A mass
  let F := frequencyFiber E A t
  let idpair := Equiv.refl (ZMod p × ZMod p)
  let rows := frequencyFiber idpair F
  have avg := fiber_mean idpair F size
  obtain ⟨u,v,fresh,both⟩ := two_distinct_sections_overlap rows βpos.le avg
    (by simpa only [ZMod.card] using margin)
  let C := rows u ∩ rows v
  have den : β^2/2 ≤ density C := by
    rw [density_eq_card,ZMod.card]
    change β^2/2 ≤ 𝔼 x:ZMod p, if x∈C then (1:ℝ) else 0 at both
    simpa [Fintype.expect_eq_sum_div_card,Finset.sum_boole,ZMod.card] using both
  have pos : 0 < (C.card:ℝ) := by
    have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    rw [density_eq_card,ZMod.card] at den
    exact lt_of_lt_of_le (mul_pos (by positivity : 0 < β^2/2) pp) ((le_div_iff₀ pp).mp den)
  refine ⟨t,u,v,C,fresh,card_pos.mp (by exact_mod_cast pos),den,?_⟩
  intro h hh
  have hh' := mem_inter.mp hh
  have inA (x : ZMod p) (hx : h ∈ rows x) : Fin.cons h (Fin.cons x t) ∈ A :=
    (mem_filter.mp ((mem_filter.mp hx).2)).2
  exact ⟨inA u hh'.1,inA v hh'.2⟩

end E138Regularity.Higher
