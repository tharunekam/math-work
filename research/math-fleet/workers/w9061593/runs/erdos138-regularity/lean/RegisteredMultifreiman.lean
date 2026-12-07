import CommonFrequencyDomain

namespace E138Regularity.Higher
open Finset OMA.AP4Counting E138Regularity E138Regularity.Cubic OMA.E138Regularity
open scoped BigOperators
open Classical

/-- Assemble the heavy values from the section theorem into an initial
single domain whose full (n+1)-dimensional density is explicit. -/
theorem seed_frequency_domain {p n : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) {δ : ℝ}
    (pos : 0 < δ) (givenSections : SimultaneousFrequencySections (n:=n) f δ) :
    ∃ (ξ : (Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ) (A : Finset (Fin (n+1) → ZMod p)),
      (δ^8*(δ/2)^10000)*(Fintype.card (Fin (n+1) → ZMod p):ℝ) ≤ A.card ∧
      ∀ w ∈ A, δ^8/2 ≤ Complex.normSq (fourierCoeff (fun x => (multiDerivative f w x:ℂ)) (ξ w)) := by
  classical
  obtain ⟨ξ,S,size,rows⟩ := givenSections
  let A := univ.filter (fun w : Fin (n+1) → ZMod p =>
    δ^8/2 ≤ Complex.normSq (fourierCoeff (fun x => (multiDerivative f w x : ℂ)) (ξ w)))
  let e := Equiv.refl (Fin (n+1))
  let E := frequencyCoordinate (p:=p) e
  let a := (δ/2)^10000
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have p0 : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have card : (Fintype.card (Fin (n+1) → ZMod p):ℝ) =
      (Fintype.card (Fin n → ZMod p):ℝ)*(p:ℝ) := by
    rw [← Fintype.card_congr E,Fintype.card_prod,Nat.cast_mul,ZMod.card]
  have every (t : Fin n → ZMod p) : (if t∈S then 1 else 0)*(a*(p:ℝ)) ≤
      ((frequencyFiber E A t).card:ℝ) := by
    by_cases hit : t∈S
    · obtain ⟨D,_,den,_,test⟩ := rows t hit e
      have Dsub : D ⊆ frequencyFiber E A t := by
        intro h hh
        apply mem_filter.mpr
        refine ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        simpa only [E,frequency_coordinate_apply] using test h hh
      rw [if_pos hit,one_mul]
      rw [density_eq_card,ZMod.card] at den
      exact ((le_div_iff₀ p0).mp den).trans (by exact_mod_cast card_le_card Dsub)
    · simp only [if_neg hit,zero_mul,Nat.cast_nonneg]
  have total := Finset.sum_le_sum (s:=univ) (fun t _ => every t)
  have one : (∑ t : Fin n → ZMod p, if t∈S then (1:ℝ) else 0)=(S.card:ℝ) := by
    simp [Finset.sum_boole]
  have all : (∑ t, ((frequencyFiber E A t).card:ℝ))=(A.card:ℝ) := by
    exact_mod_cast sum_frequency_fiber_sizes E A
  rw [← sum_mul,one,all] at total
  refine ⟨ξ,A,?_,fun w hw => (mem_filter.mp hw).2⟩
  rw [card]
  calc
    _ = (δ^8*(Fintype.card (Fin n → ZMod p):ℝ))*(a*(p:ℝ)) := by dsimp [a]; ring
    _ ≤ (S.card:ℝ)*(a*(p:ℝ)) := mul_le_mul_of_nonneg_right size (mul_nonneg a0 p0.le)
    _ ≤ _ := total

/-- Registered failure yields a SINGLE dense subset and a SINGLE chosen
frequency function. The function preserves all six-term additive relations
on every coordinate fiber of that same set. The actual Fourier coefficient
of the supported, fully differentiated coloring is heavy at every point. -/
theorem registered_multifreiman_frequency_domain {k n M P : ℕ} (hn : order k=n+3)
    (χ : ℕ → Fin 2) (prime : (P+1).Prime)
    (failure : ¬cyclicMass (order k) P M χ <
      ((P+1:ℕ):ℝ)^(order k+1)*tolerance k^(2^order k)) :
    letI : Fact ((P+1).Prime) := ⟨prime⟩
    let δ := derivativeDelta k
    let f (x : ZMod (P+1)) := balanced χ M x.val
    ∃ (ξ : (Fin (n+1) → ZMod (P+1)) → AddChar (ZMod (P+1)) ℂ)
        (B : Finset (Fin (n+1) → ZMod (P+1))),
      trimmedMass (δ^8/2) (δ^8*(δ/2)^10000) (n+1) *
          (Fintype.card (Fin (n+1) → ZMod (P+1)):ℝ) ≤ B.card ∧
      (∀ i : Fin (n+1), FrequencyLines ξ (Equiv.swap 0 i) B) ∧
      ∀ w ∈ B, δ^8/2 ≤ Complex.normSq (fourierCoeff (fun x => (multiDerivative f w x:ℂ)) (ξ w)) := by
  classical
  letI : Fact ((P+1).Prime) := ⟨prime⟩
  let δ := derivativeDelta k
  let f (x : ZMod (P+1)) := balanced χ M x.val
  have δpos : 0 < δ := (derivative_delta_bounds k).1
  obtain ⟨ξ,A,mass,heavy⟩ := seed_frequency_domain f δpos
    (registered_frequency_sections hn χ prime failure)
  let axes := List.ofFn (fun i : Fin (n+1) => Equiv.swap 0 i)
  obtain ⟨B,sub,total,laws⟩ := trim_all_tensor_coordinates f
    (fun x => balanced_one_bound χ M x.val) ξ A axes
    (show 0 < δ^8*(δ/2)^10000 by positivity) (show 0 < δ^8/2 by positivity) mass heavy
  refine ⟨ξ,B,?_,?_,fun w hw => heavy w (sub hw)⟩
  · simpa only [axes,List.length_ofFn] using total
  · intro i
    exact laws _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

end E138Regularity.Higher
