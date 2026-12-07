import SharedAnchoredBohr

namespace E138Regularity.Higher
open Finset OMA.AP4Counting E138Regularity E138Regularity.Cubic OMA.E138Regularity
open scoped BigOperators
open Classical
universe u

/-- A single vector-valued locally additive model with the numerical
rank and radius, and exact agreement on the entire common section. -/
def HasAnchoredSectionModel {I : Type u} {p n : ℕ} [Fact p.Prime]
    (ξ : (Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ) (B : Finset (Fin (n+1) → ZMod p))
    (s : Fin (n+1) → ZMod p) (h : I → Fin (n+1) → ZMod p) (i : Fin (n+1)) : Prop :=
    let C := anchoredCommonSection B s h i
    let F := fun w => AddChar.zmodAddEquiv.symm (ξ w)
    let ψ := frequencyCubeValue (n+1) F s
    ∀ r : ℕ, 1≤r → C.Nonempty → 1 ≤ density C*(4:ℝ)^r →
      ∃ (Λ : Finset (AddChar (ZMod p) ℂ)) (L : ZMod p → I → ZMod p),
        Λ.card ≤ ⌈128*(Real.log 2+((4096*r^2*(r+2)^2:ℕ):ℝ)*Real.log (1/density C))⌉₊ ∧
        L 0=0 ∧
        (∀ x ∈ complexBohr Λ (density C/(8*max 1 (Λ.card:ℝ))),
          ∀ y ∈ complexBohr Λ (density C/(8*max 1 (Λ.card:ℝ))),
            x+y∈complexBohr Λ (density C/(8*max 1 (Λ.card:ℝ))) → L (x+y)=L x+L y) ∧
        ∀ a∈C, ∀ j:I, L a j=ψ (Function.update (h j) i a)

/-- One fixed heavy Fourier map, one retained input set, and one anchor
work simultaneously for the incidence lower bound, the full line laws,
partial additivity, and exact vector-valued Bohr extensions in every
orientation and for every family of parallel sections with sufficient
common density. None of the witnesses are reselected between clauses. -/
theorem registered_shared_anchored_bohr {k n M P : ℕ} (hn : order k=n+3)
    (χ : ℕ → Fin 2) (prime : (P+1).Prime)
    (failure : ¬cyclicMass (order k) P M χ <
      ((P+1:ℕ):ℝ)^(order k+1)*tolerance k^(2^order k)) :
    letI : Fact ((P+1).Prime) := ⟨prime⟩
    let G := ZMod (P+1)
    let f (x : G) := balanced χ M x.val
    let γ := frequencyReciprocal (2^(15*k+22))
    ∃ (ξ : (Fin (n+1) → G) → AddChar G ℂ) (B : Finset (Fin (n+1) → G)) (s : Fin (n+1) → G),
      let F := fun w => AddChar.zmodAddEquiv.symm (ξ w)
      let D := CompleteFrequencyCube (fun w => w∈B) s
      let ψ := frequencyCubeValue (n+1) F s
      (∀ w∈B, (derivativeDelta k)^8/2 ≤ Complex.normSq (fourierCoeff (fun x => (multiDerivative f w x:ℂ)) (ξ w))) ∧
      (∀ i, FrequencyLines ξ (Equiv.swap 0 i) B) ∧
      (∀ h h', D h → (∀ i, h' i=0 ∨ h' i=h i) → D h') ∧
      (∀ (h : Fin (n+1) → G) (i : Fin (n+1)), h i=0 → ψ h=0) ∧
      (∀ h i (a b : G), D (Function.update h i a) → D (Function.update h i b) → D (Function.update h i (a+b)) →
        ψ (Function.update h i (a+b))=ψ (Function.update h i a)+ψ (Function.update h i b)) ∧
      γ ≤ (𝔼 h : Fin (n+1) → G, if D h then (1:ℝ) else 0) ∧
      (∀ (I : Type u) (h : I → Fin (n+1) → G) (i : Fin (n+1)), HasAnchoredSectionModel ξ B s h i) ∧
      γ ≤ 𝔼 r : Fin (n+1) → G, 𝔼 h : Fin (n+1) → G,
        if CompleteFrequencyCube (fun w => w∈B) r h ∧ D h ∧ frequencyCubeValue (n+1) F r h=ψ h then 1 else 0 := by
  classical
  letI : Fact ((P+1).Prime) := ⟨prime⟩
  let b := freimanDensityExponent (2^(2*k+8)) (n+1)
  let τ := frequencyReciprocal b
  have τpos : 0 < τ := by dsimp [τ,frequencyReciprocal]; positivity
  have nc : n+1≤k := by
    have h : order k≤k := by unfold order; split_ifs <;> omega
    omega
  obtain ⟨ξ,B,size,laws,heavy⟩ := registered_multifreiman_frequency_domain hn χ prime failure
  have den : τ ≤ 𝔼 w : Fin (n+1) → ZMod (P+1), if w∈B then (1:ℝ) else 0 := by
    have ev : (𝔼 w : Fin (n+1) → ZMod (P+1), if w∈B then (1:ℝ) else 0) =
        (B.card:ℝ)/(Fintype.card (Fin (n+1) → ZMod (P+1)):ℝ) := by
      simp [Fintype.expect_eq_sum_div_card,Finset.sum_boole]
    rw [ev]
    apply (le_div_iff₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin (n+1) → ZMod (P+1))))).mpr
    exact (mul_le_mul_of_nonneg_right (trimmed_frequency_binary_floor (2^(2*k+8)) (n+1)) (Nat.cast_nonneg _)).trans size
  have keep := many_agreeing_frequency_cubes (n+1) (fun w => w∈B)
    (fun w => AddChar.zmodAddEquiv.symm (ξ w)) (frequency_lines_intrinsic ξ B laws) τpos.le den
  have nBound : b*4^(n+1) ≤ 2^(15*k+22) := cube_frequency_exponent k (n+1) nc
  have hp := inv_anti₀ (by positivity : 0 < (2:ℝ)^(b*4^(n+1)))
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) nBound)
  have loss : frequencyReciprocal (2^(15*k+22)) ≤ τ^(4^(n+1)) := by
    simpa only [frequencyReciprocal,τ,pow_mul,inv_pow] using hp

  obtain ⟨s,hit⟩ := anchored_frequency_cube_predictor (fun w => w∈B)
    (fun w => AddChar.zmodAddEquiv.symm (ξ w)) (loss.trans keep)
  let F := fun w => AddChar.zmodAddEquiv.symm (ξ w)
  let D := CompleteFrequencyCube (fun w => w∈B) s
  let ψ := frequencyCubeValue (n+1) F s
  let good (r h : Fin (n+1) → ZMod (P+1)) :=
    CompleteFrequencyCube (fun w => w∈B) r h ∧ D h ∧ frequencyCubeValue (n+1) F r h=ψ h
  have bar (r h : Fin (n+1) → ZMod (P+1)) :
      (if good r h then (1:ℝ) else 0) ≤ (if D h then (1:ℝ) else 0) := by
    by_cases g : good r h
    · simp [g,g.2.1]
    · simp only [if_neg g]
      split <;> norm_num
  have lower := hit.trans (Finset.expect_le_expect (s:=univ) (fun r _ =>
    Finset.expect_le_expect (s:=univ) (fun h _ => bar r h)))
  rw [Fintype.expect_const] at lower
  exact ⟨ξ,B,s,heavy,laws,anchored_cube_domain_downward _ _ s,frequency_zero_side _ F s,
    anchored_frequency_partial_additivity _ _ F (frequency_lines_intrinsic ξ B laws) s,lower,
    fun _ h i => shared_anchored_bohr_extension ξ B laws s h i,hit⟩

end E138Regularity.Higher
