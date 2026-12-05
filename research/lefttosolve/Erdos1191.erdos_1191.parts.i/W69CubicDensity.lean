import W69Cubic
import W69GrammarCount
import W69GrammarExact
import W69Density
import Mathlib.Data.Nat.Choose.Sum

/-! # Exact populations and the critical Sidon lower density of the ternary family -/

namespace W69Cubic

private theorem evaluated_word (a b c : ℕ) :
    Nat.ofDigits 3 (W69Grammar.word a b c).reverse = mark a b c :=
  (W69Grammar.word_value a b c).trans (mark_eq a b c).symm

theorem canonical_digits (a b c : ℕ) :
    (Nat.digits 3 (mark a b c)).reverse = W69Grammar.word a b c := by
  rw [← evaluated_word]
  exact W69Grammar.word_canonical a b c

/-- The displayed grammar recognizes exactly the canonical expansions of the family. -/
theorem language_eq :
    W69Grammar.grammar.language = (fun n => (Nat.digits 3 n).reverse) '' family := by
  ext w
  constructor
  · intro hw
    obtain ⟨a,b,c,rfl⟩ := (W69Grammar.mem_language_iff w).mp hw
    exact ⟨mark a b c, ⟨a,b,c,rfl⟩, canonical_digits _ _ _⟩
  · rintro ⟨_, ⟨a,b,c,rfl⟩, rfl⟩
    change (Nat.digits 3 (mark a b c)).reverse ∈ W69Grammar.grammar.language
    rw [canonical_digits]
    exact (W69Grammar.mem_language_iff _).mpr ⟨a,b,c,rfl⟩

private def markTriple (p : ℕ × ℕ × ℕ) := mark p.1 p.2.1 p.2.2

private theorem triple_injective : Function.Injective markTriple := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  apply W69Grammar.word_injective
  change W69Grammar.word a b c = W69Grammar.word d e f
  rw [← canonical_digits, ← canonical_digits]
  exact congrArg (fun n => (Nat.digits 3 n).reverse) h

theorem family_infinite : family.Infinite := by
  let f := fun a => mark a 0 0
  have hf : Function.Injective f := by
    intro x y he
    have h : (x, 0, 0) = (y, 0, 0) := triple_injective he
    exact congrArg Prod.fst h
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨a,rfl⟩
  exact ⟨a,0,0,rfl⟩

theorem mark_lt_cutoff (a b c t : ℕ) :
    mark a b c < 3^(12*t+6) ↔ a+b+c ≤ t := by
  have hl := congrArg List.length (canonical_digits a b c)
  rw [List.length_reverse, W69Grammar.word_length] at hl
  rw [← Nat.digits_length_le_iff (by decide : 1 < 3), hl]
  omega

theorem exact_count (t : ℕ) :
    (family ∩ Set.Icc 1 (3^(12*t+6)-1)).ncard = (t+3).choose 3 := by
  obtain ⟨P, hcard, hmem⟩ := W69Grammar.parameter_count t
  have eq : family ∩ Set.Icc 1 (3^(12*t+6)-1) = (P.image markTriple : Set ℕ) := by
    ext n
    constructor
    · rintro ⟨⟨a,b,c,rfl⟩, hlo, hhi⟩
      have hp : 0 < (3 : ℕ)^(12*t+6) := by positivity
      have ht := (mark_lt_cutoff a b c t).mp (by omega)
      exact Finset.mem_image.mpr ⟨(a,b,c), (hmem a b c).mpr ht, rfl⟩
    · intro hn
      obtain ⟨⟨a,b,c⟩, hP, rfl⟩ := Finset.mem_image.mp hn
      change mark a b c ∈ family ∧ 1 ≤ mark a b c ∧ mark a b c ≤ _
      have hlt := (mark_lt_cutoff a b c t).mpr ((hmem a b c).mp hP)
      exact ⟨⟨a,b,c,rfl⟩, Nat.succ_le_of_lt (by rw [mark_eq]; positivity), by omega⟩
  rw [eq, Set.ncard_coe_finset, Finset.card_image_of_injective _ triple_injective, hcard]

/-- The exact normalized conclusion of Erdős 1191(i) for this infinite Sidon family. -/
theorem critical_liminf :
    Filter.liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((family ∩ Set.Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) *
        Real.log x ^ (1 / 2 : ℝ))) Filter.atTop = 0 := by
  apply W69Density.liminf_zero_of_sparse_dyadic_ranks
  intro d N _
  let t := max 8 (max d N)
  let k := t + 3
  have ht : 8 ≤ t := le_max_left _ _
  have hd : d ≤ t := (le_max_left d N).trans (le_max_right _ _)
  have hN : N ≤ t := (le_max_right d N).trans (le_max_right _ _)
  have hdk : d ≤ 2^k := (show d ≤ k by dsimp [k]; omega).trans Nat.lt_two_pow_self.le
  have hkk : k ≤ 2^k := Nat.lt_two_pow_self.le
  have hsmall : d * k * (2^k)^2 ≤ 3^(12*t+6)-1 := by
    have he : k*4 < 12*t+6 := by dsimp [k]; omega
    have hp : d*k*(2^k)^2 < 3^(12*t+6) := calc
      _ ≤ ((2^k)*(2^k))*((2^k)^2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hdk hkk)
      _ = 2^(k*4) := by rw [pow_mul]; ring
      _ ≤ 3^(k*4) := Nat.pow_le_pow_left (by decide) _
      _ < _ := Nat.pow_lt_pow_right (by decide) he
    omega
  refine ⟨k, hN.trans (by dsimp [k]; omega), ?_⟩
  calc
    _ ≤ (family ∩ Set.Icc 1 (3^(12*t+6)-1)).ncard :=
      Set.ncard_le_ncard (fun _ h => ⟨h.1,h.2.1,h.2.2.trans hsmall⟩)
        ((Set.finite_Icc _ _).subset Set.inter_subset_right)
    _ = k.choose 3 := exact_count t
    _ ≤ 2^k := by
      rw [← Nat.sum_range_choose k]
      exact Finset.single_le_sum (fun i _ => Nat.zero_le (k.choose i))
        (Finset.mem_range.mpr (by dsimp [k]; omega : 3 < k+1))

end W69Cubic
