import RegisteredCensus
import Parity

namespace MO515077.Registered

open OMA.S_mo_515077

/-- On every even positive level the extremum comparison counts the actual signed matrix spheres. -/
theorem even_layer_difference (n : ℕ) [NeZero n] (hn : 2 ∣ n) (d : ℕ) :
    (layerSize n (d+1) : ℤ) - (layerSize n d : ℤ) =
      translationNet n d + translationNet n ((d : ℤ)+1) := by
  apply registered_layer_difference n
  intro g a b wa wb
  exact CayleyGrowth.Parity.same_length_mod_two hn wa wb

/-- The even-level part of the registered question is equivalent to a single
sign change in the sum of the extremum imbalances at adjacent heights. -/
theorem even_unimodal_iff (n : ℕ) [NeZero n] (hn : 2 ∣ n) :
    (∃ m : ℕ, (∀ d < m, layerSize n d ≤ layerSize n (d+1)) ∧
      (∀ d ≥ m, layerSize n (d+1) ≤ layerSize n d)) ↔
    (∃ m : ℕ, (∀ d < m, 0 ≤ translationNet n d + translationNet n ((d : ℤ)+1)) ∧
      (∀ d ≥ m, translationNet n d + translationNet n ((d : ℤ)+1) ≤ 0)) := by
  constructor
  · rintro ⟨m, up, down⟩
    refine ⟨m, ?_, ?_⟩
    · intro d hd
      have h := up d hd
      have e := even_layer_difference n hn d
      omega
    · intro d hd
      have h := down d hd
      have e := even_layer_difference n hn d
      omega
  · rintro ⟨m, up, down⟩
    refine ⟨m, ?_, ?_⟩
    · intro d hd
      have h := up d hd
      have e := even_layer_difference n hn d
      omega
    · intro d hd
      have h := down d hd
      have e := even_layer_difference n hn d
      omega

#print axioms even_layer_difference
#print axioms even_unimodal_iff

end MO515077.Registered
