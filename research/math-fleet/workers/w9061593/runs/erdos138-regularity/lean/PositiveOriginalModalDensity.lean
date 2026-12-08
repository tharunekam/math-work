import OriginalModalDensity

open scoped BigOperators
open Finset Classical

namespace E138Regularity.OriginalMixedMark

/-- Exact rounding against the number of physical coordinate lines. -/
theorem positive_mode_threshold (p m : ℕ) (hp : 0 < p) (hm : 0 < m)
    (α : ℝ) (hα : 0 < α) :
    ∃ t : ℕ, ((m*p^(m-1)*(t-1) : ℕ) : ℝ) < α*(p:ℝ)^m ∧
      (α/(m:ℝ))^m*(p:ℝ)^m ≤ ((t^m : ℕ) : ℝ) := by
  let y := α/(m:ℝ)*(p:ℝ)
  let t := ⌈y⌉₊
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hy : 0 < y := mul_pos (div_pos hα hm') hp'
  have ht : 1 ≤ t := Nat.one_le_ceil_iff.mpr hy
  have down : ((t-1 : ℕ) : ℝ) < y := by
    rw [Nat.cast_sub ht, Nat.cast_one]
    have hh : (t:ℝ) < y+1 := Nat.ceil_lt_add_one hy.le
    linarith
  have exp : (p:ℝ)^m = (p:ℝ)^(m-1)*(p:ℝ) := by
    have eq : m-1+1=m := by omega
    calc
      _ = (p:ℝ)^(m-1+1) := by rw [eq]
      _ = _ := pow_succ _ _
  refine ⟨t,?_,?_⟩
  · calc
      _ = (m:ℝ)*(p:ℝ)^(m-1)*((t-1 : ℕ) : ℝ) := by
        simp only [Nat.cast_mul, Nat.cast_pow]
      _ < (m:ℝ)*(p:ℝ)^(m-1)*y := mul_lt_mul_of_pos_left down (by positivity)
      _ = α*(p:ℝ)^m := by
        rw [exp]
        dsimp only [y]
        field_simp [hm'.ne'] <;> ring
  · calc
      _ = y^m := (mul_pow _ _ _).symm
      _ ≤ (t:ℝ)^m := pow_le_pow_left₀ hy.le (Nat.le_ceil y) m
      _ = _ := by norm_cast

/-- Every original marked density d>0 gives a positive joint model with
full vertical Freiman order q. Direction density is μ/2, height density is
at least (μ/4)λ and each actual mark has origin density λ, with μ=d^(2^m)
and λ=(μ/(4m))^m. All fractions refer to the original ambient groups. -/
theorem positive_original_modal_vertical_models {G Z V : Type*} {q : ℕ}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup Z] [Fintype Z]
    [DecidableEq Z] [AddCommGroup V] (m : ℕ) (hm : 0 < m)
    (A : Finset ((Fin m → G) × Z)) (F : (Fin m → G) → Z → V) {d : ℝ} (hd : 0 < d)
    (density : d ≤ 𝔼 z : Z, 𝔼 w : Fin m → G, if (w,z) ∈ A then (1:ℝ) else 0)
    (horizontal : ∀ z i w, IsAddFreimanHom 2 {u | (Function.update w i u,z) ∈ A}
      Set.univ (fun u => F (Function.update w i u) z))
    (vertical : ∀ w, IsAddFreimanHom q {z | (w,z) ∈ A} Set.univ (F w)) :
    let μ := d^(2^m)
    let α := μ/4
    let λ' := (α/(m:ℝ))^m
    ∃ T : Finset (Fin m → G), μ/2 * (Fintype.card (Fin m → G) : ℝ) ≤ T.card ∧
      ∀ h ∈ T, ∃ (a : Fin m → G) (B : Finset Z) (tag : Z → V) (C : Z → Finset (Fin m → G)),
        α*λ'*(Fintype.card Z : ℝ) ≤ B.card ∧ IsAddFreimanHom q (B : Set Z) Set.univ tag ∧
        ∀ z ∈ B, a ∈ C z ∧ λ'*(Fintype.card (Fin m → G) : ℝ) ≤ (C z).card ∧
          ∀ x ∈ C z, (∀ S, (corner x h S,z) ∈ A) ∧
            OMA.MixedDifferenceFaces.mixed F x (x+h) z = tag z := by
  classical
  intro μ α λ'
  have hα : 0 < α := div_pos (pow_pos hd _) (by norm_num)
  have cardX : (Fintype.card (Fin m → G) : ℝ)=(Fintype.card G:ℝ)^m := by
    simp [Fintype.card_fun]
  have xpos : 0 < (Fintype.card (Fin m → G) : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨t,hs,lower⟩ := positive_mode_threshold (Fintype.card G) m Fintype.card_pos hm α hα
  rw [← cardX] at hs lower
  obtain ⟨T,large,all⟩ := dense_original_modal_vertical_models m t A F hd.le density horizontal vertical hs
  refine ⟨T,large,?_⟩
  intro h hh
  obtain ⟨a,B,tag,C,count,law,real⟩ := all h hh
  refine ⟨a,B,tag,C,?_,law,?_⟩
  · apply (mul_le_mul_iff_left₀ xpos).mp
    calc
      _ = (α*(Fintype.card Z:ℝ))*(λ'*(Fintype.card (Fin m → G):ℝ)) := by ring
      _ ≤ (α*(Fintype.card Z:ℝ))*((t^m:ℕ):ℝ) :=
        mul_le_mul_of_nonneg_left lower (by positivity)
      _ ≤ _ := count
  · intro z hz
    obtain ⟨ha,enough,actual⟩ := real z hz
    exact ⟨ha,lower.trans (by exact_mod_cast enough),actual⟩

end E138Regularity.OriginalMixedMark
