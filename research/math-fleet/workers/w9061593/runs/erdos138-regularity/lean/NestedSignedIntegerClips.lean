import Mathlib

namespace E138Regularity.Straightening
open Finset

private theorem integer_affine_interval_between {b d lo hi i j k : ℤ} (ij : i≤j) (jk : j≤k)
    (left : lo≤b+i*d ∧ b+i*d≤hi) (right : lo≤b+k*d ∧ b+k*d≤hi) :
    lo≤b+j*d ∧ b+j*d≤hi := by
  by_cases pos : 0≤d
  · exact ⟨left.1.trans (add_le_add_right (mul_le_mul_of_nonneg_right ij pos) _),
      (add_le_add_right (mul_le_mul_of_nonneg_right jk pos) _).trans right.2⟩
  · have neg : d≤0 := le_of_not_ge pos
    exact ⟨right.1.trans (add_le_add_right (mul_le_mul_of_nonpos_right jk neg) _),
      (add_le_add_right (mul_le_mul_of_nonpos_right ij neg) _).trans left.2⟩

/-- Intersect all inherited physical supports on one signed terminal block.
Each lift interval can be strict on both sides of the original block. The
complete conjunction nevertheless gives a single interval of indices. -/
theorem simultaneous_integer_affine_clips {I : Type*} [Fintype I] (W : ℕ)
    (base step lower upper : I → ℤ) :
    let S := (range W).filter (fun j : ℕ => ∀ i, lower i≤base i+(j:ℤ)*step i ∧
      base i+(j:ℤ)*step i≤upper i)
    S=∅ ∨ ∃ u v : ℕ, u≤v ∧ v<W ∧ S=Icc u v := by
  classical
  intro S
  by_cases non : S.Nonempty
  · let u := S.min' non
    let v := S.max' non
    have hu : u∈S := min'_mem _ _
    have hv : v∈S := max'_mem _ _
    have start : u≤v := min'_le _ _ hv
    have endBound : v<W := mem_range.mp (mem_filter.mp hv).1
    refine Or.inr ⟨u,v,start,endBound,?_⟩
    ext j
    constructor
    · intro hj
      exact mem_Icc.mpr ⟨min'_le _ _ hj, le_max' _ _ hj⟩
    · intro hj
      obtain ⟨uj,jv⟩ := mem_Icc.mp hj
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (jv.trans_lt endBound),?_⟩
      intro i
      exact integer_affine_interval_between (by exact_mod_cast uj) (by exact_mod_cast jv)
        ((mem_filter.mp hu).2 i) ((mem_filter.mp hv).2 i)
  · exact Or.inl (not_nonempty_iff_eq_empty.mp non)

/-- Each inherited parent uses one nonnegative common stride whose total
ordinary drift over its input block is smaller than the target prime. The
residue of a displaced site then has precisely one of two integer lifts. -/
theorem unique_positive_parent_lift {p a q y K : ℤ} (pp : 0<p) (root : 0≤a ∧ a<p)
    (step : 0≤q) (support : 0≤y ∧ y<K) (drift : q*K≤p) :
    ∃! n : ℤ, 0≤n ∧ n≤1 ∧ (a+q*y)%p=a+q*y-n*p := by
  have lower : 0≤a+q*y := add_nonneg root.1 (mul_nonneg step support.1)
  have upper : a+q*y<2*p := by
    have cap := (mul_le_mul_of_nonneg_left support.2.le step).trans drift
    omega
  have rem (v n : ℤ) (low : 0≤v-n*p) (high : v-n*p<p) : v%p=v-n*p := by
    calc
      _ = ((v-n*p)+n*p)%p := congrArg (fun z : ℤ => z%p) (by ring)
      _ = (v-n*p)%p := Int.add_mul_emod_self_right _ _ _
      _ = _ := Int.emod_eq_of_lt low high
  by_cases first : a+q*y<p
  · refine ⟨0,⟨by decide,by decide,by simpa using rem (a+q*y) 0 (by simpa using lower) (by simpa using first)⟩,?_⟩
    rintro n ⟨low,high,eq⟩
    have own := Int.emod_eq_of_lt lower first
    rcases (show n=0 ∨ n=1 by omega) with h|h
    · exact h
    · subst n
      simp only [one_mul] at eq
      omega
  · have low : 0≤a+q*y-p := by omega
    have high : a+q*y-p<p := by omega
    have own := rem (a+q*y) 1 (by simpa using low) (by simpa using high)
    refine ⟨1,⟨by decide,by decide,own⟩,?_⟩
    rintro n ⟨nl,nh,eq⟩
    rcases (show n=0 ∨ n=1 by omega) with h|h
    · subst n
      simp only [zero_mul,sub_zero] at eq
      simp only [one_mul] at own
      omega
    · exact h

/-- After fixing a terminal signed lift and the two ancestor lifts, all
three source coordinates are ordinary integer affine functions of the
same terminal parameter. This keeps the original signed nonzero stride. -/
theorem three_original_signed_coordinates (x d a₁ q₁ a₀ q₀ n₂ p₂ n₁ p₁ n₀ p₀ j : ℤ) :
    let y := x+j*d-n₂*p₂
    let z := a₁+q₁*y-n₁*p₁
    let w := a₀+q₀*z-n₀*p₀
    y=(x-n₂*p₂)+j*d ∧ z=(a₁+q₁*(x-n₂*p₂)-n₁*p₁)+j*(q₁*d) ∧
      w=(a₀+q₀*(a₁+q₁*(x-n₂*p₂)-n₁*p₁)-n₀*p₀)+j*(q₀*q₁*d) := by
  dsimp only
  constructor
  · ring
  constructor <;> ring

end E138Regularity.Straightening
