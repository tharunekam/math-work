import E39OddPrimeWitness
import Mathlib.Tactic

namespace DenseSidon.MixedRadix.PrimeReconstruction

/-- The inputs q and r already include the outer parity factor. -/
def witness (q r u v d : ℤ) : ℤ := q*u+r*v*d

def fits (q r u v a d e b c : ℤ) : Prop :=
  a*b-c*d=e*q*u ∧ c-a=e*r*v

/-- Recover the small label b and the other large label c for one orientation. -/
def recover (q r u v a d e : ℤ) : ℤ×ℤ :=
  (d+(e*witness q r u v d)/a,a+e*r*v)

def completions (q r u v a d : ℤ) : List (ℤ×ℤ) :=
  [recover q r u v a d 1,recover q r u v a d (-1)]

/-- Once the large owner and signed record are fixed, each orientation gives
exactly one possible pair of other labels. Exact integer division suffices. -/
theorem fits_iff {q r u v a d e b c : ℤ} (az : a≠0) (div : a∣witness q r u v d) :
    fits q r u v a d e b c ↔ (b,c)=recover q r u v a d e := by
  constructor
  · rintro ⟨low,high⟩
    have factor : a*(b-d)=e*witness q r u v d := by
      unfold witness
      linear_combination low+d*high
    apply Prod.ext
    · change b=d+(e*witness q r u v d)/a
      rw [←factor,Int.mul_ediv_cancel_left _ az]
      ring
    · change c=a+e*r*v
      linarith only [high]
  · intro pair
    have hb : b=d+(e*witness q r u v d)/a := congrArg Prod.fst pair
    have hc : c=a+e*r*v := congrArg Prod.snd pair
    have exactDivision := Int.mul_ediv_cancel_of_dvd
      (show a∣e*witness q r u v d by
        obtain ⟨t,ht⟩ := div
        exact ⟨e*t,by rw [ht]; ring⟩)
    rw [hb,hc]
    constructor
    · unfold witness at exactDivision ⊢
      linear_combination exactDivision
    · ring

theorem mem_completions {q r u v a d b c : ℤ} (az : a≠0) (div : a∣witness q r u v d) :
    (b,c) ∈ completions q r u v a d ↔
      fits q r u v a d 1 b c ∨ fits q r u v a d (-1) b c := by
  simp only [completions,List.mem_cons,List.not_mem_nil,or_false]
  rw [fits_iff az div,fits_iff az div]

/-- Any exact admissibility test can now be applied to just two reconstructed
pairs, including both prime windows and the original mixed-radix word equality. -/
theorem admissible_iff (test : ℤ → ℤ → Prop) {q r u v a d : ℤ}
    (az : a≠0) (div : a∣witness q r u v d) :
    (∃ b c, test b c ∧ (fits q r u v a d 1 b c ∨ fits q r u v a d (-1) b c)) ↔
      ∃ z ∈ completions q r u v a d, test z.1 z.2 := by
  constructor
  · rintro ⟨b,c,h,f⟩
    exact ⟨(b,c),(mem_completions az div).mpr f,h⟩
  · rintro ⟨⟨b,c⟩,mem,h⟩
    exact ⟨b,c,h,(mem_completions az div).mp mem⟩

/-- Three nonmultiples of three in arithmetic progression have step a multiple
of three. This can exclude one orientation before prime testing. -/
theorem three_term_units (a step : ℤ) (unit : ¬3∣a)
    (plus : ¬3∣a+step) (minus : ¬3∣a-step) : 3∣step := by
  simp only [Int.dvd_iff_emod_eq_zero] at *; omega

/-- If both orientations pass the elementary primality screen for all six
labels, both additive changes must be divisible by three. -/
theorem both_directions {q r u v a d t b₁ c₁ b₂ c₂ : ℤ} (az : a≠0)
    (factor : witness q r u v d=a*t)
    (first : fits q r u v a d 1 b₁ c₁) (other : fits q r u v a d (-1) b₂ c₂)
    (aa : ¬3∣a) (dd : ¬3∣d)
    (b₁u : ¬3∣b₁) (b₂u : ¬3∣b₂) (c₁u : ¬3∣c₁) (c₂u : ¬3∣c₂) :
    3∣r*v ∧ 3∣t := by
  have div : a∣witness q r u v d := ⟨t,factor⟩
  have f := (fits_iff az div).mp first
  have g := (fits_iff az div).mp other
  have p₁ : b₁=d+t := by
    have h := congrArg Prod.fst f
    change b₁=d+(1*witness q r u v d)/a at h
    simpa only [one_mul,factor,Int.mul_ediv_cancel_left _ az] using h
  have p₂ : b₂=d-t := by
    have h := congrArg Prod.fst g
    change b₂=d+((-1)*witness q r u v d)/a at h
    rw [factor,show (-1)*(a*t)=a*(-t) by ring,Int.mul_ediv_cancel_left _ az] at h
    simpa only [sub_eq_add_neg] using h
  have c₁e : c₁=a+r*v := by
    have h := first.2
    simp only [one_mul] at h
    linarith only [h]
  have c₂e : c₂=a-r*v := by
    have h := other.2
    simp only [neg_one_mul,neg_mul] at h
    linarith only [h]
  exact ⟨three_term_units a (r*v) aa (c₁e ▸ c₁u) (c₂e ▸ c₂u),
    three_term_units d t dd (p₁ ▸ b₁u) (p₂ ▸ b₂u)⟩

end DenseSidon.MixedRadix.PrimeReconstruction
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.fits_iff
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.mem_completions
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.admissible_iff
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.three_term_units
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.both_directions
