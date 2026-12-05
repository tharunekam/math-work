import W96QuarterCompletion
import Mathlib.NumberTheory.Real.Irrational

/-! Dense real phases provide the two alternatives in quarter-arc completion. -/

namespace W96QuarterAvailability

open W96QuarterArcs W96QuarterCompletion

/-- The doubled phases of the source visit every open interval modulo two at
arbitrarily large marks. -/
def Hits (α : ℝ) (S : Set ℕ) : Prop :=
  ∀ c ε : ℝ, 0 < ε → ∀ L : ℕ, ∃ x ∈ S, L < x ∧
    ∃ k : ℤ, |2*α*(x : ℝ) - 2*(k : ℝ) - c| < ε

/-- Find an original mark and a translate in prescribed arcs when the displacement
between the desired arc centers is less than half in doubled coordinates. -/
theorem translated_pair {α : ℝ} {S : Set ℕ} (hits : Hits α S)
    (g L : ℕ) (a b w : ℤ)
    (short : |2*α*(g : ℝ) - (2*(w : ℝ)+(b : ℝ)-(a : ℝ))| < 1/2) :
    ∃ x ∈ S, L < x ∧ nearParity α a x ∧ nearParity α b (x+g) := by
  let e : ℝ := 2*α*g - (2*(w : ℝ)+(b : ℝ)-(a : ℝ))
  let radius : ℝ := 1/4 - |e|/2
  have he : |e| < 1/2 := short
  have pos : 0 < radius := by dsimp only [radius]; linarith
  obtain ⟨x, hx, hL, k, hk⟩ := hits ((a : ℝ)-e/2) radius pos L
  obtain ⟨hl,hr⟩ := abs_lt.mp hk
  dsimp only [radius] at hl hr
  have lower := neg_abs_le e
  have upper := le_abs_self e
  refine ⟨x,hx,hL,⟨k,abs_lt.mpr ?_⟩,⟨k+w,abs_lt.mpr ?_⟩⟩
  · constructor <;> linarith only [hl,hr,lower,upper]
  · push_cast
    have shift : 2*α*(g : ℝ) = e + (2*(w : ℝ)+(b : ℝ)-(a : ℝ)) := by dsimp only [e]; ring
    constructor <;> linarith only [hl,hr,lower,upper,shift]

/-- An irrational rotation never lies on the half-integer boundary of the
doubled gap phases. -/
theorem gap_nearest {α : ℝ} (irr : Irrational α) {g : ℕ} (hg : 0 < g) :
    ∃ n : ℤ, |2*α*(g : ℝ)-(n : ℝ)| < 1/2 := by
  let x := 2*α*(g : ℝ)
  let n : ℤ := ⌊x+1/2⌋
  have hlo : (n : ℝ) ≤ x+1/2 := Int.floor_le _
  have hhi : x+1/2 < (n : ℝ)+1 := Int.lt_floor_add_one _
  have irrationalScaled := irr.mul_natCast (m := 4*g) (by omega)
  have boundary := irrationalScaled.ne_int (2*n-1)
  push_cast at boundary
  refine ⟨n, abs_lt.mpr ⟨?_, ?_⟩⟩
  · change -(1/2 : ℝ) < x-(n : ℝ)
    by_contra! le
    have eqn : x+1/2 = (n : ℝ) := by linarith
    dsimp only [x] at eqn
    exact boundary (by linarith only [eqn])
  · change x-(n : ℝ) < 1/2
    linarith

/-- The actual two open quarter-arcs give arbitrarily late repairs for every
positive gap. All late marks needed in the argument can be drawn from S. -/
theorem available {α : ℝ} {S : Set ℕ} (irr : Irrational α) (hits : Hits α S) :
    Available α {x : ℕ | x ∈ S ∧ nearParity α 1 x} := by
  intro g hg L
  obtain ⟨n, hn⟩ := gap_nearest irr hg
  by_cases even : n%2=0
  · have eqn : n = 2*(n/2) := by omega
    have cast : (n : ℝ) = 2*((n/2 : ℤ) : ℝ) := by exact_mod_cast eqn
    have phase : |2*α*(g : ℝ)-(2*((n/2 : ℤ) : ℝ)+(0 : ℤ)-(0 : ℤ))| < 1/2 := by
      simpa only [Int.cast_zero, add_zero, sub_zero, ← cast] using hn
    obtain ⟨x, _, hL, h₀, h₁⟩ := translated_pair hits g L 0 0 (n/2) phase
    exact Or.inl ⟨x,hL,h₀,h₁⟩
  · have eqn : n = 2*(n/2+1)-1 := by omega
    have cast : (n : ℝ) = 2*((n/2+1 : ℤ) : ℝ)-1 := by exact_mod_cast eqn
    have phase : |2*α*(g : ℝ)-(2*((n/2+1 : ℤ) : ℝ)+(0 : ℤ)-(1 : ℤ))| < 1/2 := by
      simpa only [Int.cast_zero, Int.cast_one, add_zero, ← cast] using hn
    obtain ⟨x, hx, hL, h₀, h₁⟩ := translated_pair hits g L 1 0 (n/2+1) phase
    exact Or.inr ⟨x,⟨hx,h₀⟩,hL,h₁⟩

end W96QuarterAvailability
