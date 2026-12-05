import FleetHelpers.TemplateForms
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A signed stationary chamber from the exhaustive six-colour computation.
The zero-based maximal-template row is 8984, mask 9600918057186, and alcove 40.
Its multipliers are -1 on slice 0 and +2 on slice 4. -/
namespace FleetHelpers.ConcreteStationaryLeaf
open scoped BigOperators
abbrev I := Fin 6

/-- Bit index in lexicographic order on weakly increasing, nonconstant triples. -/
def wordBit (i j k : I) : Nat :=
  let l := min i.val (min j.val k.val)
  let u := max i.val (max j.val k.val)
  let v := i.val + j.val + k.val - l - u
  let base := [0, 20, 34, 43, 48, 50][l]!
  base + (v-l)*(13-l-v)/2 + (u-v) - 1

def hit (i j k : I) : ℤ :=
  if i = j ∧ j = k then 0
  else if (9600918057186 : Nat).testBit (wordBit i j k) then 1 else 0

def coeff : I → I → ℤ := ![![5, 5, (-4), 5, (-13), (-13)], ![5, (-4), 14, (-4), 5, (-13)], ![(-4), 14, (-13), 5, 14, 14], ![5, (-4), 5, (-4), 5, 14], ![(-13), 5, 14, 5, 14, 14], ![(-13), (-13), 14, 14, 14, 14]]
def generators : I → I → ℤ := ![![1, 0, 1, 1, 0, 0], ![1, 0, 1, 0, 1, 0], ![1, 0, 1, 0, 0, 1], ![0, 1, 1, 0, 0, 1], ![0, 1, 0, 1, 0, 1], ![0, 0, 1, 1, 0, 1]]

theorem mask_coeff : ∀ i j : I, coeff i j = 5 + 9 * hit 0 i j - 18 * hit 4 i j := by
  decide +kernel

theorem rays_checked : ∀ a b : I, 0 ≤ ∑ i : I, ∑ j : I,
    coeff i j * generators a i * generators b j := by
  decide +kernel

noncomputable def slice (t : I) (x : I → ℝ) : ℝ :=
  ∑ i : I, ∑ j : I, (hit t i j : ℝ) * x i * x j

theorem stationary_upper (x : I → ℝ) (D : ℝ)
    (inside : FleetHelpers.ConeCertificates.generated
      (fun a i : I => (generators a i : ℝ)) x)
    (mass : ∑ i, x i = 1)
    (h₀ : slice 0 x = D) (h₄ : slice 4 x = D) : D ≤ 5 / 9 := by
  have vertices (a b : I) : 0 ≤ ∑ i : I, ∑ j : I,
      (coeff i j : ℝ) * (generators a i : ℝ) * (generators b j : ℝ) := by
    exact_mod_cast rays_checked a b
  have quad := FleetHelpers.TemplateForms.pair_certificate
    (fun i j : I => (coeff i j : ℝ)) (fun a i : I => (generators a i : ℝ)) x inside vertices
  have split (i j : I) : (coeff i j : ℝ) * x i * x j =
      5 * x i * x j + 9 * ((hit 0 i j : ℝ) * x i * x j)
      - 18 * ((hit 4 i j : ℝ) * x i * x j) := by
    rw [mask_coeff]
    push_cast
    ring
  simp_rw [split] at quad
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, mass, mul_one] at quad
  unfold slice at h₀ h₄
  linarith

end FleetHelpers.ConcreteStationaryLeaf
