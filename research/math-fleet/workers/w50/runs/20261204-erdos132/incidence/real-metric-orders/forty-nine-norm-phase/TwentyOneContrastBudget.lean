import ProjectionPositivity

open scoped BigOperators
namespace Erdos132.F49TwentyOne
open Erdos132.F49Projection
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Digit := Fin 49
abbrev Band := Fin 7
abbrev Test := Fin 20
abbrev Regime := Fin 78
abbrev Scan := Fin 8 × Fin 7

def waveAtoms : List (List ℤ) := [[0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, -1, -1], [0, 1, 0, 0, 0, 0, -1], [0, 0, 0, 0, -1, -1, -1], [0, 0, -1, 0, 0, -1, -1], [0, 0, 0, -1, 0, 0, -1], [0, 0, 1, 0, 0, 0, -1], [3, -1, -3, 2, 2, -3, -1], [0, 0, 1, 0, 0, -1, -1], [1, 0, -1, 0, 1, -1, -1], [0, 0, 0, 0, -1, 0, -1], [0, 0, -1, 0, 0, -1, -1], [0, 1, 1, 0, 0, -1, -1], [0, 0, 0, 0, 0, -1, -1], [3, 2, -1, -3, -3, -1, 2], [0, 0, -1, 0, -1, 0, -1], [0, 1, 1, 0, 0, -1, -1], [0, 1, 0, 0, 0, 0, -1], [1, 0, 0, 0, 0, 0, -1], [3, -3, 2, -1, -1, 2, -3]]
def shells : List Nat := [1, 1, 1, 1, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 3, 1, 3, 3, 1, 1]
def totals : List ℤ := [-1, -2, 0, -3, -3, -2, 0, -1, -1, -1, -2, -3, 0, -2, -1, -3, 0, 0, 0, -1]
def weights : List (List ℤ) := [[8, 2, 2, 0, 2, 0, 0], [16, 6, 8, 4, 4, 4, 0], [16, 0, 4, 0, 2, -4, -4], [24, 14, 14, 8, 8, 12, 4], [24, 8, 14, 12, 14, 4, 8], [16, 4, 4, 6, 0, 4, 8], [16, 4, 2, -4, 0, 0, -4], [296, 60, -40, 88, -164, -74, 100], [24, 8, 6, -4, -2, 4, -8], [40, 8, -4, 12, -20, -8, 14], [16, 8, 4, 0, 6, 4, 4], [24, 12, 8, 14, 4, 8, 14], [32, 8, 10, -4, -6, 4, -16], [16, 4, 0, 8, 4, 6, 4], [296, -40, -164, 100, 60, 88, -74], [24, 14, 8, 4, 14, 8, 12], [32, -4, -16, 10, 4, 8, -6], [16, 0, -4, 4, -4, 0, 2], [16, 2, 0, -4, 4, -4, 0], [296, 100, -74, -164, 88, -40, 60]]
def constants : List ℤ := [-336, -1680, 336, -4032, -4032, -1680, 336, 5712, 0, 336, -1680, -4032, 672, -1680, 5712, -4032, 672, 336, 336, 5712]
def lowerCounts : List (List ℤ) := [[21, 2, 44, 44, 88, 88, 132], [21, 44, 2, 44, 88, 88, 132], [21, 44, 44, 2, 88, 88, 132], [21, 44, 44, 44, 46, 88, 132], [21, 44, 44, 44, 88, 46, 132], [21, 44, 44, 44, 88, 88, 90], [21, 2, 44, 44, 88, 132, 88], [21, 44, 2, 44, 88, 132, 88], [21, 44, 44, 2, 88, 132, 88], [21, 44, 44, 44, 46, 132, 88], [21, 44, 44, 44, 88, 90, 88], [21, 44, 44, 44, 88, 132, 46], [21, 2, 44, 44, 132, 88, 88], [21, 44, 2, 44, 132, 88, 88], [21, 44, 44, 2, 132, 88, 88], [21, 44, 44, 44, 90, 88, 88], [21, 44, 44, 44, 132, 46, 88], [21, 44, 44, 44, 132, 88, 46], [21, 2, 44, 88, 44, 88, 132], [21, 44, 2, 88, 44, 88, 132], [21, 44, 44, 46, 44, 88, 132], [21, 44, 44, 88, 2, 88, 132], [21, 44, 44, 88, 44, 46, 132], [21, 44, 44, 88, 44, 88, 90], [21, 2, 44, 88, 88, 44, 132], [21, 44, 2, 88, 88, 44, 132], [21, 44, 44, 46, 88, 44, 132], [21, 44, 44, 88, 46, 44, 132], [21, 44, 44, 88, 88, 2, 132], [21, 44, 44, 88, 88, 44, 90], [21, 2, 44, 88, 88, 88, 88], [21, 44, 2, 88, 88, 88, 88], [21, 44, 44, 46, 88, 88, 88], [21, 44, 44, 88, 46, 88, 88], [21, 44, 44, 88, 88, 46, 88], [21, 44, 44, 88, 88, 88, 46], [21, 2, 44, 88, 88, 132, 44], [21, 44, 2, 88, 88, 132, 44], [21, 44, 44, 46, 88, 132, 44], [21, 44, 44, 88, 46, 132, 44], [21, 44, 44, 88, 88, 90, 44], [21, 44, 44, 88, 88, 132, 2], [21, 2, 44, 88, 132, 44, 88], [21, 44, 2, 88, 132, 44, 88], [21, 44, 44, 46, 132, 44, 88], [21, 44, 44, 88, 90, 44, 88], [21, 44, 44, 88, 132, 2, 88], [21, 44, 44, 88, 132, 44, 46], [21, 2, 44, 88, 132, 88, 44], [21, 44, 2, 88, 132, 88, 44], [21, 44, 44, 46, 132, 88, 44], [21, 44, 44, 88, 90, 88, 44], [21, 44, 44, 88, 132, 46, 44], [21, 44, 44, 88, 132, 88, 2], [21, 2, 44, 132, 88, 44, 88], [21, 44, 2, 132, 88, 44, 88], [21, 44, 44, 90, 88, 44, 88], [21, 44, 44, 132, 46, 44, 88], [21, 44, 44, 132, 88, 2, 88], [21, 44, 44, 132, 88, 44, 46], [21, 2, 44, 132, 88, 88, 44], [21, 44, 2, 132, 88, 88, 44], [21, 44, 44, 90, 88, 88, 44], [21, 44, 44, 132, 46, 88, 44], [21, 44, 44, 132, 88, 46, 44], [21, 44, 44, 132, 88, 88, 2], [21, 2, 88, 44, 88, 88, 88], [21, 44, 46, 44, 88, 88, 88], [21, 44, 88, 2, 88, 88, 88], [21, 44, 88, 44, 46, 88, 88], [21, 44, 88, 44, 88, 46, 88], [21, 44, 88, 44, 88, 88, 46], [21, 2, 88, 88, 88, 88, 44], [21, 44, 46, 88, 88, 88, 44], [21, 44, 88, 46, 88, 88, 44], [21, 44, 88, 88, 46, 88, 44], [21, 44, 88, 88, 88, 46, 44], [21, 44, 88, 88, 88, 88, 2]]
def mixes : List (List Nat) := [[1, 0, 0, 0], [1, 0, 0, 0], [1, 1, 0, 0], [1, 0, 0, 0], [1, 1, 0, 0], [1, 1, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0], [1, 2, 0, 0], [1, 0, 0, 0], [1, 3, 0, 0], [1, 4, 0, 0], [1, 1, 0, 0], [1, 1, 0, 0], [1, 5, 0, 0], [1, 3, 0, 0], [1, 3, 0, 0], [1, 5, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0], [1, 1, 0, 0], [1, 0, 0, 0], [1, 1, 0, 0], [1, 1, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0], [1, 3, 0, 0], [1, 0, 0, 0], [1, 6, 0, 0], [1, 7, 2, 8], [1, 0, 0, 0], [1, 0, 0, 0], [1, 4, 0, 0], [1, 0, 0, 0], [1, 7, 0, 0], [1, 5, 0, 0], [1, 1, 0, 0], [1, 1, 0, 0], [1, 3, 0, 0], [1, 6, 0, 0], [1, 6, 0, 0], [1, 5, 0, 0], [1, 5, 0, 0], [1, 5, 0, 0], [1, 5, 0, 0], [1, 9, 0, 0], [1, 5, 0, 0], [1, 5, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0], [1, 6, 0, 0], [1, 0, 0, 0], [1, 10, 0, 0], [1, 10, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0], [1, 7, 2, 8], [1, 0, 0, 0], [1, 10, 0, 0], [1, 10, 0, 0], [1, 11, 0, 0], [1, 12, 0, 0], [1, 13, 0, 0], [1, 14, 3, 15], [1, 16, 0, 0], [1, 17, 0, 0], [1, 10, 0, 0], [1, 7, 0, 0], [1, 17, 0, 0], [1, 18, 0, 0], [1, 19, 0, 0], [1, 5, 0, 0]]
def caps : List ℤ := [2, 2, 8, 2, 8, 8, 2, 2, 4, 2, 14, 14, 8, 8, 8, 14, 14, 8, 2, 2, 2, 2, 2, 2, 2, 2, 8, 2, 8, 8, 2, 2, 14, 2, 4, 84, 2, 2, 14, 2, 100, 8, 8, 8, 14, 4, 4, 8, 8, 8, 8, 14, 8, 8, 2, 2, 4, 2, 8, 8, 2, 2, 84, 2, 8, 8, 14, 10, 8, 112, 10, 4, 8, 100, 4, 4, 100, 8]

def axes (g : Nat) : List Nat := if g=1 then [1,6,7,16,19,37,40,42] else [10,11,22,27,29,34,45,46]

def norm (x y : Digit) : Band := Fin.ofNat 7
  (((x.val % 7 + 7 - y.val % 7)^2)+((x.val / 7 + 7 - y.val / 7)^2))
def project (u x : Nat) := ((u%7)*(x%7)+(u/7)*(x/7))%7
def probe (t : Test) (k : Scan) (x : Digit) : ℤ :=
  let u := (axes (shells.getD t.val 0)).getD k.1.val 0
  (waveAtoms.getD t.val []).getD ((k.2.val+project u x.val)%7) 0
def total (t : Test) : ℤ := totals.getD t.val 0
def weight (t : Test) (h : Band) : ℤ := (weights.getD t.val []).getD h.val 0
def off (t : Test) (h : Band) : ℤ := if h=0 then 0 else weight t h
def constant (t : Test) : ℤ := constants.getD t.val 0
def count (S : Finset Digit) (h : Band) : ℤ :=
  ∑ x ∈ S, ∑ y ∈ S, if norm x y = h then 1 else 0
def energy (t : Test) (m : Band → ℤ) := constant t + ∑ h, off t h*m h

theorem fixed_probe : ∀ (t : Test) (x : Digit), (∑ k : Scan, probe t k x) = 8*total t := by
  decide +kernel

theorem probe_product : ∀ (t : Test) (x y : Digit),
    (∑ k : Scan, probe t k x * probe t k y) = weight t (norm x y) := by
  decide +kernel

theorem energy_constant : ∀ t : Test,
    constant t = 21*weight t 0 - 504*(total t)^2 := by decide +kernel

theorem all_energy_nonnegative (S : Finset Digit) (size : S.card = 21)
    (diagonal : count S 0 = 21) (t : Test) : 0 ≤ energy t (count S) := by
  classical
  have h := centered_nonneg S (Finset.univ : Finset Scan) (probe t) (3*total t) (8*total t)
    (fun x _ => fixed_probe t x)
  have hsum : (∑ x ∈ S, ∑ y ∈ S, ∑ k : Scan, probe t k x * probe t k y) =
      ∑ h : Band, weight t h * count S h := by
    calc
      _ = ∑ x ∈ S, ∑ y ∈ S, weight t (norm x y) := by
        simp only [probe_product]
      _ = _ := (by_label S norm (weight t)).symm
  have split (u : Band) : weight t u * count S u =
      off t u * count S u + (if u=0 then weight t 0 * count S 0 else 0) := by
    by_cases hu : u=0
    · subst u
      simp [off]
    · simp [off,hu]
  have separate : (∑ u : Band, weight t u * count S u) =
      (∑ u : Band, off t u * count S u) + weight t 0 * 21 := by
    calc
      _ = ∑ u : Band, (off t u * count S u +
          (if u=0 then weight t 0 * count S 0 else 0)) :=
        Finset.sum_congr rfl (fun u _ => split u)
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [diagonal]
  have scans : (Finset.univ : Finset Scan).card = 56 := by decide
  rw [hsum,separate,scans,size] at h
  unfold energy
  rw [energy_constant]
  nlinarith only [h]

def lower (r : Regime) (h : Band) : ℤ := (lowerCounts.getD r.val []).getD h.val 0
def cap (r : Regime) : ℤ := caps.getD r.val 0
def part (r : Regime) (j : Nat) : Nat := (mixes.getD r.val []).getD j 0
def iA (r : Regime) : Test := Fin.ofNat 20 (part r 1)
def iB (r : Regime) : Test := Fin.ofNat 20 (part r 3)
def a (r : Regime) : ℤ := part r 0
def b (r : Regime) : ℤ := part r 2
def coeff (r : Regime) (h : Band) := a r*off (iA r) h + b r*off (iB r) h
def offset (r : Regime) := a r*constant (iA r) + b r*constant (iB r)

theorem majorant : ∀ (r : Regime) (h : Band), coeff r h ≤ cap r := by decide +kernel
theorem negative : ∀ r : Regime,
    offset r + (∑ h : Band, coeff r h * lower r h) +
      cap r * (441 - ∑ h : Band, lower r h) < 0 := by decide +kernel

/-- The seventy-eight integer certificates strictly separate every eligible edge-frequency vector. -/
theorem excludes (S : Finset Digit) (size : S.card=21) (diagonal : count S 0=21)
    (allPairs : (∑ h : Band, count S h)=441)
    (r : Regime) (quotas : ∀ h, lower r h ≤ count S h) : False := by
  have ha : 0 ≤ a r := by unfold a; positivity
  have hb : 0 ≤ b r := by unfold b; positivity
  have positive := add_nonneg (mul_nonneg ha (all_energy_nonnegative S size diagonal (iA r)))
    (mul_nonneg hb (all_energy_nonnegative S size diagonal (iB r)))
  have mixed : a r*energy (iA r) (count S) + b r*energy (iB r) (count S) =
      offset r + ∑ h : Band, coeff r h * count S h := by
    simp only [energy,offset,coeff,mul_add,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
    ring
  rw [mixed] at positive
  have each (h : Band) : coeff r h * count S h ≤
      coeff r h * lower r h + cap r * (count S h - lower r h) := by
    have v := mul_le_mul_of_nonneg_right (majorant r h) (sub_nonneg.mpr (quotas h))
    nlinarith only [v]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun h _ => each h)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,allPairs] at sum
  linarith only [positive,sum,negative r]

#print axioms fixed_probe
#print axioms probe_product
#print axioms energy_constant
#print axioms all_energy_nonnegative
#print axioms majorant
#print axioms negative
#print axioms excludes
end Erdos132.F49TwentyOne
