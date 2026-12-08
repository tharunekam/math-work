import ProjectionPositivity

open scoped BigOperators
namespace Erdos132.F49TwentyProjection
open Erdos132.F49Projection
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Site := Fin 49
abbrev Scan := Fin 8 × Fin 7

def axes : List Nat := [1, 6, 7, 16, 19, 37, 40, 42]

def waves : List (List ℤ) := [[-1, -1, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 1, -1, 1], [-1, 0, -1, 0, 0, -1, 1], [-1, 0, -1, 0, -1, 0, 0]]

def weights : List (List ℤ) := [[16, 6, 8, 4, 4, 4, 0], [8, 2, 2, 0, 2, 0, 0], [32, 10, -6, -16, 8, -4, 4], [32, 12, 0, -8, 12, 0, 8], [24, 14, 8, 4, 14, 8, 12]]

def sums : List ℤ := [-2, -1, 0, -2, -3]

def which : List Nat := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 2, 3, 4, 2, 3, 2]

def rows : List (List ℤ) := [[20, 44, 42, 42, 84, 84, 84], [20, 42, 44, 42, 84, 84, 84], [20, 42, 42, 44, 84, 84, 84], [20, 42, 42, 42, 86, 84, 84], [20, 42, 42, 42, 84, 86, 84], [20, 42, 42, 42, 84, 84, 86], [20, 44, 42, 84, 42, 84, 84], [20, 42, 44, 84, 42, 84, 84], [20, 42, 42, 86, 42, 84, 84], [20, 42, 42, 84, 44, 84, 84], [20, 42, 42, 84, 42, 86, 84], [20, 42, 42, 84, 42, 84, 86], [20, 44, 42, 84, 84, 42, 84], [20, 42, 44, 84, 84, 42, 84], [20, 42, 42, 86, 84, 42, 84], [20, 42, 42, 84, 86, 42, 84], [20, 42, 42, 84, 84, 44, 84], [20, 42, 42, 84, 84, 42, 86], [20, 44, 42, 84, 84, 84, 42], [20, 42, 44, 84, 84, 84, 42], [20, 42, 42, 86, 84, 84, 42], [20, 42, 42, 84, 86, 84, 42], [20, 42, 42, 84, 84, 86, 42], [20, 42, 42, 84, 84, 84, 44]]


def row (i : Fin 24) (h : Fin 7) : ℤ := ((rows.getD i.val []).getD h.val 0)
def chart (i : Fin 24) : Fin 5 := Fin.ofNat 5 (which.getD i.val 0)
def wt (r : Fin 5) (h : Fin 7) : ℤ := (weights.getD r.val []).getD h.val 0
def wave (r : Fin 5) (j : Nat) : ℤ := (waves.getD r.val []).getD (j % 7) 0
def total (r : Fin 5) : ℤ := sums.getD r.val 0
def project (u x : Nat) : Nat := ((u % 7) * (x % 7) + (u / 7) * (x / 7)) % 7
def residueNorm (x y : Site) : Fin 7 :=
  Fin.ofNat 7 (((x.val % 7 + 7 - y.val % 7)^2) + ((x.val / 7 + 7 - y.val / 7)^2))
def probe (r : Fin 5) (k : Scan) (x : Site) : ℤ :=
  wave r (k.2.val + project (axes.getD k.1.val 0) x.val)
def moment (r : Fin 5) (x y : Site) : ℤ := ∑ k : Scan, probe r k x * probe r k y

theorem probe_sum : ∀ (r : Fin 5) (x : Site),
    (∑ k : Scan, probe r k x) = 8 * total r := by decide +kernel

private theorem kernel0 : ∀ (r : Fin 5) (y : Site), moment r 0 y = wt r (residueNorm 0 y) := by decide +kernel
private theorem kernel1 : ∀ (r : Fin 5) (y : Site), moment r 1 y = wt r (residueNorm 1 y) := by decide +kernel
private theorem kernel2 : ∀ (r : Fin 5) (y : Site), moment r 2 y = wt r (residueNorm 2 y) := by decide +kernel
private theorem kernel3 : ∀ (r : Fin 5) (y : Site), moment r 3 y = wt r (residueNorm 3 y) := by decide +kernel
private theorem kernel4 : ∀ (r : Fin 5) (y : Site), moment r 4 y = wt r (residueNorm 4 y) := by decide +kernel
private theorem kernel5 : ∀ (r : Fin 5) (y : Site), moment r 5 y = wt r (residueNorm 5 y) := by decide +kernel
private theorem kernel6 : ∀ (r : Fin 5) (y : Site), moment r 6 y = wt r (residueNorm 6 y) := by decide +kernel
private theorem kernel7 : ∀ (r : Fin 5) (y : Site), moment r 7 y = wt r (residueNorm 7 y) := by decide +kernel
private theorem kernel8 : ∀ (r : Fin 5) (y : Site), moment r 8 y = wt r (residueNorm 8 y) := by decide +kernel
private theorem kernel9 : ∀ (r : Fin 5) (y : Site), moment r 9 y = wt r (residueNorm 9 y) := by decide +kernel
private theorem kernel10 : ∀ (r : Fin 5) (y : Site), moment r 10 y = wt r (residueNorm 10 y) := by decide +kernel
private theorem kernel11 : ∀ (r : Fin 5) (y : Site), moment r 11 y = wt r (residueNorm 11 y) := by decide +kernel
private theorem kernel12 : ∀ (r : Fin 5) (y : Site), moment r 12 y = wt r (residueNorm 12 y) := by decide +kernel
private theorem kernel13 : ∀ (r : Fin 5) (y : Site), moment r 13 y = wt r (residueNorm 13 y) := by decide +kernel
private theorem kernel14 : ∀ (r : Fin 5) (y : Site), moment r 14 y = wt r (residueNorm 14 y) := by decide +kernel
private theorem kernel15 : ∀ (r : Fin 5) (y : Site), moment r 15 y = wt r (residueNorm 15 y) := by decide +kernel
private theorem kernel16 : ∀ (r : Fin 5) (y : Site), moment r 16 y = wt r (residueNorm 16 y) := by decide +kernel
private theorem kernel17 : ∀ (r : Fin 5) (y : Site), moment r 17 y = wt r (residueNorm 17 y) := by decide +kernel
private theorem kernel18 : ∀ (r : Fin 5) (y : Site), moment r 18 y = wt r (residueNorm 18 y) := by decide +kernel
private theorem kernel19 : ∀ (r : Fin 5) (y : Site), moment r 19 y = wt r (residueNorm 19 y) := by decide +kernel
private theorem kernel20 : ∀ (r : Fin 5) (y : Site), moment r 20 y = wt r (residueNorm 20 y) := by decide +kernel
private theorem kernel21 : ∀ (r : Fin 5) (y : Site), moment r 21 y = wt r (residueNorm 21 y) := by decide +kernel
private theorem kernel22 : ∀ (r : Fin 5) (y : Site), moment r 22 y = wt r (residueNorm 22 y) := by decide +kernel
private theorem kernel23 : ∀ (r : Fin 5) (y : Site), moment r 23 y = wt r (residueNorm 23 y) := by decide +kernel
private theorem kernel24 : ∀ (r : Fin 5) (y : Site), moment r 24 y = wt r (residueNorm 24 y) := by decide +kernel
private theorem kernel25 : ∀ (r : Fin 5) (y : Site), moment r 25 y = wt r (residueNorm 25 y) := by decide +kernel
private theorem kernel26 : ∀ (r : Fin 5) (y : Site), moment r 26 y = wt r (residueNorm 26 y) := by decide +kernel
private theorem kernel27 : ∀ (r : Fin 5) (y : Site), moment r 27 y = wt r (residueNorm 27 y) := by decide +kernel
private theorem kernel28 : ∀ (r : Fin 5) (y : Site), moment r 28 y = wt r (residueNorm 28 y) := by decide +kernel
private theorem kernel29 : ∀ (r : Fin 5) (y : Site), moment r 29 y = wt r (residueNorm 29 y) := by decide +kernel
private theorem kernel30 : ∀ (r : Fin 5) (y : Site), moment r 30 y = wt r (residueNorm 30 y) := by decide +kernel
private theorem kernel31 : ∀ (r : Fin 5) (y : Site), moment r 31 y = wt r (residueNorm 31 y) := by decide +kernel
private theorem kernel32 : ∀ (r : Fin 5) (y : Site), moment r 32 y = wt r (residueNorm 32 y) := by decide +kernel
private theorem kernel33 : ∀ (r : Fin 5) (y : Site), moment r 33 y = wt r (residueNorm 33 y) := by decide +kernel
private theorem kernel34 : ∀ (r : Fin 5) (y : Site), moment r 34 y = wt r (residueNorm 34 y) := by decide +kernel
private theorem kernel35 : ∀ (r : Fin 5) (y : Site), moment r 35 y = wt r (residueNorm 35 y) := by decide +kernel
private theorem kernel36 : ∀ (r : Fin 5) (y : Site), moment r 36 y = wt r (residueNorm 36 y) := by decide +kernel
private theorem kernel37 : ∀ (r : Fin 5) (y : Site), moment r 37 y = wt r (residueNorm 37 y) := by decide +kernel
private theorem kernel38 : ∀ (r : Fin 5) (y : Site), moment r 38 y = wt r (residueNorm 38 y) := by decide +kernel
private theorem kernel39 : ∀ (r : Fin 5) (y : Site), moment r 39 y = wt r (residueNorm 39 y) := by decide +kernel
private theorem kernel40 : ∀ (r : Fin 5) (y : Site), moment r 40 y = wt r (residueNorm 40 y) := by decide +kernel
private theorem kernel41 : ∀ (r : Fin 5) (y : Site), moment r 41 y = wt r (residueNorm 41 y) := by decide +kernel
private theorem kernel42 : ∀ (r : Fin 5) (y : Site), moment r 42 y = wt r (residueNorm 42 y) := by decide +kernel
private theorem kernel43 : ∀ (r : Fin 5) (y : Site), moment r 43 y = wt r (residueNorm 43 y) := by decide +kernel
private theorem kernel44 : ∀ (r : Fin 5) (y : Site), moment r 44 y = wt r (residueNorm 44 y) := by decide +kernel
private theorem kernel45 : ∀ (r : Fin 5) (y : Site), moment r 45 y = wt r (residueNorm 45 y) := by decide +kernel
private theorem kernel46 : ∀ (r : Fin 5) (y : Site), moment r 46 y = wt r (residueNorm 46 y) := by decide +kernel
private theorem kernel47 : ∀ (r : Fin 5) (y : Site), moment r 47 y = wt r (residueNorm 47 y) := by decide +kernel
private theorem kernel48 : ∀ (r : Fin 5) (y : Site), moment r 48 y = wt r (residueNorm 48 y) := by decide +kernel

theorem kernel_value (r : Fin 5) (x y : Site) :
    moment r x y = wt r (residueNorm x y) := by
  fin_cases x
  · exact kernel0 r y
  · exact kernel1 r y
  · exact kernel2 r y
  · exact kernel3 r y
  · exact kernel4 r y
  · exact kernel5 r y
  · exact kernel6 r y
  · exact kernel7 r y
  · exact kernel8 r y
  · exact kernel9 r y
  · exact kernel10 r y
  · exact kernel11 r y
  · exact kernel12 r y
  · exact kernel13 r y
  · exact kernel14 r y
  · exact kernel15 r y
  · exact kernel16 r y
  · exact kernel17 r y
  · exact kernel18 r y
  · exact kernel19 r y
  · exact kernel20 r y
  · exact kernel21 r y
  · exact kernel22 r y
  · exact kernel23 r y
  · exact kernel24 r y
  · exact kernel25 r y
  · exact kernel26 r y
  · exact kernel27 r y
  · exact kernel28 r y
  · exact kernel29 r y
  · exact kernel30 r y
  · exact kernel31 r y
  · exact kernel32 r y
  · exact kernel33 r y
  · exact kernel34 r y
  · exact kernel35 r y
  · exact kernel36 r y
  · exact kernel37 r y
  · exact kernel38 r y
  · exact kernel39 r y
  · exact kernel40 r y
  · exact kernel41 r y
  · exact kernel42 r y
  · exact kernel43 r y
  · exact kernel44 r y
  · exact kernel45 r y
  · exact kernel46 r y
  · exact kernel47 r y
  · exact kernel48 r y

theorem all_negative : ∀ i : Fin 24,
    (∑ h : Fin 7, wt (chart i) h * row i h) -
      2 * (3 * total (chart i)) * (8 * total (chart i)) * 20 +
      56 * (3 * total (chart i))^2 < 0 := by decide +kernel

/-- No nineteen-to-twenty norm-frequency row in the maximal twenty-point case
    can be the ordered pair histogram of a twenty-point residue set. -/
theorem excludes_twenty (S : Finset Site) (size : S.card = 20) (i : Fin 24)
    (hist : ∀ h : Fin 7, (∑ x ∈ S, ∑ y ∈ S,
      if residueNorm x y = h then (1:ℤ) else 0) = row i h) : False := by
  classical
  let r := chart i
  have h := centered_nonneg S (Finset.univ : Finset Scan) (probe r)
    (3*total r) (8*total r) (fun x _ => probe_sum r x)
  have ht : (∑ x ∈ S, ∑ y ∈ S, ∑ k : Scan, probe r k x * probe r k y) =
      ∑ c : Fin 7, wt r c * row i c := by
    calc
      _ = ∑ x ∈ S, ∑ y ∈ S, wt r (residueNorm x y) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact Finset.sum_congr rfl fun y _ => kernel_value r x y
      _ = _ := by
        rw [← by_label S residueNorm (wt r)]
        simp only [hist]
  have scans : (Finset.univ : Finset Scan).card = 56 := by decide
  rw [ht, scans, size] at h
  exact (not_lt_of_ge h) (all_negative i)

#print axioms probe_sum
#print axioms kernel_value
#print axioms all_negative
#print axioms excludes_twenty
end Erdos132.F49TwentyProjection
