import ThirdGradePartition
import QuadLocalCharge

namespace Erdos132.ThreeSpokeRarity
open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (pairMultiplicity)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rational_checked :
    Erdos132.ThirdGradeKernel.paletteCheck [1,3,4,7,12] 3=true := by decide

theorem normalized_square {c z : ℝ} (cp : 0<c) (zp : 0≤z) :
    c^2*(Real.sqrt z/c)^2=z := by
  rw [div_pow,Real.sq_sqrt zp]
  field_simp [cp.ne']

theorem rational_charge {ι : Type*} (A : Finset Plane) (region : Plane→ι) (c : ℝ) (cp : 0<c)
    (same : ∀x∈A,∀y∈A,c^2*sqDist x y=3/4→region x=region y)
    (palette : ∀x∈A,∀y∈A,x≠y→region x=region y→
      c^2*sqDist x y∈([1,3,1/4,3/4,7/4]:List ℝ)) :
    pairMultiplicity A (Real.sqrt (3/4)/c) ≤ A.card := by
  classical
  have rc := normalized_square (z:=3/4) cp (by norm_num)
  apply Erdos132.ThirdGradeGeometry.partition_frequency A region ([1,3,4,7,12]:List ℕ)
    (by decide : (3:ℕ)≠0) (c:=2*c) (r:=Real.sqrt (3/4)/c) (by positivity) _ _ _ rational_checked
  · change (2*c)^2*(Real.sqrt ((3:ℝ)/4)/c)^2=3
    linear_combination 4*rc
  · intro x hx y hy eq
    apply same x hx y hy
    simpa only [sqDist,eq] using rc
  · intro x hx y hy ne cell
    have h := palette x hx y hy ne cell
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h
    · exact ⟨4,by decide,by change (2*c)^2*sqDist x y=4; linear_combination 4*h⟩
    · exact ⟨12,by decide,by change (2*c)^2*sqDist x y=12; linear_combination 4*h⟩
    · exact ⟨1,by decide,by change (2*c)^2*sqDist x y=1; linear_combination 4*h⟩
    · exact ⟨3,by decide,by change (2*c)^2*sqDist x y=3; linear_combination 4*h⟩
    · exact ⟨7,by decide,by change (2*c)^2*sqDist x y=7; linear_combination 4*h⟩

theorem quadratic_charge {ι : Type*} (A : Finset Plane) (region : Plane→ι) (c : ℝ) (cp : 0<c)
    (same : ∀x∈A,∀y∈A,c^2*sqDist x y=(2-Real.sqrt 3)/2→region x=region y)
    (palette : ∀x∈A,∀y∈A,x≠y→region x=region y→
      c^2*sqDist x y∈([1,3,(2-Real.sqrt 3)/2,1/2,(2+Real.sqrt 3)/2]:List ℝ)) :
    pairMultiplicity A (Real.sqrt ((2-Real.sqrt 3)/2)/c) ≤ A.card := by
  classical
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have lp : 0≤(2-Real.sqrt 3)/2 := by nlinarith [sq_nonneg (Real.sqrt 3-2)]
  have rc := normalized_square cp lp
  apply Erdos132.QuadraticPalette.Local.charge A region Erdos132.QuadraticPalette.low
    (Or.inl rfl) c _ cp _ _ _
  · rw [Erdos132.QuadraticPalette.ev_low]
    linear_combination 2*rc
  · intro x hx y hy eq
    apply same x hx y hy
    simpa only [sqDist,eq] using rc
  · intro x hx y hy ne cell
    have h := palette x hx y hy ne cell
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h
    · refine ⟨2,by decide,?_⟩
      simp only [Erdos132.QuadraticPalette.scaled,map_ofNat]
      linear_combination 2*h
    · refine ⟨6,by decide,?_⟩
      simp only [Erdos132.QuadraticPalette.scaled,map_ofNat]
      linear_combination 2*h
    · refine ⟨Erdos132.QuadraticPalette.low,by decide,?_⟩
      rw [Erdos132.QuadraticPalette.scaled,Erdos132.QuadraticPalette.ev_low]
      linear_combination 2*h
    · refine ⟨1,by decide,?_⟩
      simp only [Erdos132.QuadraticPalette.scaled,map_one]
      linear_combination 2*h
    · refine ⟨Erdos132.QuadraticPalette.high,by decide,?_⟩
      rw [Erdos132.QuadraticPalette.scaled,Erdos132.QuadraticPalette.ev_high]
      linear_combination 2*h

#print axioms rational_checked
#print axioms rational_charge
#print axioms quadratic_charge
end Erdos132.ThreeSpokeRarity
