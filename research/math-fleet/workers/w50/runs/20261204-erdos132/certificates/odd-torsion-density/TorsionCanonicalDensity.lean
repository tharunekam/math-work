import TorsionAmbientBudget
import OddPlaneTransport

namespace Erdos132.TorsionCanonicalDensity

open OddGridAxis OddGridSpectrum OddOrbitPure OddRealRarity OddPlaneTransport MarkedCoreTransfer
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Arbitrary marked subsets of odd regular polygons, arbitrary ambient
points and the original OMA rare-distance operator. -/
theorem threshold {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) {A B : Finset ℂ} (gridB : B⊆grid q)
    (bA : B⊆A) (j4 : 4≤B.card) {t : ℕ} (t1 : 1≤t)
    (classes : ∀k,1≤k → B.card≤2*(1+(k-1)*(4*k+1))+1 → t≤k)
    (cut : (A.card/2+1)*(2*B.card+8*(t-1))<B.card^2*t) :
    2≤(rareDistances (model A)).card := by
  classical
  have ba := Finset.card_le_card bA
  obtain ⟨g,g1,marks,angles,energy⟩ := TorsionPhysicalDensity.geometry hz odd cop three A B gridB bA
    (Finset.card_pos.mp (by omega))
  apply le_trans ?_ (rare_bound A)
  by_contra! few
  have k := classes g g1 (by omega)
  have row := TorsionDensityBudget.restrict_classes j4 t1 k energy
  have frequency := TorsionAmbientBudget.frequency A (by omega)
  have f : (palette A).card+1≤A.card/2+1 := by omega
  have high := Nat.mul_le_mul_right (2*B.card+8*(t-1)) f
  omega

/-- Use the actual number of marked chord labels when it is known. -/
theorem label_threshold {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) {A B : Finset ℂ} (gridB : B⊆grid q)
    (bA : B⊆A) (j4 : 4≤B.card) {t : ℕ} (t1 : 1≤t)
    (classes : ∀k,1≤k → (palette B).card≤1+(k-1)*(4*k+1) → t≤k)
    (cut : (A.card/2+1)*(2*B.card+8*(t-1))<B.card^2*t) :
    2≤(rareDistances (model A)).card := by
  classical
  have ba := Finset.card_le_card bA
  obtain ⟨g,g1,_,angles,energy⟩ := TorsionPhysicalDensity.geometry hz odd cop three A B gridB bA
    (Finset.card_pos.mp (by omega))
  apply le_trans ?_ (rare_bound A)
  by_contra! few
  have k := classes g g1 (by omega)
  have row := TorsionDensityBudget.restrict_classes j4 t1 k energy
  have frequency := TorsionAmbientBudget.frequency A (by omega)
  have f : (palette A).card+1≤A.card/2+1 := by omega
  have high := Nat.mul_le_mul_right (2*B.card+8*(t-1)) f
  omega

theorem hundred_one {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) {A B : Finset ℂ} (gridB : B⊆grid q)
    (bA : B⊆A) (marks : B.card=101) (population : A.card≤359) :
    2≤(rareDistances (model A)).card := by
  apply threshold hz odd cop three gridB bA (by omega) (t:=4) (by decide)
  · intro k k1 h
    by_contra! bad
    interval_cases k <;> norm_num at h ⊢ <;> omega
  · rw [marks]
    have n : A.card/2≤179 := by omega
    omega

theorem thousand_nine {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) {A B : Finset ℂ} (gridB : B⊆grid q)
    (bA : B⊆A) (marks : B.card=1009) (population : A.card≤11601) :
    2≤(rareDistances (model A)).card := by
  apply threshold hz odd cop three gridB bA (by omega) (t:=12) (by decide)
  · intro k k1 h
    by_contra! bad
    interval_cases k <;> norm_num at h ⊢ <;> omega
  · rw [marks]
    have n : A.card/2≤5800 := by omega
    omega

theorem twenty_three {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) {A B : Finset ℂ} (gridB : B⊆grid q)
    (bA : B⊆A) (marks : B.card=23) (population : A.card≤49) :
    2≤(rareDistances (model A)).card := by
  apply threshold hz odd cop three gridB bA (by omega) (t:=3) (by decide)
  · intro k k1 h
    by_contra! bad
    interval_cases k <;> norm_num at h ⊢ <;> omega
  · rw [marks]
    have n : A.card/2≤24 := by omega
    omega

theorem rich_hundred_one {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) {A B : Finset ℂ} (gridB : B⊆grid q)
    (bA : B⊆A) (marks : B.card=101) (labels : 100≤(palette B).card) (population : A.card≤503) :
    2≤(rareDistances (model A)).card := by
  apply label_threshold hz odd cop three gridB bA (by omega) (t:=6) (by decide)
  · intro k k1 h
    by_contra! bad
    interval_cases k <;> norm_num at h ⊢ <;> omega
  · rw [marks]
    have n : A.card/2≤251 := by omega
    omega

theorem rich_thousand_nine {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) {A B : Finset ℂ} (gridB : B⊆grid q)
    (bA : B⊆A) (marks : B.card=1009) (labels : 1008≤(palette B).card) (population : A.card≤16127) :
    2≤(rareDistances (model A)).card := by
  apply label_threshold hz odd cop three gridB bA (by omega) (t:=17) (by decide)
  · intro k k1 h
    by_contra! bad
    interval_cases k <;> norm_num at h ⊢ <;> omega
  · rw [marks]
    have n : A.card/2≤8063 := by omega
    omega

/-- A polynomial form of R ≥ (j−1)/2 − 16(n/j)² for actual placements
and the exact upstream distance multiplicity. -/
theorem many {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) {A B : Finset ℂ} (gridB : B⊆grid q)
    (bA : B⊆A) (j4 : 4≤B.card) :
    B.card^2*(B.card-1)≤2*B.card^2*(rareDistances (model A)).card+32*A.card^2 := by
  classical
  have ba := Finset.card_le_card bA
  obtain ⟨g,g1,marks,angles,energy⟩ := TorsionPhysicalDensity.geometry hz odd cop three A B gridB bA
    (Finset.card_pos.mp (by omega))
  have j1 : 1≤B.card := by omega
  let j : ℝ := B.card
  let n : ℝ := A.card
  let t : ℝ := n/j
  have jp : 0<j := by exact_mod_cast (by omega : 0<B.card)
  have jr : 1≤j := by exact_mod_cast j1
  have nj : j≤n := by exact_mod_cast ba
  have tj : 1≤t := (le_div_iff₀ jp).mpr (by simpa using nj)
  have ratio : j*t=n := by dsimp [t];field_simp
  have ga : (↑(g-1):ℝ)=(g:ℝ)-1 := by rw [Nat.cast_sub g1];norm_num
  have gvalid : (1:ℝ)≤g := by exact_mod_cast g1
  have mr : j-1≤2*((palette B).card:ℝ) := by
    have eq : j≤2*((palette B).card:ℝ)+1 := by exact_mod_cast marks
    linarith
  have au : (palette B).card≤(rare A).card+(g-1)*(4*g+2) :=
    angles.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : 4*g+1≤4*g+2)) _)
  have ar : ((palette B).card:ℝ)≤((rare A).card:ℝ)+((g:ℝ)-1)*(4*g+2) := by
    rw [←ga];exact_mod_cast au
  have en : j^2*g≤(((palette A).card:ℝ)+1)*(2*j+8*((g:ℝ)-1)) := by
    rw [←ga];exact_mod_cast energy
  have fr := TorsionAmbientBudget.frequency A (by omega)
  have costN : 2*((palette A).card+1)≤2*(rare A).card+A.card := by omega
  have costR : 2*(((palette A).card:ℝ)+1)≤2*((rare A).card:ℝ)+n := by exact_mod_cast costN
  have surv := TorsionDensityBudget.half_survival (j:=j) (t:=t) (g:=(g:ℝ))
    (R:=((rare A).card:ℝ)) (Z:=((palette A).card:ℝ)+1) jr tj gvalid (by positivity) mr ar en (by
      intro few
      nlinarith only [costR,few,ratio])
  have mult := mul_le_mul_of_nonneg_left surv (sq_nonneg j)
  have expand : j^2*(j-1)≤2*j^2*((rare A).card:ℝ)+32*n^2 := by
    have id : j^2*t^2=n^2 := by rw [←mul_pow,ratio]
    nlinarith only [mult,id]
  have less : B.card^2*(B.card-1)≤2*B.card^2*(rare A).card+32*A.card^2 := by
    have a : (↑(B.card-1):ℝ)=j-1 := by dsimp [j];rw [Nat.cast_sub j1];norm_num
    rw [←a] at expand
    exact_mod_cast expand
  exact less.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (rare_bound A)) _)

#print axioms label_threshold
#print axioms twenty_three
#print axioms rich_hundred_one
#print axioms rich_thousand_nine
#print axioms many
#print axioms threshold
#print axioms hundred_one
#print axioms thousand_nine

end Erdos132.TorsionCanonicalDensity