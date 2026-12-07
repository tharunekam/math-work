import TorsionCanonicalDensity
import WeightedOldGeometry
import WeightedRarityArithmetic

namespace Erdos132.WeightedOldCanonical

open OddGridAxis OddGridSpectrum OddOrbitPure OddRealRarity OddPlaneTransport MarkedCoreTransfer
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

theorem label_threshold {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) {A B : Finset ℂ} (gridB : B⊆grid q)
    (bA : B⊆A) (j4 : 4≤B.card) {t : ℕ} (t1 : 1≤t)
    (classes : ∀k,1≤k → (palette B).card≤1+4*(2*k-1) → t≤k)
    (cut : (A.card/2+1)*(2*B.card+8*(t-1))<B.card^2*t) :
    2≤(rareDistances (model A)).card := by
  classical
  have ba := Finset.card_le_card bA
  obtain ⟨g,g1,_,angles,energy⟩ := WeightedOldGeometry.geometry hz odd cop three A B gridB bA
    (Finset.card_pos.mp (by omega))
  apply le_trans ?_ (rare_bound A)
  by_contra! few
  have k := classes g g1 (by omega)
  have row := TorsionDensityBudget.restrict_classes j4 t1 k energy
  have frequency := TorsionAmbientBudget.frequency A (by omega)
  have f : (palette A).card+1≤A.card/2+1 := by omega
  have high := Nat.mul_le_mul_right (2*B.card+8*(t-1)) f
  omega


/-- The population only enters linearly. -/
theorem many {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) {A B : Finset ℂ} (gridB : B⊆grid q)
    (bA : B⊆A) (j4 : 4≤B.card) :
    B.card*(B.card-1)≤2*B.card*(rareDistances (model A)).card+32*A.card := by
  classical
  have ba := Finset.card_le_card bA
  obtain ⟨g,g1,marks,angles,energy⟩ := WeightedOldGeometry.geometry hz odd cop three A B gridB bA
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
  have angleN : (palette B).card≤(rare A).card+8*(g-1)+4 := by omega
  have ar : ((palette B).card:ℝ)≤((rare A).card:ℝ)+8*((g:ℝ)-1)+4 := by
    rw [←ga];exact_mod_cast angleN
  have en : j^2*g≤(((palette A).card:ℝ)+1)*(2*j+8*((g:ℝ)-1)) := by
    rw [←ga];exact_mod_cast energy
  have fr := TorsionAmbientBudget.frequency A (by omega)
  have costN : 2*((palette A).card+1)≤2*(rare A).card+A.card := by omega
  have costR : 2*(((palette A).card:ℝ)+1)≤2*((rare A).card:ℝ)+n := by exact_mod_cast costN
  have surv := WeightedRarityArithmetic.half_survival (j:=j) (t:=t) (u:=(g:ℝ)-1)
    (R:=((rare A).card:ℝ)) (old:=((palette B).card:ℝ)) (Z:=((palette A).card:ℝ)+1)
    (L:=4) (C:=8) jr tj (by linarith) (by positivity) (by norm_num) (by norm_num)
    (by norm_num) mr (by linarith) (by simpa only [sub_add_cancel] using en) (by
      intro few
      nlinarith only [costR,few,ratio])
  have mult := mul_le_mul_of_nonneg_left surv jp.le
  have expand : j*(j-1)≤2*j*((rare A).card:ℝ)+32*n := by
    nlinarith only [ratio,mult]
  have less : B.card*(B.card-1)≤2*B.card*(rare A).card+32*A.card := by
    have a : (↑(B.card-1):ℝ)=j-1 := by dsimp [j];rw [Nat.cast_sub j1];norm_num
    rw [←a] at expand
    exact_mod_cast expand
  exact less.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (rare_bound A)) _)

theorem hundred_one {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) {A B : Finset ℂ} (gridB : B⊆grid q)
    (bA : B⊆A) (marks : B.card=101) (population : A.card≤569) :
    2≤(rareDistances (model A)).card := by
  classical
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<B.card by omega)
  have labels := TorsionPhysicalDensity.marked_count (show 0<q by omega) gridB hb
  apply label_threshold hz odd cop three gridB bA (by omega) (t:=7) (by decide)
  · intro k k1 h
    omega
  · rw [marks]
    have n : A.card/2≤284 := by omega
    omega

theorem thousand_nine {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) {A B : Finset ℂ} (gridB : B⊆grid q)
    (bA : B⊆A) (marks : B.card=1009) (population : A.card≤51669) :
    2≤(rareDistances (model A)).card := by
  classical
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<B.card by omega)
  have labels := TorsionPhysicalDensity.marked_count (show 0<q by omega) gridB hb
  apply label_threshold hz odd cop three gridB bA (by omega) (t:=64) (by decide)
  · intro k k1 h
    omega
  · rw [marks]
    have n : A.card/2≤25834 := by omega
    omega

theorem rich_hundred_one {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) {A B : Finset ℂ} (gridB : B⊆grid q)
    (bA : B⊆A) (marks : B.card=101) (labels : 100≤(palette B).card) (population : A.card≤889) :
    2≤(rareDistances (model A)).card := by
  classical
  apply label_threshold hz odd cop three gridB bA (by omega) (t:=13) (by decide)
  · intro k k1 h
    omega
  · rw [marks]
    have n : A.card/2≤444 := by omega
    omega

theorem rich_thousand_nine {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) {A B : Finset ℂ} (gridB : B⊆grid q)
    (bA : B⊆A) (marks : B.card=1009) (labels : 1008≤(palette B).card) (population : A.card≤85455) :
    2≤(rareDistances (model A)).card := by
  classical
  apply label_threshold hz odd cop three gridB bA (by omega) (t:=127) (by decide)
  · intro k k1 h
    omega
  · rw [marks]
    have n : A.card/2≤42727 := by omega
    omega

#print axioms many
#print axioms label_threshold
#print axioms hundred_one
#print axioms thousand_nine
#print axioms rich_hundred_one
#print axioms rich_thousand_nine

end Erdos132.WeightedOldCanonical
