import GhostColumnAssembly
import GhostColumnEdgeSlice
import GhostColumnInsertCube
import GhostColumnAveraging
import GhostColumnSymmetry
import GhostActiveUniqueness

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostPhysicalColumnEdge

open WastlundExponentialBoard WastlundGhostBoardSections WastlundGhostBoardLimit
open WastlundGhostBoardMoments WastlundGhostBoardMatchingLimit WastlundGhostBoardObservable
open WastlundGhostBoardStages WastlundGhostColumnAssembly WastlundGhostColumnEdgeSlice
open WastlundGhostColumnInsertCube WastlundGhostColumnAveraging WastlundGhostPhysicalTriangle
open WastlundGhostSwitch WastlundGhostDeletion WastlundGhostStatistic WastlundGhostStatisticLimit
open WastlundGhostMixed WastlundGhostVolume

variable {m c j : ℕ}

abbrev smallV (m c j d : ℕ) (b : Fin (c+1)) (z : ℂ) :=
  recordedCubes (small (R:=Fin m) j univ b) z d
abbrev fullV (m c j d : ℕ) (z : ℂ) :=
  recordedCubes (family (R:=Fin m) (j+1) univ) z d (n:=c+1)
abbrev mixedV (m c j d : ℕ) (b : Fin (c+1)) (z : ℂ) :=
  mixedCubes (small (R:=Fin m) j univ b) (family (j+1) univ) z d

theorem zeroTerm (b : Fin (c+1)) (S : Finset (Fin (c+1))) (hb : b∈S) (z : ℂ)
    (a : Board m (c+1)) :
    term (smallV m c j S.card b z) S a=0 ∧ term (mixedV m c j S.card b z) S a=0 := by
  constructor
  · unfold term smallV recordedCubes
    simp only [smallRestrict,smallAbsent j S b hb]
    simp
  · unfold term mixedV mixedCubes mixed
    simp only [smallRestrict,smallAbsent j S b hb,zero_mul]
    simp

theorem avoiding (hm : j+1≤m) (hc : j≤c) (b : Fin (c+1)) (S : Finset (Fin (c+1)))
    (hb : b∉S) (z : ℂ) (ht : max z.re 0 * ratio (j+1) m (c+1) < 1) :
    avg (mixedV m c j S.card b z) S - avg (smallV m c j S.card b z) S =
      z * avg (fullV m c j (S.card+1) z) (insert b S) := by
  let q := ratio (j+1) m (c+1)
  have hq : 0≤q := ratio_nonnegative _ _ _
  have hs := deletedCompetitor hm hc univ b
  have hl := fullCompetitor hm (Nat.succ_le_succ hc) (univ : Set (Fin (c+1)))
  have hM := mixedBounds _ _ z S.card hq hs hl
  have hS := recordedBounds _ z S.card hq hs
  have hL := recordedBounds _ z (S.card+1) hq hl
  unfold avg
  rw [←integral_sub (outerIntegrable hM ht S) (outerIntegrable hS ht S), ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [WastlundGhostActiveUniqueness.cubeWinners (m:=m) S boardTotal,
    innerIntegrable hM,innerIntegrable hS,innerIntegrable hL,hs,hl,
    ae_nonnegative m (c+1),ae_total_nonnegative m (c+1)] with a hau hmi hsi hli hsc hlc ha hB
  let B := boardTotal a
  let M := mixedV m c j S.card b z
  let D := smallV m c j S.card b z
  let L := fullV m c j (S.card+1) z
  change (∫ v in cube (↥S) B, M S (a,v)) - (∫ v in cube (↥S) B, D S (a,v)) =
    z*(∫ y in cube (↥(insert b S)) B,L (insert b S) (a,y))
  rw [←integral_sub (hmi S) (hsi S),←integral_const_mul,
    insertion S b hb B hB _ ((hli (insert b S)).const_mul z)]
  apply integral_congr_ae
  filter_upwards [hau,ae_restrict_mem (μ:=volume) (measurableSet_Icc :
      MeasurableSet (cube (↥S) B))] with v huv hv
  let x := fill S B v
  obtain ⟨s,hsm,hsn,hsp⟩ := hsc
  obtain ⟨l,hlm,hln,hlp⟩ := hlc
  have fS := feasibleEvery _ a s hsm hsn (q*B) hsp (S:Set (Fin (c+1))) x
  have fL := feasibleEvery _ a l hlm hln (q*B) hlp (S:Set (Fin (c+1))) x
  rw [smallRestrict] at fS
  rw [familyRestrict] at fL
  obtain ⟨s',hs',_⟩ := fS
  obtain ⟨l',hl',hcost⟩ := fL
  obtain ⟨p,hp⟩ := huv (small j (S : Set _) b) ⟨s',hs'⟩ (fun _ ht' => ht'.1.2.2)
  obtain ⟨u,hu⟩ := huv (family (j+1) (S : Set _)) ⟨l',hl'⟩ (fun _ ht' => ht'.2.2)
  have huB : amount a x u ≤ B := (hu.1.2 l' hl').trans (hcost.trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (ratio_le_one (n:=c+1) hm) hB))
  have H := slice j S b hb a x ha (fill_nonnegative hB S hv) p u hp hu B huB z
  simpa only [M,D,L,mixedV,smallV,fullV,mixedCubes,recordedCubes,smallRestrict,familyRestrict,
    fillJoin,x,B] using H.symm

theorem containing (b : Fin (c+1)) (S : Finset (Fin (c+1))) (hb : b∈S) (z : ℂ) :
    avg (mixedV m c j S.card b z) S - avg (smallV m c j S.card b z) S=0 := by
  unfold avg
  simp_rw [(zeroTerm (m:=m) (j:=j) b S hb z _).1,(zeroTerm (m:=m) (j:=j) b S hb z _).2]
  simp

end WastlundGhostPhysicalColumnEdge

#print axioms WastlundGhostPhysicalColumnEdge.avoiding
#print axioms WastlundGhostPhysicalColumnEdge.containing
