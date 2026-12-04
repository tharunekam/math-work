import GhostColumnEdgeSlice
import GhostBoardSections
import GhostStatisticLimit
import GhostColumnMeasure
import GhostColumnShare
import GhostRelabel

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostColumnSymmetry

open WastlundGhostStatistic WastlundGhostSwitch WastlundGhostDeletion WastlundGhostRelabel
open WastlundGhostStatisticLimit WastlundGhostColumnMeasure WastlundGhostColumnEdgeSlice
open WastlundGhostBoardSections
open WastlundGhostBoardMoments WastlundGhostVolume WastlundExponentialBoard

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def onSubset (e : C ≃ C) (S : Finset C) : S ≃ ↥(S.map e.toEmbedding) where
  toFun i := ⟨e i,Finset.mem_map.mpr ⟨i,i.property,rfl⟩⟩
  invFun j := ⟨e.symm j,Finset.mem_map_equiv.mp j.property⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)

theorem fillTransport (e : C ≃ C) (S : Finset C) (B : ℝ) (v : S → ℝ) :
    fill (S.map e.toEmbedding) B (coord (onSubset e S) v) = fun j => fill S B v (e.symm j) := by
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [Equiv.symm_apply_apply]
  by_cases hi : i∈S
  · have hj : e i∈S.map e.toEmbedding := Finset.mem_map.mpr ⟨i,hi,rfl⟩
    simp only [fill,dif_pos hi,dif_pos hj]
    exact evalCoord (onSubset e S) v ⟨i,hi⟩
  · have hj : e i∉S.map e.toEmbedding := by simpa only [Finset.mem_map_equiv,Equiv.symm_apply_apply] using hi
    simp [fill,hi,hj]

theorem transportFamily (e : C ≃ C) (S : Finset C) (k : ℕ) :
    changeSupport (R:=R) e '' family k (S : Set C) =
      family k (↑(S.map e.toEmbedding) : Set C) := by
  classical
  have fwd (u : C ≃ C) (V : Finset C) (s : Finset (Edge R C)) (hs : s∈family k (V : Set C)) :
      changeSupport u s∈family k (↑(V.map u.toEmbedding) : Set C) := by
    refine ⟨transportLegal u s hs.1,(Finset.card_map _).trans hs.2.1,?_⟩
    intro j hj
    obtain ⟨i,rfl⟩ := u.surjective j
    apply Finset.mem_map.mpr
    refine ⟨i,hs.2.2 i ?_,rfl⟩
    have hg : u i∈ghostColumns (changeSupport u s) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    rw [transportGhosts] at hg
    have hi : i∈ghostColumns s := by simpa only [Finset.mem_map_equiv,Equiv.symm_apply_apply] using hg
    exact (Finset.mem_filter.mp hi).2
  apply Set.Subset.antisymm
  · rintro _ ⟨s,hs,rfl⟩
    exact fwd _ _ _ hs
  · intro t ht
    have hu := fwd e.symm (S.map e.toEmbedding) t ht
    have he : (S.map e.toEmbedding).map e.symm.toEmbedding=S := e.finsetCongr.symm_apply_apply S
    rw [he] at hu
    exact ⟨changeSupport e.symm t,hu,(changeSupport e).apply_symm_apply t⟩

variable {m n : ℕ}

def permBoard (e : Fin n ≃ Fin n) : Board m n ≃ᵐ Board m n :=
  MeasurableEquiv.piCongrRight (fun _ : Fin m => coord e)

theorem permBoard_apply (e : Fin n ≃ Fin n) (a : Board m n) :
    permBoard e a = fun r j => a r (e.symm j) := by
  funext r j
  obtain ⟨i,rfl⟩ := e.surjective j
  simpa only [Equiv.symm_apply_apply] using evalCoord e (a r) i

theorem totalTransport (e : Fin n ≃ Fin n) (a : Board m n) :
    boardTotal (permBoard e a)=boardTotal a := by
  rw [permBoard_apply]
  exact Finset.sum_congr rfl fun r _ => Equiv.sum_comp e.symm (a r)

def raw (m n k d : ℕ) (z : ℂ) (S : Finset (Fin n)) :=
  ∫ a, (∫ v in cube (↥S) (boardTotal a),
    recorded (family (R:=Fin m) k univ ∩ {s | enabled (S : Set (Fin n)) s}) a
      (fill S (boardTotal a) v) z d) ∂boardLaw m n

theorem invariant (k d : ℕ) (z : ℂ) (e : Fin n ≃ Fin n) (S : Finset (Fin n)) :
    raw m n k d z (S.map e.toEmbedding) = raw m n k d z S := by
  classical
  unfold raw
  have hb : (boardLaw m n).map (permBoard e) = boardLaw m n := (boardPreserving m n e).map_eq
  conv_lhs => rw [← hb, integral_map_equiv]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a
  simp only [totalTransport]
  rw [cubeReindex (onSubset e S)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  simp only [Prod.fst, Prod.snd, totalTransport, familyRestrict]
  rw [fillTransport,permBoard_apply,←transportFamily]
  exact transportRecorded e _ a _ z d

theorem share (k d : ℕ) (z : ℂ) (b : Fin n) :
    WastlundGhostColumnShare.marked d (raw m n k d z) b =
      ((d:ℂ)/(n:ℂ))*∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d, raw m n k d z S := by
  simpa using WastlundGhostColumnShare.fraction d (raw m n k d z) (fun e S _ => invariant k d z e S) b

end WastlundGhostColumnSymmetry

#print axioms WastlundGhostColumnSymmetry.share
