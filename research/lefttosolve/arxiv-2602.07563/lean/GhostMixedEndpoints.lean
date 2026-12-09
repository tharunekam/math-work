import GhostOrdinaryDistinct
import GhostBoardMatchingLimit
import GhostEmptyCube
import GhostCompetitor

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostMixedEndpoints

open WastlundExponentialBoard WastlundGhostBoardMatchingLimit WastlundGhostBoardLimit
open WastlundGhostEmptyCube WastlundGhostOrdinaryDistinct WastlundGhostStatistic
open WastlundGhostDeletion WastlundGhostMixed WastlundGhostSwitch

variable {m n : ℕ}

private theorem ghostMem {m n : ℕ} {s : Support m n} {j : Fin n} :
    j ∈ ghostColumns s ↔ (none,j) ∈ s := by
  classical
  simp [ghostColumns]

private def trim (F : Family m n) : Family m n :=
  F ∩ {s | enabled (∅ : Set (Fin n)) s}

private theorem winners (m n : ℕ) :
    ∀ᵐ a ∂boardLaw m n, ∀ F : Family m n, (trim F).Nonempty → ∀ x : Fin n → ℝ,
      ∃ s, uniqueBest (trim F) a x s ∧ (ghostColumns s).card=0 := by
  classical
  filter_upwards [ordinaryDistinct m n] with a ha
  intro F hn x
  let T := Finset.univ.filter (fun s => s∈trim F)
  have hT : T.Nonempty := by
    obtain ⟨s,hs⟩ := hn
    exact ⟨s,by simpa [T] using hs⟩
  obtain ⟨s,hs,hmin⟩ := T.exists_min_image (amount a x) hT
  have h : best (trim F) a x s := ⟨by simpa [T] using hs,
    fun t ht => hmin t (by simp [T,ht])⟩
  refine ⟨s,⟨h,fun t ht => ha t s ht.1.2 h.1.2 x (le_antisymm (ht.2 s h.1) (h.2 t ht.1))⟩,?_⟩
  have he : ghostColumns s=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact h.1.2 j (ghostMem.mp hj)
  simp [he]

/-- For any two ordinary-feasible physical families, the smaller optimum's
degree-zero indicator is one almost surely, independent of unused ghost costs. -/
theorem zero (J K : Family m n) (z : ℂ)
    (hJ : ∃ s ∈ J, enabled (∅ : Set (Fin n)) s) (hK : ∃ s ∈ K, enabled (∅ : Set (Fin n)) s) :
    (∫ a, cubeSum 0 (mixedCubes J K z 0) a ∂boardLaw m n) =
      ∫ a, cubeSum 0 (recordedCubes K z 0) a ∂boardLaw m n := by
  classical
  apply integral_congr_ae
  filter_upwards [winners m n] with a hu
  have htrim (F : Family m n) (h : ∃ s ∈ F, enabled (∅ : Set (Fin n)) s) : (trim F).Nonempty := by
    obtain ⟨s,hs,he⟩ := h
    exact ⟨s,hs,he⟩
  have hcost (x : Fin n → ℝ) : mixed (trim J) (trim K) a x z 0 = recorded (trim K) a x z 0 := by
    obtain ⟨s,hs,hsc⟩ := hu J (htrim J hJ) x
    obtain ⟨t,ht,htc⟩ := hu K (htrim K hK) x
    rw [mixed,onWinner 0 hs hsc,fullWinner _ _ _ z t ht,onWinner z ht htc]
    simp
  unfold cubeSum
  rw [degreeZero,degreeZero]
  simpa [mixedCubes,recordedCubes,trim] using hcost
    (WastlundGhostStatisticLimit.fill (∅ : Finset (Fin n)) (WastlundGhostBoardMoments.boardTotal a)
      (fun i => False.elim (Finset.notMem_empty i.val i.property)))

theorem ghostCard (s : Support m n) : (ghostColumns s).card ≤ s.card := by
  classical
  let g : ↥(ghostColumns s) → ↥s :=
    fun j => ⟨(none,j.val),ghostMem.mp j.property⟩
  have hi : Function.Injective g := by
    intro i j h
    exact Subtype.ext (congrArg (fun e : ↥s => e.val.2) h)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hi

/-- The marked smaller support cannot contain more ghost columns than its
whole cardinality. This is pointwise and needs no uniqueness assumption. -/
theorem beyond (J K : Family m n) (z : ℂ) (d : ℕ)
    (hJ : ∀ s ∈ J, s.card < d) (a : WastlundGhostOrdinaryDistinct.Board m n) :
    cubeSum d (mixedCubes J K z d) a = 0 := by
  classical
  unfold cubeSum
  apply Finset.sum_eq_zero
  intro S _
  have hf : (fun v : ↥S → ℝ => mixedCubes J K z d S (a,v)) = 0 := by
    funext v
    unfold mixedCubes mixed
    rw [absent 0 d]
    · simp
    · rintro ⟨s,hs,hc⟩
      have h : (ghostColumns s).card<d := (ghostCard s).trans_lt (hJ s hs.1.1.1)
      exact (ne_of_lt h) hc
  rw [hf]
  simp

theorem actualZero {i m n : ℕ} (hm : i+1 ≤ m) (hn : i ≤ n) (b : Fin (n+1)) (z : ℂ) :
    (∫ a, cubeSum 0 (mixedCubes (small (R:=Fin m) i univ b)
      (family (i+1) univ) z 0) a ∂boardLaw m (n+1)) =
    ∫ a, cubeSum 0 (recordedCubes (family (i+1) univ) z 0) a ∂boardLaw m (n+1) := by
  apply zero
  · obtain ⟨s, hs,_⟩ := WastlundGhostCompetitor.deletedBase hm hn b (fun _ _ => 0) (fun _ _ => le_rfl)
    exact ⟨s,⟨⟨hs.1.1,hs.1.2.1,fun _ _ => trivial⟩,hs.2⟩,hs.1.2.2⟩
  · obtain ⟨s,hs,_⟩ := WastlundGhostCompetitor.fullBase hm (Nat.succ_le_succ hn)
        (fun _ _ => 0)
    exact ⟨s,⟨hs.1,hs.2.1,fun _ _ => trivial⟩,hs.2.2⟩

theorem actualTop {i m n : ℕ} (b : Fin n) (z : ℂ) :
    (∫ a, cubeSum (i+1) (mixedCubes (small (R:=Fin m) i univ b)
      (family (i+1) univ) z (i+1)) a ∂boardLaw m n) = 0 := by
  have hz (a : WastlundGhostOrdinaryDistinct.Board m n) := beyond
    (small (R:=Fin m) i univ b) (family (i+1) univ) z (i+1)
    (fun s hs => by have h : s.card=i := hs.1.2.1; omega) a
  simp_rw [hz]
  simp

end WastlundGhostMixedEndpoints
