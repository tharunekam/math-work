import GhostMarkedEdge
import GhostMixed

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostColumnEdgeSlice
open WastlundGhostDeletion WastlundGhostStatistic WastlundGhostSwitch
open WastlundGhostMixed WastlundGhostMarkedEdge

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

theorem familyRestrict (k : ℕ) (S : Set C) :
    family (R:=R) k univ ∩ {s | enabled S s} = family k S := by
  ext s
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,fun _ _ => trivial⟩,h.2.2⟩⟩

theorem smallRestrict (k : ℕ) (S : Set C) (b : C) :
    small (R:=R) k univ b ∩ {s | enabled S s} = small k S b := by
  ext s
  exact ⟨fun h => ⟨⟨h.1.1.1,h.1.1.2.1,h.2⟩,h.1.2⟩,
    fun h => ⟨⟨⟨h.1.1,h.1.2.1,fun _ _ => trivial⟩,h.2⟩,h.1.2.2⟩⟩

theorem ghostMem (s : Finset (Edge R C)) (j : C) : j∈ghostColumns s ↔ (none,j)∈s := by
  classical
  simp [ghostColumns]

theorem allUsed {S : Finset C} {s : Finset (Edge R C)}
    (hs : enabled (S : Set C) s) (hc : (ghostColumns s).card=S.card) :
    ghostColumns s = S := by
  apply Finset.eq_of_subset_of_card_le _ hc.ge
  intro j hj
  exact hs j ((ghostMem s j).mp hj)

theorem markedExact (k : ℕ) (S : Finset C) (b : C) (hb : b∈S)
    (w : R → C → ℝ) (x : C → ℝ) (z : ℂ) :
    marked (family (R:=R) k (S : Set C)) b w x z S.card =
    recorded (family (R:=R) k (S : Set C)) w x z S.card := by
  classical
  unfold marked recorded
  apply Finset.sum_congr rfl
  intro s _
  split_ifs with ht hu hu
  · rfl
  · exact (hu ⟨ht.1,ht.2.1⟩).elim
  · have he := allUsed hu.1.1.1.2.2 hu.2
    have hg : b ∈ ghostColumns s := he.symm ▸ hb
    exact (ht ⟨hu.1, hu.2, (ghostMem s b).mp hg⟩).elim
  · rfl

theorem smallAbsent (k : ℕ) (S : Finset C) (b : C) (hb : b∈S)
    (w : R → C → ℝ) (x : C → ℝ) (z : ℂ) :
    recorded (small (R:=R) k (S : Set C) b) w x z S.card = 0 := by
  apply absent
  rintro ⟨s,hs,hc⟩
  have hg : b ∈ ghostColumns s := (allUsed hs.1.1.1.2.2 hc).symm ▸ hb
  exact hs.1.1.2 (none,b) ((ghostMem s b).mp hg) rfl

theorem slice (k : ℕ) (S : Finset C) (b : C) (hb : b∉S)
    (w : R → C → ℝ) (x : C → ℝ) (hw : ∀ r c,0 ≤ w r c) (hx : ∀ c,0 ≤ x c)
    (p v : Finset (Edge R C)) (hp : uniqueBest (small k (S : Set C) b) w x p)
    (hv : uniqueBest (family (k+1) (S : Set C)) w x v)
    (B : ℝ) (hB : amount w x v ≤ B) (z : ℂ) :
    (∫ t in (0:ℝ)..B, z*recorded (family (k+1) (↑(insert b S) : Set C)) w
      (Function.update x b t) z (S.card+1)) =
    mixed (small k (S : Set C) b) (family (k+1) (S : Set C)) w x z S.card -
    recorded (small k (S : Set C) b) w x z S.card := by
  classical
  have hm (t : ℝ) := markedExact (R:=R) (k+1) (insert b S) b (Finset.mem_insert_self _ _)
    w (Function.update x b t) z
  simp only [Finset.card_insert_of_notMem hb,Finset.coe_insert] at hm ⊢
  simp_rw [← hm]
  rw [integrate k (S : Set C) b hb w x hw hx p v hp hv B hB z S.card]
  by_cases hc : (ghostColumns p).card=S.card
  · rw [if_pos hc, ← hc, mixedWinner _ _ w x z p v hp hv, onWinner z hp rfl]
  · have hnone : ¬∃s, uniqueBest (small k (S : Set C) b) w x s ∧
        (ghostColumns s).card=S.card := by
      rintro ⟨s,hs,hsc⟩
      exact hc ((uniqueEq hs hp) ▸ hsc)
    rw [if_neg hc, mixed, absent 0 _ hnone, absent z _ hnone]
    simp

end WastlundGhostColumnEdgeSlice

#print axioms WastlundGhostColumnEdgeSlice.slice
#print axioms WastlundGhostColumnEdgeSlice.smallAbsent
