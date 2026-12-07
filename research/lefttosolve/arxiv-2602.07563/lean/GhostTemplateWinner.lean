import GhostOutsideEdge
import GhostDecodedRows

noncomputable section
open Set
open scoped BigOperators
namespace WastlundGhostTemplateWinner

open WastlundObservedMatching WastlundGhostPhysical WastlundGhostDecodedRows
open WastlundGhostCloneCost WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic WastlundGhostEdge

variable {K R C : Type*} [Fintype K] [DecidableEq R] [DecidableEq C]

/-- The physical support of a legal cloned matching retains all of the
augmented row and column coordinates, even in the presence of ghost edges. -/
theorem recoverSupport (r : K ↪ R ⊕ C) (c : K ↪ C) (hr : respects r c) :
    support r c=(edges r c).image (fun e => (rowId e,e.2)) := by
  classical
  ext v
  simp only [support,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨physical (r i) (c i),Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
    change (rowId (physical (r i) (c i)),c i)=v
    rw [idEmbed r c hr i]
    exact hi
  · rintro ⟨e,he,eq⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp he
    refine ⟨i,?_⟩
    rw [← eq,← hi]
    exact Prod.ext (idEmbed r c hr i).symm rfl

/-- Every cloned optimal pair has exactly the unique physical winner's
augmented support. This supplies the edge-identity hypothesis for a selected
observable template and uses only actual physical uniqueness. -/
theorem fullUnique (k : ℕ) (S : Set C) (r : K ↪ R ⊕ C) (c : K ↪ C)
    (hc : Fintype.card K=k) (w : R → C → ℝ) (x : C → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hw : ∀ r c,0 ≤ w r c) (hx : ∀ c,0 ≤ x c)
    (v : Finset (Edge R C)) (hv : uniqueBest (family k S) w x v)
    (bound : amount w x v ≤ B) (eq : (∑ j,cost w x S B (r j) (c j))=amount w x v) :
    support r c=v.image (fun e => (rowId e,e.2)) := by
  classical
  have hallowed : ∀ j, allowed S (r j) (c j) := by
    by_contra h
    exact (not_lt_of_ge (eq.le.trans bound)) (penaltyExceeds S r c w x B hB hw hx h)
  obtain ⟨hr,hen⟩ := respectsEnabled S r c hallowed
  have he : edges r c ∈ family k S := ⟨edges_legal _ _ hr,(edgesCard _ _).trans hc,hen⟩
  have hprice := (physicalScore S r c hallowed w x B).symm.trans eq
  have hwin : best (family k S) w x (edges r c) :=
    ⟨he,fun t ht => hprice.le.trans (hv.1.2 t ht)⟩
  rw [recoverSupport r c hr,hv.2 _ hwin]

/-- A fixed enumeration of the optimal support attains the same cloned
physical price and the same augmented support as any other optimum. -/
theorem enumeratedScore (v : Finset (Edge R C)) (hv : Legal v) (S : Set C) (he : enabled S v)
    (E : K ≃ (↥v)) (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) :
    (∑ i,cost w x S B (rows v hv (E i)) (cols v hv (E i)))=amount w x v :=
  (Equiv.sum_comp E (fun j : v => cost w x S B (rows v hv j) (cols v hv j))).trans
    (scoreRows v hv S he w x B)

end WastlundGhostTemplateWinner
