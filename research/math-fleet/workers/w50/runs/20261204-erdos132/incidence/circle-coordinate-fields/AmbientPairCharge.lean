import FrequentInsertion
import RelativeMirrorBudget

namespace Erdos132.AmbientPairCharge
open Finset
open OMA.S_erdos_132 (pairMultiplicity)
open FrequentInsertion (Plane labels row)
open scoped Classical

noncomputable def mass (A : Finset Plane) (P : Finset ℝ) := ∑ d ∈ P, pairMultiplicity A d

/-- A palette partitions its incident spokes by their actual radius. -/
theorem row_sum (A : Finset Plane) (p : Plane) (P : Finset ℝ) :
    (∑ d ∈ P, (row A p d).card) = (A.filter fun x => dist p x ∈ P).card := by
  classical
  let F := A.filter fun x => dist p x ∈ P
  have eq : F.card = ∑ d ∈ P,(F.filter fun x => dist p x=d).card :=
    card_eq_sum_card_fiberwise (fun x hx => (mem_filter.mp (show x∈F from hx)).2)
  change _ = F.card
  rw [eq]
  apply sum_congr rfl
  intro d dp
  congr 1
  ext x
  simp only [row,F,mem_filter]
  constructor
  · rintro ⟨xb,eq⟩
    exact ⟨⟨xb,eq.symm ▸ dp⟩,eq⟩
  · rintro ⟨⟨xb,_⟩,eq⟩
    exact ⟨xb,eq⟩

theorem old_mass (A : Finset Plane) (P : Finset ℝ) :
    mass A P = mass A (P.filter fun d => d ∈ labels A) := by
  classical
  symm
  apply sum_subset (filter_subset _ _)
  intro d dp absent
  exact FrequentInsertion.absent (fun h => absent (mem_filter.mpr ⟨dp,h⟩))

theorem single (A : Finset Plane) (p : Plane) (P : Finset ℝ) :
    mass (insert p A) P ≤ mass A P + ∑d∈P,(row A p d).card := by
  have h := sum_le_sum (s:=P) (fun d _ => FrequentInsertion.insert_le A p d)
  simpa only [mass,sum_add_distrib] using h

/-- At most s retained-label incidences in total can pay for appearances
after first birth. -/
theorem birth_bound (U : ℕ → Finset Plane) (p : ℕ → Plane) (s : ℕ)
    (step : ∀ i < s, U (i+1)=insert (p i) (U i))
    (two : ∀ i < s, ∀ d, (row (U i) (p i) d).card ≤ 2)
    (old : ∀ i < s, ∀ S : Finset ℝ, S ⊆ labels (U i) →
       (∑ d∈S,(row (U i) (p i) d).card) ≤ 1)
    (P : Finset ℝ) (fresh : ∀d∈P,d∉labels (U 0)) :
    mass (U s) P ≤ 2*P.card+s := by
  classical
  have walk (j : ℕ) (js : j ≤ s) (P : Finset ℝ) (new : ∀d∈P,d∉labels (U 0)) :
      mass (U j) P ≤ 2*P.card+j := by
    induction j generalizing P with
    | zero =>
      have z : mass (U 0) P=0 := sum_eq_zero (fun d hd => FrequentInsertion.absent (new d hd))
      omega
    | succ j ih =>
      have lt : j<s := by omega
      let S := P.filter fun d => d∈labels (U j)
      let T := P.filter fun d => d∉labels (U j)
      have small := old j lt S (fun _ h => (mem_filter.mp h).2)
      have counted := ih (by omega) S (fun d hd => new d (mem_filter.mp hd).1)
      have bound : (∑ d∈T,(row (U j) (p j) d).card) ≤ 2*T.card := by
        calc
          _ ≤ ∑ _d∈T,2 := sum_le_sum (fun d _ => two j lt d)
          _ = 2*T.card := by simp [Nat.mul_comm]
      have sumSplit : (∑ d∈S,(row (U j) (p j) d).card)+(∑ d∈T,(row (U j) (p j) d).card) =
          ∑ d∈P,(row (U j) (p j) d).card :=
        sum_filter_add_sum_filter_not _ _ _
      have countSplit : S.card+T.card=P.card := card_filter_add_card_filter_not _
      have insertBound := single (U j) (p j) P
      rw [←step j lt, old_mass (U j) P] at insertBound
      change mass (U (j+1)) P ≤ mass (U j) S + _ at insertBound
      omega
  exact walk s le_rfl P fresh

/-- Adding arbitrary sites charges at most the available unordered
edges containing at least one new site. Overlap of the supplied
insertion set with the original set can only lower the bound. -/
theorem append_bound (U E : Finset Plane) (P : Finset ℝ) :
    mass (U ∪ E) P ≤ mass U P + E.card*U.card+RelativeMirrorBudget.triangular E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [RelativeMirrorBudget.triangular]
  | @insert p E absent ih =>
    have budget := single (U ∪ E) p P
    rw [row_sum] at budget
    have few : ((U ∪ E).filter fun x => dist p x∈P).card ≤ (U ∪ E).card :=
      card_le_card (filter_subset _ _)
    have total := card_union_le U E
    rw [union_insert,card_insert_of_notMem absent]
    simp only [Nat.succ_mul,RelativeMirrorBudget.triangular]
    omega

end Erdos132.AmbientPairCharge
#print axioms Erdos132.AmbientPairCharge.row_sum
#print axioms Erdos132.AmbientPairCharge.old_mass
#print axioms Erdos132.AmbientPairCharge.single
#print axioms Erdos132.AmbientPairCharge.birth_bound
#print axioms Erdos132.AmbientPairCharge.append_bound
