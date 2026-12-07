import FieldQuotaEnumerated
import OMAStatements.S_erdos_132

namespace Erdos132.FieldQuota
open Erdos132.PlanarGram (Plane)
open OMA.S_erdos_132 (pairMultiplicity)
open Finset

private theorem labelled_count {α : Type*} (xs : List α) (f : α → Nat) (c : Nat) (p : α → Bool)
    (agree : ∀ x∈xs, f x=c ↔ p x=true) : (xs.map f).count c=(xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have h := agree a (by simp)
    have tail := ih (fun x hx => agree x (List.mem_cons_of_mem _ hx))
    by_cases eq : f a=c
    · simp [List.count_cons,eq,h.mp eq,tail]
    · have no : p a=false := by
        cases e : p a with
        | false => rfl
        | true => exact False.elim (eq (h.mpr e))
      simp [List.count_cons,eq,Ne.symm eq,no,tail]

/-- A list containing one orientation of each physical unordered pair recovers
exactly the canonical division of the directed edge count by two. -/
theorem physical_count (A : Finset Plane) (pairs : List (Plane × Plane))
    (complete : (pairs++pairs.map Prod.swap).Perm A.offDiag.toList)
    (label : Plane × Plane → Nat) (c : Nat) (d : ℝ)
    (measured : ∀ e∈pairs, label e=c ↔ dist e.1 e.2=d) :
    (pairs.map label).count c=pairMultiplicity A d := by
  classical
  let isD := fun (e : Plane × Plane) => decide (dist e.1 e.2=d)
  let selected := A.offDiag.toList.filter isD
  have fset : selected.toFinset=A.offDiag.filter (fun e => dist e.1 e.2=d) := by
    ext e
    simp [selected,isD]
  have nd : selected.Nodup := by
    apply List.Nodup.filter
    simp
  have count : (A.offDiag.filter (fun e => dist e.1 e.2=d)).card=selected.length := by
    rw [←fset]
    exact List.toFinset_card_of_nodup nd
  have reverse : ((pairs.map Prod.swap).filter isD).length=(pairs.filter isD).length := by
    rw [List.filter_map,List.length_map]
    congr 1
    apply List.filter_congr
    intro e _
    simp only [Function.comp_apply,isD,Prod.fst_swap,Prod.snd_swap,dist_comm e.2 e.1]
  have split := (complete.filter isD).length_eq
  change ((pairs++pairs.map Prod.swap).filter isD).length=selected.length at split
  rw [List.filter_append,List.length_append,reverse] at split
  have marks : (pairs.map label).count c=(pairs.filter isD).length := by
    apply labelled_count
    intro e he
    simpa [isD] using measured e he
  change _=(A.offDiag.filter (fun e => dist e.1 e.2=d)).card/2
  rw [marks,count]
  omega

end Erdos132.FieldQuota

#print axioms Erdos132.FieldQuota.physical_count
