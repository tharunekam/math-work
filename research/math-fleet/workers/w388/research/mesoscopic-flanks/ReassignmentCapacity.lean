prelude
import PrivateDistance
import Init.Data.List.Count

namespace PrivateDistance

private theorem mapped_sum_mono (rows : List Nat) (f g : Nat → Nat)
    (bound : ∀ p ∈ rows, f p ≤ g p) : (rows.map f).sum ≤ (rows.map g).sum := by
  induction rows with
  | nil => simp
  | cons p ps ih =>
    have first := bound p (List.mem_cons_self ..)
    have later := ih (fun q h => bound q (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem mapped_sum_strict (rows : List Nat) (f g : Nat → Nat)
    (bound : ∀ p ∈ rows, f p ≤ g p) (one : ∃ p ∈ rows, f p < g p) :
    (rows.map f).sum < (rows.map g).sum := by
  obtain ⟨q,hq,strict⟩ := one
  induction rows with
  | nil => simp at hq
  | cons p ps ih =>
    have later := fun j hj => bound j (List.mem_cons_of_mem _ hj)
    have first := bound p (List.mem_cons_self ..)
    simp only [List.map_cons,List.sum_cons]
    cases List.mem_cons.mp hq with
    | inl eq =>
      subst q
      have := mapped_sum_mono ps f g later
      omega
    | inr mem => have := ih later mem; omega

private theorem union_bound (sites rows : List Nat) (test : Nat → Nat → Bool)
    (hit : ∀ n ∈ sites, ∃ p ∈ rows, test p n=true) :
    sites.length ≤ (rows.map (fun p => sites.countP (test p))).sum := by
  induction sites with
  | nil => simp
  | cons n ns ih =>
    have old := ih (fun k hk => hit k (List.mem_cons_of_mem _ hk))
    obtain ⟨j,hj,hits⟩ := hit n (List.mem_cons_self ..)
    have gain := mapped_sum_strict rows (fun p => ns.countP (test p))
      (fun p => (n::ns).countP (test p))
      (fun p _ => by simp only [List.countP_cons]; omega)
      ⟨j,hj,by simp [hits]⟩
    simp only [List.length_cons]
    omega

/-- To change an old residue, every one of its private observations must be covered
    by another changed row. Any upper bounds on per-row residue counts therefore
    bound the total number of private observations that can be repaired at once. -/
theorem changed_row_weight_budget (allowed : Nat → Prop) (a b : Nat → Nat)
    (q : Nat) (changed sites : List Nat) (cap : Nat → Nat)
    (at_q : a q%q ≠ b q%q) (outside : ∀ p, p ∉ changed → a p%p=b p%p)
    (private_sites : ∀ u ∈ sites, u%q=a q%q ∧ ∀ p, allowed p → u%p=a p%p → p=q)
    (new_cover : ∀ u ∈ sites, ∃ p, allowed p ∧ u%p=b p%p)
    (capacity : ∀ p ∈ changed.erase q, sites.countP (fun u => decide (u%p=b p%p)) ≤ cap p) :
    sites.length ≤ ((changed.erase q).map cap).sum := by
  have hit (u : Nat) (hu : u∈sites) : ∃ p ∈ changed.erase q, decide (u%p=b p%p)=true := by
    obtain ⟨p,ok,now⟩ := new_cover u hu
    obtain ⟨oq,unique⟩ := private_sites u hu
    have ne : p≠q := fun eq => at_q (oq.symm.trans (eq ▸ now))
    have known : p∈changed := by
      cases Classical.em (p∈changed) with
      | inl yes => exact yes
      | inr no => exact False.elim (ne (unique p ok (now.trans (outside p no).symm)))
    exact ⟨p,(List.mem_erase_of_ne ne).mpr known,decide_eq_true now⟩
  exact Nat.le_trans (union_bound sites (changed.erase q) (fun p u => decide (u%p=b p%p)) hit)
    (mapped_sum_mono _ _ cap capacity)

end PrivateDistance
#print axioms PrivateDistance.changed_row_weight_budget
