import Mathlib

/-! Soundness of the packed cross-product certificate relative to the original nine-vertex packet. -/
namespace W160FastSound
open W160NinePacket

def rowOK (k : Nat) : Bool :=
  let r := W160FastPacket.row k
  let b := bank[k]!
  decide (r.1 = b.1) && decide (r.2.1 = W160Kronecker.forward (digit b.1)) &&
    decide (r.2.2 = W160Kronecker.reverse (digit b.2))

theorem quick_exact (k l : Nat) (hk : rowOK k = true) (hl : rowOK l = true) :
    W160FastPacket.quickCross k l = cross k l := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hk hl
  change W160Kronecker.scalar (W160FastPacket.row k).2.1 (W160FastPacket.row l).2.2 = _
  rw [hk.1.2, hl.2, W160Kronecker.central_digit]
  · rfl
  · intro i
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 512))
  · intro i
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 512))

theorem policy_sound (weights : Array Nat) (p : Nat × Nat)
    (rows : ∀ k, k < bank.size → rowOK k = true)
    (h : W160FastPacket.policyOK weights p = true) : policyOK weights p = true := by
  simp only [W160FastPacket.policyOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  simp only [policyOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨h.1, fun i hi => ?_⟩
  let k := selected p.2 i
  have hk : k < bank.size := (h.2 i hi).1
  have hr := rows k hk
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
  refine ⟨hk, fun j hj => ?_⟩
  have hc := (h.2 i hi).2 j hj
  change digit (W160FastPacket.row k).1 j ≤ digit weights[i]! j at hc
  rwa [hr.1.1] at hc

theorem fold_eq {A : Type*} (L : List A) (f g : A → Nat) (n : Nat)
    (h : ∀ a ∈ L, f a = g a) :
    L.foldl (fun b a => b + f a) n = L.foldl (fun b a => b + g a) n := by
  induction L generalizing n with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [h a List.mem_cons_self]
    exact ih _ (fun b hb => h b (List.mem_cons_of_mem a hb))

theorem leaf_sound (weights : Array Nat) (L : List (Nat × Nat))
    (rows : ∀ k, k < bank.size → rowOK k = true) (h : W160FastPacket.leafOK weights L = true) :
    leafOK weights L = true := by
  simp only [W160FastPacket.leafOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  have pvalid (p : Nat × Nat) (hp : p ∈ L) := policy_sound weights p rows (h.1.2 p hp)
  refine ⟨⟨h.1.1, pvalid⟩, fun i hi off hoff => ?_⟩
  have index (p : Nat × Nat) (hp : p ∈ L) (j : Nat) (hj : j < 9) :
      selected p.2 j < bank.size := by
    have hv := pvalid p hp
    simp only [policyOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hv
    exact (hv.2 j hj).1
  have cj : i+off < 9 := by omega
  have same := fold_eq L (fun p => p.1 * cross (selected p.2 i) (selected p.2 (i+off)))
      (fun p => p.1 * W160FastPacket.quickCross (selected p.2 i) (selected p.2 (i+off))) 0
      (fun p hp => by rw [quick_exact _ _ (rows _ (index p hp i hi)) (rows _ (index p hp _ cj))])
  rw [same]
  exact h.2 i hi off hoff

end W160FastSound
