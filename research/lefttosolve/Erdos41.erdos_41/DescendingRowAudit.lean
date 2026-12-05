module
prelude
public import FrontierInsertionIff

@[expose] public section
namespace Erdos41.DescendingRowAudit

/-- Read the row from smallest to largest by recursion on its reverse.
Each new entry must clear both exact collision masks and exceed every
old entry. -/
def check : List Nat → Bool
  | [] => true
  | x::r => check r && (r.all (fun a => decide (a<x)) &&
      (decide ((FrontierBitset.blocked r).testBit x=false) &&
       decide ((FrontierExactBitset.twiceMask r).testBit (2*x)=false)))

private theorem one_value (r : List Nat) (s : Nat) (same : ∀a∈r,a=s) :
    PrefixTransplant.B3 (fun x => x∈r) := by
  intro u v hu hv lu lv _
  have left : u=List.replicate 3 s := List.eq_replicate_iff.mpr ⟨lu,fun x hx => same x (hu x hx)⟩
  have right : v=List.replicate 3 s := List.eq_replicate_iff.mpr ⟨lv,fun x hx => same x (hv x hx)⟩
  rw [left,right]

theorem sound (r : List Nat) (checked : check r=true) : PrefixTransplant.B3 (fun x => x∈r) := by
  induction r with
  | nil => exact one_value [] 0 (fun _ h => (List.not_mem_nil h).elim)
  | cons x r ih =>
    change (check r && _) = true at checked
    obtain ⟨old,checks⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨above,mask⟩ := Bool.and_eq_true_iff.mp checks
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp mask
    cases r with
    | nil => exact one_value [x] x (by simp)
    | cons y ys =>
      have bigger (a : Nat) (ha : a∈y::ys) : a<x :=
        of_decide_eq_true (List.all_eq_true.mp above a ha)
      exact (FrontierInsertionIff.insert_iff (y::ys) x y List.mem_cons_self (ih old) bigger).2
        ⟨of_decide_eq_true one,of_decide_eq_true two⟩

theorem increasing_row (r : List Nat) (checked : check r.reverse=true) :
    PrefixTransplant.B3 (fun x => x∈r) := by
  simpa only [List.mem_reverse] using sound r.reverse checked

end Erdos41.DescendingRowAudit
#print axioms Erdos41.DescendingRowAudit.sound
#print axioms Erdos41.DescendingRowAudit.increasing_row
