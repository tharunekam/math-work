module
prelude
public import SignedFullGapSlices
public import Init.Data.List.Nat.Sum

@[expose] public section
namespace Erdos41.SignedFullGapLedger
open SignedFullGapSlices ListTripleBridge

def Native (P : Nat → Prop) (t : Int) : Prop := ∃ u : Nat,P u ∧ t=-(u:Int)

noncomputable def forced (P : Nat → Prop) (anchors : List Nat) (t : Int) : Nat := by
  classical
  exact if old : Native P t then (anchors.filter (fun a => decide (old.choose<a))).length else 0

noncomputable def capacity (P : Nat → Prop) (t : Int) : Nat := by
  classical
  exact if Native P t then 0 else 2

noncomputable def free (P : Nat → Prop) (palette : List Int) : List Int := by
  classical
  exact palette.filter (fun t => decide (¬ Native P t))

private theorem point {P : Nat → Prop} (B : Unique P) (anchors : List Nat)
    (distinct : anchors.Nodup) (old : ∀ a∈anchors,P a) (t : Int) :
    forced P anchors t≤(hits P anchors t).length ∧
      (hits P anchors t).length≤forced P anchors t+capacity P t := by
  classical
  by_cases native : Native P t
  · have eq := congrArg (hits P anchors) native.choose_spec.2
    have readout := eq.trans (native_slice B anchors old native.choose native.choose_spec.1)
    simp only [forced,dif_pos native,capacity,if_pos native,Nat.add_zero,readout,Nat.le_refl, and_self]
  · have cap := nonnative B anchors distinct old t (fun u hu ht => native ⟨u,hu,ht⟩)
    simpa only [forced,dif_neg native,capacity,if_neg native,Nat.zero_add,Nat.zero_le,true_and] using cap

private theorem total_capacity (P : Nat → Prop) (palette : List Int) :
    (palette.map (capacity P)).sum=2*(free P palette).length := by
  classical
  induction palette with
  | nil => rfl
  | cons t ts ih =>
    by_cases n : Native P t
    · simp [capacity,free,n] at ih ⊢
      exact ih
    · simp [capacity,free,n] at ih ⊢
      omega

/-- Every signed palette, including a list used as an integer weight, sees exactly its
forced reflected-site incidences and at most two additional hits per nonnative label. -/
theorem ledger {P : Nat → Prop} (B : Unique P) (anchors : List Nat)
    (distinct : anchors.Nodup) (old : ∀ a∈anchors,P a) (palette : List Int) :
    (palette.map (forced P anchors)).sum≤(palette.map (fun t => (hits P anchors t).length)).sum ∧
      (palette.map (fun t => (hits P anchors t).length)).sum≤
        (palette.map (forced P anchors)).sum+2*(free P palette).length := by
  rw [←total_capacity]
  induction palette with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons t ts ih =>
    have base := point B anchors distinct old t
    simp only [List.map_cons,List.sum_cons] at ih ⊢
    omega

end Erdos41.SignedFullGapLedger
#print axioms Erdos41.SignedFullGapLedger.ledger
