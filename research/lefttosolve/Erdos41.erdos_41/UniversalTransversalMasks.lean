module
prelude
public import FrontierInsertionIff

@[expose] public section
namespace Erdos41.UniversalTransversalMasks
open FrontierBitset FrontierInsertionIff

/-- The ambient list may have arbitrary internal triple collisions. -/
def Clear (ambient : List Nat) (x : Nat) : Prop :=
  (blocked ambient).testBit x=false ∧
  (FrontierExactBitset.twiceMask ambient).testBit (2*x)=false ∧
  (old3 ambient).testBit (3*x)=false

theorem clear_subrow {small ambient : List Nat} {x : Nat}
    (inside : ∀ a∈small, a∈ambient) (hclear : Clear ambient x) : Clear small x := by
  obtain ⟨h₁,h₂,h₃⟩ := hclear
  refine ⟨?_,?_,?_⟩
  · cases hh : (blocked small).testBit x with
    | false => rfl
    | true =>
      obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,eq⟩ := blocked_witness small x hh
      have hit := single_hit ambient x (inside a ha) (inside b hb)
        (inside c hc) (inside d hd) (inside e he) eq
      rw [h₁] at hit
      contradiction
  · cases hh : (FrontierExactBitset.twiceMask small).testBit (2*x) with
    | false => rfl
    | true =>
      obtain ⟨a,ha,l⟩ := right_witness (old3 small) small (2*x) hh
      obtain ⟨c,hc,d,hd,e,he,eq⟩ := old3_witness small (a+2*x) l
      have hit := double_hit ambient x (inside a ha) (inside c hc) (inside d hd) (inside e he)
        (by omega)
      rw [h₂] at hit
      contradiction
  · cases hh : (old3 small).testBit (3*x) with
    | false => rfl
    | true =>
      obtain ⟨c,hc,d,hd,e,he,eq⟩ := old3_witness small (3*x) hh
      have hit := triple_hit ambient (inside c hc) (inside d hd) (inside e he)
      rw [←eq,h₃] at hit
      contradiction

/-- One certificate on the union of seed and donor sites suffices
simultaneously for every admissible partial transversal. -/
theorem every_subrow (ambient : List Nat) (x : Nat) (clear : Clear ambient x)
    (fresh : x∉ambient) (small : List Nat) (inside : ∀ a∈small, a∈ambient)
    (seed : Nat) (hs : seed∈small) (old : PrefixTransplant.B3 (fun a => a∈small)) :
    PrefixTransplant.B3 (fun a => a∈x::small) :=
  (insert_any_iff small x seed hs old (fun hx => fresh (inside x hx))).mpr
    (clear_subrow inside clear)

theorem either_endpoint (ambient : List Nat) (x y : Nat)
    (cx : Clear ambient x) (cy : Clear ambient y) (fx : x∉ambient) (fy : y∉ambient)
    (small : List Nat) (inside : ∀ a∈small, a∈ambient) (seed : Nat) (hs : seed∈small)
    (old : PrefixTransplant.B3 (fun a => a∈small)) :
    PrefixTransplant.B3 (fun a => a∈x::small) ∧ PrefixTransplant.B3 (fun a => a∈y::small) :=
  ⟨every_subrow ambient x cx fx small inside seed hs old,
    every_subrow ambient y cy fy small inside seed hs old⟩

end Erdos41.UniversalTransversalMasks

#print axioms Erdos41.UniversalTransversalMasks.clear_subrow
#print axioms Erdos41.UniversalTransversalMasks.every_subrow
#print axioms Erdos41.UniversalTransversalMasks.either_endpoint
