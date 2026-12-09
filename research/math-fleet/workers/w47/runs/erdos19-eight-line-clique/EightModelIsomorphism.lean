import EightClassifiedColor
import EightTransport

namespace Erdos19.EightSearch
open EightExtend EightTransport E19Seven EightColor

private theorem physical_byte : ∀ a b c d e f g h : Bool,
    eightBits a b c d e f g h=promote (promote (sixBits a b c d e f) 64 g) 128 h := by
  decide +kernel

private theorem model_byte : ∀ a b c d e f g h : Bool,eightBits a b c d e f g h=
    [(if a then 2^0 else 0),(if b then 2^1 else 0),(if c then 2^2 else 0),
     (if d then 2^3 else 0),(if e then 2^4 else 0),(if f then 2^5 else 0),
     (if g then 2^6 else 0),(if h then 2^7 else 0)].sum := by decide +kernel

private theorem labels : (List.finRange 13).map Fin.val=List.range 13 := by decide +kernel

/-- A finite-census column witness is a genuine bijection of the original 13
points and model points, after relabeling the eight large lines by the witness. -/
theorem model_incidence_isomorphism (inc : Nat → Nat → Bool) (masks order : List Nat)
    (aligned : (modelColumns masks order).Perm ((List.range 13).map (eightMask inc))) :
    ∃ e : Fin 13 ≃ Fin 13,∀ i : Fin 8,∀ p : Fin 13,
      inc i.val p.val=true ↔ ((order.map fun j => masks[j]!)[i.val]!).testBit (e p).val=true := by
  let rows:=order.map (fun j => masks[j]!)
  let A := fun (i : Fin 8) (p : Fin 13) => inc i.val p.val
  let B := fun (i : Fin 8) (p : Fin 13) => rows[i.val]!.testBit p.val
  have act (p : Fin 13) : column A p=eightMask inc p.val :=
    physical_byte _ _ _ _ _ _ _ _
  have rep (p : Fin 13) : column B p=columnAt rows p.val :=
    model_byte _ _ _ _ _ _ _ _
  have left : (List.finRange 13).map (column A)=(List.range 13).map (eightMask inc) := by
    rw [←labels,List.map_map]
    exact List.map_congr_left (fun p _ => act p)
  have right : (List.finRange 13).map (column B)=modelColumns masks order := by
    unfold modelColumns
    rw [←labels,List.map_map]
    exact List.map_congr_left (fun p _ => rep p)
  obtain ⟨f,g,gf,fg,transport⟩:=eight_line_point_isomorphism A B (by rw [left,right]; exact aligned.symm)
  exact ⟨⟨f,g,gf,fg⟩,transport⟩

theorem registered_eight_colored_model_isomorphism (inc : Nat → Nat → Bool)
    (meet : ∀ i j : Nat,i<j → j<6 → ∃ p∈List.range 13,inc i p=true ∧ inc j p=true)
    (linear : ∀ i j : Nat,i<j → j<8 → ∀ x∈List.range 13,∀ y∈List.range 13,
      inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y)
    (sizes : ∀ i : Fin 8,3≤(List.range 13).countP (inc i.val) ∧ (List.range 13).countP (inc i.val)≤5)
    (full : ∀ p∈List.range 13,∃ i,i<8 ∧ inc i p=true)
    (budget : ((earlierSizes (List.range 13) inc).map cost).sum+cost ((List.range 13).countP (inc 6))+
      cost ((List.range 13).countP (inc 7))≤23) :
    ∃ masks order k,(order.Perm (List.range 8)) ∧ (k=10 ∨ k=11) ∧
      (∃ e : Fin 13 ≃ Fin 13,∀ i : Fin 8,∀ p : Fin 13,inc i.val p.val=true ↔
        ((order.map fun j => masks[j]!)[i.val]!).testBit (e p).val=true) ∧
      (∃ paint : Lines masks → Fin k, Proper masks k paint) ∧
      ∀ j,(∃ paint : Lines masks → Fin j, Proper masks j paint) → k≤j := by
  obtain ⟨_,masks,order,k,_,perm,align,n,paint,minimum⟩:=
    registered_eight_optimal_representative (List.range 13) inc List.nodup_range List.length_range
      meet linear sizes full budget
  exact ⟨masks,order,k,perm,n,model_incidence_isomorphism inc masks order align,paint,minimum⟩

#print axioms registered_eight_colored_model_isomorphism
end Erdos19.EightSearch
