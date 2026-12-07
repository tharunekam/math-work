module
prelude
public import W868Draft.NineMaskWords

@[expose] public section
namespace W868.NineMasks.WordLeaves

open W868.NineMasks.Words W868.PositiveCover

/-- The last component stores the verified blocker truth word of the color. -/
abbrev Entry := Nat × Nat × Nat

def colours (entries : List Entry) : List (Nat × Nat) :=
  entries.map (fun p => (p.1,p.2.1))

def codes (entries : List Entry) : List (Nat × Nat) :=
  entries.map (fun p => (p.2.2,p.2.1))

def wordBlocks (s : Mask) (word : Nat) : Bool := word.testBit s.val

theorem charge_eq (entries : List Entry)
    (valid : ∀ p ∈ entries, blockWord p.1 = p.2.2) (s : Mask) :
    charge blocks s (colours entries) = charge wordBlocks s (codes entries) := by
  induction entries with
  | nil => rfl
  | cons p entries ih =>
    have head : blocks s p.1 = wordBlocks s p.2.2 := by
      rw [←blockWord_bit,valid p List.mem_cons_self]
      rfl
    have tail := ih (fun q h => valid q (List.mem_cons_of_mem _ h))
    change (if blocks s p.1 then p.2.1 else 0) + charge blocks s (colours entries) =
      (if wordBlocks s p.2.2 then p.2.1 else 0) + charge wordBlocks s (codes entries)
    rw [head,tail]

private theorem attachment_charge (triangles : List Triple) (s : Attachment triangles)
    (cs : List (Nat × Nat)) :
    charge (fun a : Attachment triangles => blocks a.val) s cs = charge blocks s.val cs := by
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    obtain ⟨c,w⟩ := p
    simp only [charge,ih]

theorem constant {E budget m : Nat} {triangles : List Triple} {previous : List Mask}
    (c word gate : Nat) (member : Pool E previous c)
    (code : blockWord c = word) (gateCode : legalWord triangles = gate)
    (rows : ∀ s : Mask, gate.testBit s.val = true → 4 ≤ fastCost s →
      fastCost s + 4*(m-1) ≤ budget → word.testBit s.val = false) :
    Task E triangles previous budget m := by
  apply constant_leaf c member
  intro s floor bound
  have allowed := legalWord_true s.val s.property
  rw [gateCode] at allowed
  have low : 4 ≤ fastCost s.val := by rw [fastCost_eq]; exact floor
  have high : fastCost s.val + 4*(m-1) ≤ budget := by rw [fastCost_eq]; exact bound
  rw [←blockWord_bit,code]
  exact rows s.val allowed low high

theorem weighted {E budget m : Nat} {triangles : List Triple} {previous : List Mask}
    (entries : List Entry) (gate : Nat)
    (valid : ∀ p ∈ entries, blockWord p.1 = p.2.2)
    (member : ∀ p ∈ entries, Pool E previous p.1)
    (gateCode : legalWord triangles = gate) (scale offset : Int) (nonneg : 0 ≤ scale)
    (rows : ∀ s : Mask, gate.testBit s.val = true → 4 ≤ fastCost s →
      fastCost s + 4*(m-1) ≤ budget →
      (charge wordBlocks s (codes entries) : Int) ≤ scale * (fastCost s : Int) + offset)
    (excess : scale * (budget : Int) + offset * (m : Int) < (mass (colours entries) : Int)) :
    Task E triangles previous budget m := by
  refine weighted_leaf (colours entries) ?_ scale offset nonneg ?_ excess
  · intro p inside
    obtain ⟨q,belongs,rfl⟩ := List.mem_map.mp inside
    exact member q belongs
  · intro s floor bound
    have allowed := legalWord_true s.val s.property
    rw [gateCode] at allowed
    have low : 4 ≤ fastCost s.val := by rw [fastCost_eq]; exact floor
    have high : fastCost s.val + 4*(m-1) ≤ budget := by rw [fastCost_eq]; exact bound
    have price := rows s.val allowed low high
    rw [fastCost_eq] at price
    rw [attachment_charge,charge_eq entries valid s.val]
    exact price

end W868.NineMasks.WordLeaves

#print axioms W868.NineMasks.WordLeaves.charge_eq
#print axioms W868.NineMasks.WordLeaves.constant
#print axioms W868.NineMasks.WordLeaves.weighted
