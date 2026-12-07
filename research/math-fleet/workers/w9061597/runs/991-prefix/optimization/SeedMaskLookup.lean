import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

-- Credit: @tharunekam. The registered Fermat evaluator is due to @astandrik.
namespace Prefix991.SeedMasks

open private FastSharp.keepLit from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

noncomputable section

private abbrev sel {α : Sort u} (b : Bool) (yes no : α) : α :=
  Bool.rec (motive := fun _ => α) no yes b

private inductive Seeds where
  | empty
  | node (key value : Nat) (left right : Seeds)

private def Seeds.get (m : Nat) (t : Seeds) : Nat :=
  Seeds.rec (motive := fun _ => Nat) 0 (fun k v _ _ il ir =>
    sel (Nat.blt m k) il (sel (Nat.beq m k) v ir)) t

private def rowOK (m maskCode : Nat) : Bool :=
  (List.range 89).all (fun k => if 2^k*m ≤ 2^88+1 then
    Nat.testBit (maskCode-1) k == FastSharp.keepLit (2^k*m-1) else true)

private def Seeds.valid : Seeds → Bool
  | .empty => true
  | .node k v l r => rowOK k v && l.valid && r.valid

private theorem Seeds.get_valid (tree : Seeds) (m : Nat) (good : tree.valid = true)
    (found : Seeds.get m tree ≠ 0) : rowOK m (Seeds.get m tree) = true := by
  induction tree with
  | empty => exact False.elim (found rfl)
  | node k v l r il ir =>
    simp only [Seeds.valid, Bool.and_eq_true] at good
    obtain ⟨⟨hk, hl⟩, hr⟩ := good
    change (sel (Nat.blt m k) (Seeds.get m l) (sel (Nat.beq m k) v (Seeds.get m r))) ≠ 0 at found
    change rowOK m (sel (Nat.blt m k) (Seeds.get m l) (sel (Nat.beq m k) v (Seeds.get m r))) = true
    cases e : Nat.blt m k with
    | true =>
      rw [e] at found
      exact il hl found
    | false =>
      rw [e] at found
      cases f : Nat.beq m k with
      | true =>
        exact (Nat.eq_of_beq_eq_true f).symm ▸ hk
      | false =>
        rw [f] at found
        exact ir hr found

private def lookup (tree : Seeds) (m k r : Nat) : Bool :=
  let z := Seeds.get m tree
  if z ≠ 0 ∧ k < 89 ∧ r+1 ≤ 2^88+1 ∧ 2^k*m = r+1 then Nat.testBit (z-1) k
  else FastSharp.keepLit r

private theorem lookup_eq (tree : Seeds) (good : tree.valid = true) (m k r : Nat) :
    lookup tree m k r = FastSharp.keepLit r := by
  dsimp only [lookup]
  split
  · rename_i h
    obtain ⟨hz, hk, hr, hw⟩ := h
    have found := Seeds.get_valid tree m good hz
    have cert := List.all_eq_true.mp found k (List.mem_range.mpr hk)
    rw [if_pos (hw ▸ hr), hw, Nat.add_sub_cancel] at cert
    exact beq_iff_eq.mp cert
  · rfl

private def screen (tree : Seeds) (r : Nat) : Bool :=
  let w := Nat.add r 1
  let bit := Nat.land w (Nat.xor w r)
  lookup tree (Nat.div w bit) (Nat.log2 bit) r

private theorem screen_eq (tree : Seeds) (good : tree.valid = true) (r : Nat) :
    screen tree r = FastSharp.keepLit r := lookup_eq tree good _ _ r

end
end Prefix991.SeedMasks

#print axioms Prefix991.SeedMasks.screen_eq
