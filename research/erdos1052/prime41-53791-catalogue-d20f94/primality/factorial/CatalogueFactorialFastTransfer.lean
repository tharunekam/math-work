import CatalogueFactorialFast
import CatalogueFactorialBlocks
import CatalogueFactorialNumbers
namespace Erdos1052.Catalogue53791.Factorial

private theorem convert_block (N k a : Nat) : Fast.blockMod N k a = blockMod N k a := by
  induction k generalizing a with
  | zero => rfl
  | succ i ih => simp only [Fast.blockMod, blockMod, ih]

private theorem convert_blocks (N a : Nat) (ks : List Nat) : Fast.blocksMod N a ks = blocksMod N a ks := by
  induction ks generalizing a with
  | nil => rfl
  | cons k ks ih => simp only [Fast.blocksMod, blocksMod, convert_block, ih]

private theorem convert_width (ks : List Nat) : Fast.width ks = width ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [Fast.width, width, ih]

theorem fast_rule : Fast.Rule (fun a r => fac a % modulus = r) := by
  intro a b r s t ks endpoint prev block join
  apply residue_step (a := a) (b := b) (ks := ks) (s := s) (r := r)
  · rw [← convert_width]
    exact endpoint
  · exact prev
  · rw [← convert_blocks]
    exact block
  · exact join

#print axioms fast_rule

end Erdos1052.Catalogue53791.Factorial
