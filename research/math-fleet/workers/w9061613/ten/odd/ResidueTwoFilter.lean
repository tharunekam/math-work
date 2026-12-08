import DiagonalFilter
namespace PentominoShallowDiagonal

def hasNW (b c : Nat) := (List.range 576).any (fun i=>nw 2 i b c)
def hasSE (b c : Nat) := (List.range 576).any (fun i=>se 2 i b c)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem two_filter : ∀ (b c : Fin 4), ¬(hasNW b.val c.val=true ∧ hasSE b.val c.val=true) := by
  decide +kernel

theorem no_residue_two {r a b c t : Nat} (side : r=2) (av : a<576) (bv : b<4)
    (cv : c<4) (tv : t<576) (north : nw r a b c=true) (south : se r t b c=true) : False := by
  subst r
  apply two_filter ⟨b,bv⟩ ⟨c,cv⟩
  exact ⟨List.any_eq_true.mpr ⟨a,List.mem_range.mpr av,north⟩,
    List.any_eq_true.mpr ⟨t,List.mem_range.mpr tv,south⟩⟩

end PentominoShallowDiagonal
#print axioms PentominoShallowDiagonal.no_residue_two
