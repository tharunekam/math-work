import PureSevenGrid
namespace A154258.PureGrid

def labelChunk (tree : SearchTree) (ph i b : Nat) : Bool :=
  (List.range 10).all (fun t => labelOK tree ph i (10*b+t))

theorem row_of_chunks {tree : SearchTree} {ph i : Nat}
    (chunks : ∀ b : Fin 30, labelChunk tree ph i b.val = true) (j : Fin 300) :
    labelOK tree ph i j.val = true := by
  have hj := j.isLt
  have h := chunks ⟨j.val/10,by omega⟩
  have v := (List.all_eq_true.mp h) (j.val%10) (List.mem_range.mpr (by omega))
  change labelOK tree ph i (10*(j.val/10)+j.val%10) = true at v
  rwa [show 10*(j.val/10)+j.val%10=j.val by omega] at v

#print axioms row_of_chunks
end A154258.PureGrid
