import DiagonalFilter
namespace PentominoShallowDiagonal

def evenGroup (b c : Nat) :=
  let north := (List.range 576).filter (fun i=>nw 4 i b c)
  let south := (List.range 576).filter (fun i=>se 4 i b c)
  north.all (fun a=>south.all (fun d=>!(signature (four 4 a b c d) == ((0:Int),0,0,0))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem residue_four_diagonal :
    (List.range 4).all (fun b=>(List.range 4).all (fun c=>evenGroup b c))=true := by decide +kernel

theorem no_even_diagonal {a b c d : Nat} (av : a<576) (dv : d<576) (bv : b<4) (cv : c<4)
    (near : nw 4 a b c=true) (far : se 4 d b c=true) :
    signature (four 4 a b c d)≠((0:Int),0,0,0) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp residue_four_diagonal b (List.mem_range.mpr bv))
    c (List.mem_range.mpr cv)
  have n : a∈(List.range 576).filter (fun u=>nw 4 u b c) := List.mem_filter.mpr ⟨List.mem_range.mpr av,near⟩
  have s : d∈(List.range 576).filter (fun u=>se 4 u b c) := List.mem_filter.mpr ⟨List.mem_range.mpr dv,far⟩
  have tested := List.all_eq_true.mp (List.all_eq_true.mp h a n) d s
  simpa using tested

end PentominoShallowDiagonal
#print axioms PentominoShallowDiagonal.no_even_diagonal
