import VertexGeometry

namespace EFL11.Cyclic.Vertex
open E19Star E19Enum EFL11.PaletteCheck
set_option maxRecDepth 100000

private theorem fold_pair_absent (B : State) (k seed : Nat) (hz : seed.testBit k = false)
    (clean : ∀ t ∈ B, (pairMask t).testBit k = false) :
    (B.foldl (fun m t => m ||| pairMask t) seed).testBit k = false := by
  induction B generalizing seed with
  | nil => exact hz
  | cons t ts ih =>
    apply ih
    · simp only [Nat.testBit_or,hz,clean t (by simp),Bool.false_or]
    · exact fun a ha => clean a (List.mem_cons_of_mem _ ha)

/-- The pair bit is clear whenever no decoded base block contains both endpoints. -/
theorem pair_not_occupied {B : State} (valid : ∀ t ∈ B, t < 165) {i : Nat} (range : i < 45)
    (separate : ∀ b ∈ decodeState B, pointOf (edge i).1 ∈ b → pointOf (edge i).2 ∉ b) :
    (occupied B).testBit (pairId (edge i).1 (edge i).2) = false := by
  apply fold_pair_absent B _ 0 (by simp)
  intro t ht
  cases bit : (pairMask t).testBit (pairId (edge i).1 (edge i).2) with
  | false => rfl
  | true =>
    have both := (pair_bit_correct ⟨t,valid t ht⟩ ⟨i,range⟩).mp bit
    have member : decodeBlock t ∈ decodeState B := by
      change decodeBlock t ∈ (B.map decodeBlock).toFinset
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩)
    exact (separate _ member both.1 both.2).elim

end EFL11.Cyclic.Vertex
