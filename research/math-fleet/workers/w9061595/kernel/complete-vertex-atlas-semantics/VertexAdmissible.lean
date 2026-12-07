import VertexDegrees
import VertexUnoccupied

/-! A last vertex of minimum degree supplies a link allowed by the executable
catalog checker. Both the forbidden pairs and degree tests are necessary
consequences of the packing. -/
namespace EFL11.Cyclic.Vertex
open E19Star E19Enum EFL11.PaletteCheck
set_option maxRecDepth 100000

theorem admissible_link (n : Nat) (hn : n < 11) (P : Family) (active : on (n+1) P)
    (pack : packing P) (minimal : least (n+1) P (pointOf n)) (B : State)
    (valid : ∀ t ∈ B, t < 165) (par : decodeState B = avoid (pointOf n) P) :
    admissible n B (linkMask n P) = true := by
  classical
  simp only [admissible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro i hi
    obtain ⟨il,ib,im⟩ := (link_spec _ _ _).mp hi
    have noPair : (occupied B).testBit (pairId (edge i).1 (edge i).2) = false := by
      apply pair_not_occupied valid il
      intro b hb x y
      rw [par] at hb
      obtain ⟨inside,without⟩ := Finset.mem_filter.mp hb
      have ne : b ≠ starBlock n i := by
        intro eq
        apply without
        simp [eq,starBlock]
      have linear := pack.2 b inside _ im ne
      have ord := edge_order ⟨i,il⟩
      change (edge i).1 < (edge i).2 ∧ (edge i).2 < 10 at ord
      have endpoints : pointOf (edge i).1 ≠ pointOf (edge i).2 := by
        intro eq
        have same := congrArg Fin.val eq
        simp only [point_value _ (show (edge i).1 < 11 by omega), point_value _ (show (edge i).2 < 11 by omega)] at same
        omega
      have two := two_points _ _ endpoints b (starBlock n i) x y (by simp [starBlock]) (by simp [starBlock])
      omega
    simp [fitsEdge,ib,noPair]
  · intro x inRange
    have lt := List.mem_range.mp inRange
    let v : Point := ⟨x,by omega⟩
    have vd : v.val=x := rfl
    have small := link_card_degree n hn P pack
    have min := minimal v (by dsimp [v]; omega)
    have add := degree_split P (pointOf n) v
    have old := old_degree_le B valid v
    rw [par] at old
    have star := new_degree_le n hn P active pack v (by simpa only [vd] using lt)
    simp only [vd] at old star
    omega

theorem matching_and_extension (n : Nat) (hn : n < 11) (P : Family) (active : on (n+1) P)
    (pack : packing P) (minimal : least (n+1) P (pointOf n)) (B : State)
    (valid : ∀ t ∈ B, t < 165) (par : decodeState B = avoid (pointOf n) P) :
    ∃ q : Nat, IsMatching q ∧ admissible n B q = true ∧ decodeState (E19Star.extend n B q) = P :=
  ⟨linkMask n P,link_matching n hn P pack,admissible_link n hn P active pack minimal B valid par,
    decode_extension n hn P active pack B par⟩
#print axioms matching_and_extension
end EFL11.Cyclic.Vertex
