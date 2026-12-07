import StarLinks
import EnumPalette

/-! Ground geometry of the 45 possible edges of a vertex link. -/
namespace EFL11.Cyclic.Vertex
open E19Star E19Enum EFL11.PaletteCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def starBlock (n i : Nat) : Block :=
  {pointOf (edge i).1,pointOf (edge i).2,pointOf n}

theorem edge_order : ∀ i : Fin 45, (edge i.val).1 < (edge i.val).2 ∧ (edge i.val).2 < 10 := by
  decide +kernel

theorem edge_covers : ∀ x y : Fin 10, x < y → ∃ i : Fin 45, edge i.val = (x.val,y.val) := by
  decide +kernel

theorem star_decode : ∀ n : Fin 11, ∀ i : Fin 45, (edge i.val).2 < n.val →
    sortedId (edge i.val).1 (edge i.val).2 n.val < 165 ∧
    decodeBlock (sortedId (edge i.val).1 (edge i.val).2 n.val) = starBlock n.val i.val := by
  decide +kernel

theorem edge_injective : ∀ i j : Fin 45, edge i.val = edge j.val → i = j := by decide +kernel

theorem two_points (x y : Point) (h : x ≠ y) (b c : Block)
    (xb : x ∈ b) (yb : y ∈ b) (xc : x ∈ c) (yc : y ∈ c) : 2 ≤ (b∩c).card := by
  have sub : ({x,y} : Block) ⊆ b ∩ c := by
    intro z hz
    rcases Finset.mem_insert.mp hz with eq | hz
    · simpa [eq] using Finset.mem_inter.mpr ⟨xb,xc⟩
    · obtain rfl := Finset.mem_singleton.mp hz
      exact Finset.mem_inter.mpr ⟨yb,yc⟩
  simpa [h] using Finset.card_le_card sub

theorem point_value (x : Nat) (h : x < 11) : (pointOf x).val = x := Nat.mod_eq_of_lt h

theorem star_injective {n i j : Nat} (nlt : n<11) (il : i<45) (jl : j<45)
    (ih : (edge i).2 < n) (jh : (edge j).2 < n)
    (eqn : starBlock n i = starBlock n j) : i=j := by
  have A := edge_order ⟨i,il⟩
  have B := edge_order ⟨j,jl⟩
  change (edge i).1 < (edge i).2 ∧ (edge i).2 < 10 at A
  change (edge j).1 < (edge j).2 ∧ (edge j).2 < 10 at B
  have f (x : Nat) (hx : x<n) (m : pointOf x ∈ starBlock n j) :
      x = (edge j).1 ∨ x = (edge j).2 := by
    simp only [starBlock,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with h|h|h
    all_goals have hv := congrArg Fin.val h
    all_goals simp only [point_value _ (show x<11 by omega),point_value _ (show (edge j).1<11 by omega), point_value _ (show (edge j).2<11 by omega),point_value _ nlt] at hv
    all_goals omega
  have a : pointOf (edge i).1 ∈ starBlock n j := eqn ▸ (by simp [starBlock] : pointOf (edge i).1 ∈ starBlock n i)
  have b : pointOf (edge i).2 ∈ starBlock n j := eqn ▸ (by simp [starBlock] : pointOf (edge i).2 ∈ starBlock n i)
  have aa := f _ (by omega) a
  have bb := f _ ih b
  have ee : edge i = edge j := Prod.ext (by omega) (by omega)
  exact congrArg Fin.val (edge_injective ⟨i,il⟩ ⟨j,jl⟩ ee)

def includesVertex (t x : Nat) : Bool :=
  let (a,b,c) := fastDecode t
  x == a || x == b || x == c

theorem includes_correct : ∀ t : Fin 165, ∀ x : Point,
    includesVertex t.val x.val = true ↔ x ∈ decodeBlock t.val := by decide +kernel

theorem pair_bit_correct : ∀ t : Fin 165, ∀ i : Fin 45,
    (pairMask t.val).testBit (pairId (edge i.val).1 (edge i.val).2) = true ↔
    pointOf (edge i.val).1 ∈ decodeBlock t.val ∧ pointOf (edge i.val).2 ∈ decodeBlock t.val := by
  decide +kernel
end EFL11.Cyclic.Vertex
