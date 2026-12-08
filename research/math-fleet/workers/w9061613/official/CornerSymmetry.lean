import DiagonalReflection
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical
open PentominoNineHoles (locate)

def turn (flip side : Bool) := if flip then !side else side
def outer (n : Nat) (side : Bool) (x : Nat) : Prop := if side then n≤x+15 else x<15

theorem locate_corner {n : Nat} (large : 30≤n) (s t : Bool) (x y : Nat) :
    locate n (x,y)=cornerZone s t ↔ outer n s x ∧ outer n t y := by
  cases s <;> cases t <;> simp [locate,cornerZone,outer] <;> split_ifs <;> simp_all <;> omega

theorem outer_flip {n x : Nat} (xb : x<n) (flip side : Bool) :
    outer n side x ↔ outer n (turn flip side) (coordinate n flip x) := by
  cases flip <;> cases side <;> simp [turn,coordinate,outer,xb] <;> omega

theorem reflected_counts {n : Nat} (large : 30≤n) (a b : Bool) (F : Finset (Finset (Nat × Nat))) :
    let G := mapPacking (frame n a b) F
    (BoardHoles n G).card=(BoardHoles n F).card ∧
    (∀ s t, cornerCount n (BoardHoles n G) s t=cornerCount n (BoardHoles n F) (turn a s) (turn b t)) ∧
    ∀ s t,(zoneHoles n (BoardHoles n G) (cornerZone s t)).card=
      (zoneHoles n (BoardHoles n F) (cornerZone (turn a s) (turn b t))).card := by
  classical
  intro G
  let f := frame n a b
  have holes (p : Nat × Nat) : p∈BoardHoles n G ↔ f p∈BoardHoles n F := framed_defect a b F p
  refine ⟨transported_card f (frame_inv n a b) holes,?_,?_⟩
  · intro s t
    apply congrArg Finset.card
    ext i
    change (i∈Finset.univ.filter (fun j : Fin 81=>cornerPoint n s t j∈BoardHoles n G)) ↔
      (i∈Finset.univ.filter (fun j : Fin 81=>cornerPoint n (turn a s) (turn b t) j∈BoardHoles n F))
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [holes]
    have hi := i.isLt
    have axis (flip v : Bool) (x : Nat) (xb : x<n) :
        coordinate n flip (if v then n-1-x else x)=(if turn flip v then n-1-x else x) := by
      have back : n-1-x<n := by omega
      have eq : n-1-(n-1-x)=x := by omega
      cases flip <;> cases v <;> simp [coordinate,turn,xb,back,eq]
    simp only [f,frame,cornerPoint,axis a s _ (by omega : i.val/9<n),axis b t _ (by omega : i.val%9<n)]
  · intro s t
    apply transported_card f (frame_inv n a b)
    intro p
    simp only [zoneHoles,Finset.mem_filter]
    have zone (hp : p∈BoardHoles n G) :
        locate n p=cornerZone s t ↔ locate n (f p)=cornerZone (turn a s) (turn b t) := by
      obtain ⟨x,y⟩ := p
      have bounds := Finset.mem_product.mp (Finset.mem_sdiff.mp hp).1
      have xb := Finset.mem_range.mp bounds.1
      have yb := Finset.mem_range.mp bounds.2
      exact (locate_corner large s t x y).trans (((outer_flip xb a s).and (outer_flip yb b t)).trans
        (locate_corner large (turn a s) (turn b t) _ _).symm)
    constructor
    · rintro ⟨h,z⟩; exact ⟨(holes p).mp h,(zone h).mp z⟩
    · rintro ⟨h,z⟩; exact ⟨(holes p).mpr h,(zone ((holes p).mpr h)).mpr z⟩

def swapTag (i : Fin 81) : Fin 81 := ⟨9*(i.val%9)+i.val/9,by have := i.isLt; omega⟩
private theorem swapTag_involutive : Function.Involutive swapTag := by decide +kernel
private theorem swapTag_div (i : Fin 81) : (swapTag i).val/9=i.val%9 := by
  have hi:=i.isLt
  dsimp [swapTag]
  omega
private theorem swapTag_mod (i : Fin 81) : (swapTag i).val%9=i.val/9 := by
  have hi:=i.isLt
  dsimp [swapTag]
  omega

theorem transposed_counts {n : Nat} (large : 30≤n) (F : Finset (Finset (Nat × Nat))) :
    let G := mapPacking swapPoint F
    (BoardHoles n G).card=(BoardHoles n F).card ∧
    (∀ s t,cornerCount n (BoardHoles n G) s t=cornerCount n (BoardHoles n F) t s) ∧
    ∀ s t,(zoneHoles n (BoardHoles n G) (cornerZone s t)).card=
      (zoneHoles n (BoardHoles n F) (cornerZone t s)).card := by
  classical
  intro G
  have inv : Function.Involutive swapPoint := by rintro ⟨x,y⟩; rfl
  have holes (p : Nat × Nat) : p∈BoardHoles n G ↔ swapPoint p∈BoardHoles n F := by
    obtain ⟨x,y⟩ := p
    exact transposed_defect F x y
  refine ⟨transported_card swapPoint inv holes,?_,?_⟩
  · intro s t
    apply transported_card swapTag swapTag_involutive
    intro i
    change (i∈Finset.univ.filter (fun j : Fin 81=>cornerPoint n s t j∈BoardHoles n G)) ↔
      (swapTag i∈Finset.univ.filter (fun j : Fin 81=>cornerPoint n t s j∈BoardHoles n F))
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,holes,swapPoint,cornerPoint,swapTag_mod,swapTag_div]
  · intro s t
    apply transported_card swapPoint inv
    rintro ⟨x,y⟩
    simp only [zoneHoles,Finset.mem_filter,holes,swapPoint,locate_corner large,and_comm (outer n t y)]

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.reflected_counts
#print axioms PentominoPhysicalZones.transposed_counts
