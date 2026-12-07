module
prelude
public import FourfoldRankSpread
public import CommonIncrementBlocks
public import StructuralUpstream
public import GrowingCliqueUnion

@[expose] public section
namespace Erdos41.ThirteenCellInfiniteClique

def radius (j : Nat) := 2197^j*35202141973725

def Forward (a : Nat → Nat) (x y : Nat) := (y-x)^3<a y-a x

theorem stage (a : Nat → Nat) (rising : StrictMono a)
    (valid : NtupleCondition (Set.range a) 3) (b j : Nat) :
    ∃xs,GrowingCliqueUnion.Stage (Forward a) b (radius j) (radius (j+1)) (8^j) xs := by
  have uq : ListTripleBridge.Unique (fun x => ∃i,a i=x) :=
    (Erdos41.list_B3_iff_upstream (fun x => ∃i,a i=x)).mpr valid
  have fit : radius j+2197^j≤2197^(j+1)*17769884893 := by
    calc radius j+2197^j = 2197^j*(35202141973725+1) := by
           simp only [radius,Nat.mul_add,Nat.mul_one]
         _ ≤ 2197^j*(2197*17769884893) := Nat.mul_le_mul_left _ (by decide +kernel)
         _ = 2197^(j+1)*17769884893 := by rw [Nat.pow_succ,Nat.mul_assoc]
  obtain ⟨i,ip,room,all⟩ := CommonIncrementBlocks.rectangle a
    (fun _ _ h => rising h) uq b (2197^(j+1)) (radius j) (2197^j) (Nat.pow_pos (by decide)) fit
  obtain ⟨xs,size,support,pairs⟩ :=
    FourfoldRankSpread.every_window a (fun _ _ h => rising h) uq (3*j) (b+radius j+i)
  have width : (13:Nat)^(3*j)=2197^j := by rw [Nat.pow_mul]; rfl
  have count : (2:Nat)^(3*j)=8^j := by rw [Nat.pow_mul]; rfl
  rw [width] at support
  rw [count] at size
  change b+radius j+i+2197^j≤b+radius (j+1) at room
  refine ⟨xs,size,?_,pairs,?_⟩
  · intro x hx
    have h := support x hx
    omega
  · intro u bu uu v hv
    have pos := support v hv
    have hu : u-b≤radius j := by omega
    have hm : v-(b+radius j+i)≤2197^j := by omega
    have cross := all (u-b) (v-(b+radius j+i)) hu hm
    have l : b+(u-b)=u := by omega
    have r : b+radius j+i+(v-(b+radius j+i))=v := by omega
    rw [l,r] at cross
    exact cross

/-- A single globally compatible infinite set of ranks has a polynomial
number of fresh vertices at every scale. Every sufficiently late selected
vertex also sees all earlier unselected ranks in any prescribed initial interval. -/
theorem exists_set (a : Nat → Nat) (rising : StrictMono a)
    (valid : NtupleCondition (Set.range a) 3) (b : Nat) :
    ∃S : Nat → Prop,S b ∧
      (∀x y,S x → S y → x<y → Forward a x y) ∧
      (∀j,∃xs : List Nat,xs.length=8^j ∧ xs.Nodup ∧
        ∀x∈xs,S x ∧ b+radius j<x ∧ x≤b+radius (j+1)) ∧
      ∀j x y,b≤x → x≤b+radius j → S y → b+radius j<y → Forward a x y := by
  apply GrowingCliqueUnion.assemble (Forward a) b radius (fun j => 8^j)
  · intro i j le
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2197) le)
  · exact stage a rising valid b

end Erdos41.ThirteenCellInfiniteClique
#print axioms Erdos41.ThirteenCellInfiniteClique.stage
#print axioms Erdos41.ThirteenCellInfiniteClique.exists_set
