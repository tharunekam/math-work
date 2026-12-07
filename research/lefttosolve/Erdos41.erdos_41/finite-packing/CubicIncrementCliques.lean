module
prelude
public import CommonIncrementBlocks
public import Init.Data.List.Pairwise

@[expose] public section
namespace Erdos41.CubicIncrementCliques
open CrossingHorizon

def Edge (a : Nat → Nat) (x y : Nat) : Prop :=
  x<y ∧ (y-x)^3<a y-a x

/-- A sorted set of n ranks containing the prescribed starting rank. -/
def Block (a : Nat → Nat) (b w n : Nat) : Prop :=
  ∃xs : List Nat,xs.length=n ∧ b∈xs ∧
    (∀x∈xs,b≤x ∧ x≤b+w) ∧ xs.Pairwise (Edge a)

abbrev width (k : Nat) : Nat := 3963^k*35202141973725

/-- Every rank window of the indicated size contains a polynomial-sized
set of ranks on which every forward difference beats its rank cube. -/
theorem anchored (a : Nat → Nat) (rising : Increasing a)
    (unique : ListTripleBridge.Unique (fun x => ∃i,a i=x)) (k b : Nat) :
    Block a b (width k) (2^(k+1)) := by
  induction k generalizing b with
  | zero =>
    obtain ⟨i,ip,room,edges⟩ := CommonIncrementBlocks.rectangle a rising unique b 1 0 0
      (by decide) (by decide)
    have bound : b+i≤b+width 0 := by simpa only [width,Nat.pow_zero,Nat.one_mul,Nat.add_zero] using room
    have pair : Edge a b (b+i) := ⟨by omega,by
      simpa only [Nat.add_zero] using edges 0 0 (Nat.le_refl 0) (Nat.le_refl 0)⟩
    refine ⟨[b,b+i],rfl,by simp,?_,by simp [pair]⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> omega
  | succ k ih =>
    let H := width k
    have fit : H+H≤3963^(k+1)*17769884893 := by
      calc H+H = 3963^k*(35202141973725+35202141973725) := by rw [Nat.mul_add]
           _ ≤ 3963^k*(3963*17769884893) := Nat.mul_le_mul_left _ (by decide +kernel)
           _ = 3963^(k+1)*17769884893 := by rw [Nat.pow_succ,Nat.mul_assoc]
    obtain ⟨i,ip,room,edges⟩ := CommonIncrementBlocks.rectangle a rising unique b
      (3963^(k+1)) H H (Nat.pow_pos (by decide)) fit
    obtain ⟨xs,nx,bx,sx,px⟩ := ih b
    obtain ⟨ys,ny,_,sy,py⟩ := ih (b+H+i)
    change b+H+i+H≤b+width (k+1) at room
    refine ⟨xs++ys,?_,List.mem_append.mpr (Or.inl bx),?_,?_⟩
    · rw [List.length_append,nx,ny,Nat.pow_succ (2:Nat) (k+1),Nat.mul_two]
    · intro x hx
      rcases List.mem_append.mp hx with hx | hy
      · have p : b≤x ∧ x≤b+H := sx x hx
        omega
      · have p : b+H+i≤x ∧ x≤b+H+i+H := sy x hy
        omega
    · apply List.pairwise_append.mpr
      refine ⟨px,py,?_⟩
      intro x hx y hy
      have l : b≤x ∧ x≤b+H := sx x hx
      have r : b+H+i≤y ∧ y≤b+H+i+H := sy y hy
      have cross := edges (x-b) (y-(b+H+i)) (by omega) (by omega)
      have left : b+(x-b)=x := by omega
      have right : b+H+i+(y-(b+H+i))=y := by omega
      rw [left,right] at cross
      exact ⟨by omega,cross⟩

end Erdos41.CubicIncrementCliques
#print axioms Erdos41.CubicIncrementCliques.anchored
