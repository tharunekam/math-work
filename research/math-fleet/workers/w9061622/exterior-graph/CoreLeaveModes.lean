module

public import CoreGram
public import IntegerMatrixAction

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

def firstOppositeParity (j : Fin 4) : Fin 4 := if j.val%2=0 then 1 else 0
def secondOppositeParity (j : Fin 4) : Fin 4 := if j.val%2=0 then 3 else 2

private theorem parity_labels : ∀ j : Fin 4,
    firstOppositeParity j ≠ secondOppositeParity j ∧
    j ≠ firstOppositeParity j ∧ j ≠ secondOppositeParity j ∧
    ∀ k : Fin 4, (j.val%2 ≠ k.val%2 ↔ k=firstOppositeParity j ∨ k=secondOppositeParity j) := by decide

private theorem leave_bit (F : Family p s q) (v w : Fin (4*p)) :
    coreLeave F v w=0 ∨ coreLeave F v w=1 := by unfold coreLeave; split <;> simp

theorem coreLeave_symmetric (F : Family p s q) : transposed (coreLeave F)=coreLeave F := by
  funext i j
  change coreLeave F j i=coreLeave F i j
  have swap (a b : Fin (4*p)) (h : coreLeave F a b=1) : coreLeave F b a=1 := by
    obtain ⟨ne,missing⟩ := (coreLeave_iff F a b).mp h
    apply (coreLeave_iff F b a).mpr
    refine ⟨Ne.symm ne,?_⟩
    rintro ⟨x,hb,ha⟩
    exact missing ⟨x,ha,hb⟩
  rcases leave_bit F i j with h | h <;> rcases leave_bit F j i with g | g <;> grind

/-- Every actual core leave row has exactly the two prescribed cycle entries. -/
theorem coreLeave_row (F : Family p s q) (i : Fin p) (j : Fin 4) (v : Fin (4*p)) :
    coreLeave F (F.label i j) v =
      (if v=F.label i (firstOppositeParity j) then 1 else 0) +
      (if v=F.label i (secondOppositeParity j) then 1 else 0) := by
  let a := F.label i (firstOppositeParity j)
  let b := F.label i (secondOppositeParity j)
  have parts := parity_labels j
  have distinct : a≠b := fun eq => parts.1 (F.injective i eq)
  have row : coreLeave F (F.label i j) v=1 ↔ v=a ∨ v=b := by
    rw [coreLeave_iff]
    constructor
    · rintro ⟨ne,no⟩
      have diff : (Sum.inl (F.label i j) : Vertex p s) ≠ .inl v :=
        fun e => ne (Sum.inl.inj e)
      obtain ⟨k,e,pk⟩ := (F.leave i j (.inl v) diff).mp no
      rcases (parts.2.2.2 k).mp pk with rfl | rfl
      · exact Or.inl (Sum.inl.inj e)
      · exact Or.inr (Sum.inl.inj e)
    · intro cases
      have ne : F.label i j≠v := by
        rcases cases with rfl | rfl
        · exact fun e => parts.2.1 (F.injective i e)
        · exact fun e => parts.2.2.1 (F.injective i e)
      refine ⟨ne, (F.leave i j (.inl v) (fun e => ne (Sum.inl.inj e))).mpr ?_⟩
      rcases cases with h | h
      · exact ⟨firstOppositeParity j,congrArg Sum.inl h,(parts.2.2.2 _).mpr (Or.inl rfl)⟩
      · exact ⟨secondOppositeParity j,congrArg Sum.inl h,(parts.2.2.2 _).mpr (Or.inr rfl)⟩
  change coreLeave F (F.label i j) v=(if v=a then 1 else 0)+(if v=b then 1 else 0)
  by_cases ha : v=a
  · have hb : v≠b := fun e => distinct (ha.symm.trans e)
    rw [if_pos ha,if_neg hb,Nat.add_zero]
    exact row.mpr (Or.inl ha)
  by_cases hb : v=b
  · rw [if_neg ha,if_pos hb,Nat.zero_add]
    exact row.mpr (Or.inr hb)
  · have ne : coreLeave F (F.label i j) v≠1 := fun e => (row.mp e).elim ha hb
    have bit := leave_bit F (F.label i j) v
    simp [ha,hb]
    omega

theorem leave_action_on_square (F : Family p s q) (x : Fin (4*p) → Int) (i : Fin p) (j : Fin 4) :
    action (coreLeave F) x (F.label i j)=
      x (F.label i (firstOppositeParity j))+x (F.label i (secondOppositeParity j)) := by
  let a := F.label i (firstOppositeParity j)
  let b := F.label i (secondOppositeParity j)
  unfold action
  calc _ = isum (fun z => (if z=a then x a else 0)+(if z=b then x b else 0)) := by
             apply isum_congr
             intro z
             rw [coreLeave_row]
             change (((if z=a then 1 else 0)+(if z=b then 1 else 0) : Nat) : Int)*x z =
               (if z=a then x a else 0)+(if z=b then x b else 0)
             by_cases ha : z=a <;> by_cases hb : z=b <;> simp_all <;> omega
       _ = _ := by rw [isum_add,isum_delta,isum_delta]

/-- The actual leave-square block satisfies L³=4L on every integral vector. -/
theorem leave_cubic_action (F : Family p s q) (x : Fin (4*p) → Int) :
    action (coreLeave F) (action (coreLeave F) (action (coreLeave F) x)) =
      fun u => 4*action (coreLeave F) x u := by
  funext u
  obtain ⟨i,j,rfl⟩ := F.cover u
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  have l0 : firstOppositeParity 0=1 := rfl
  have r0 : secondOppositeParity 0=3 := rfl
  have l1 : firstOppositeParity 1=0 := rfl
  have r1 : secondOppositeParity 1=2 := rfl
  have l2 : firstOppositeParity 2=1 := rfl
  have r2 : secondOppositeParity 2=3 := rfl
  have l3 : firstOppositeParity 3=0 := rfl
  have r3 : secondOppositeParity 3=2 := rfl
  rcases cases with rfl | rfl | rfl | rfl <;>
    simp only [leave_action_on_square,l0,r0,l1,r1,l2,r2,l3,r3] <;> omega

def IsLeaveMode (F : Family p s q) (a : Int) (x : Fin (4*p) → Int) :=
  action (coreLeave F) x = fun i => a*x i

/-- The three integral polynomial projections add up to eight times the
input. Division by eight yields the rational direct-sum decomposition. -/
theorem decompose_leave (F : Family p s q) (x : Fin (4*p) → Int) :
    ∃ y z w, IsLeaveMode F 2 y ∧ IsLeaveMode F (-2) z ∧ IsLeaveMode F 0 w ∧
      ∀ i, 8*x i=y i+z i+w i := by
  let L := coreLeave F
  let X := action L x
  let Y := action L X
  have cube : action L Y=fun i => 4*X i := leave_cubic_action F x
  refine ⟨fun i => Y i+2*X i,fun i => Y i-2*X i,fun i => 8*x i-2*Y i,?_,?_,?_,?_⟩
  · change action L (fun i => Y i+2*X i)=_
    rw [action_add,action_scale,cube]
    funext i
    change 4*X i+2*Y i=2*(Y i+2*X i)
    omega
  · change action L (fun i => Y i-2*X i)=_
    rw [action_sub,action_scale,cube]
    funext i
    change 4*X i-2*Y i= -2*(Y i-2*X i)
    omega
  · change action L (fun i => 8*x i-2*Y i)=_
    rw [action_sub,action_scale,action_scale,cube]
    funext i
    change 8*X i-2*(4*X i)=0*_
    omega
  · intro i
    change 8*x i=(Y i+2*X i)+(Y i-2*X i)+(8*x i-2*Y i)
    omega

/-- The Gram of the original incidence preserves each integral leave mode. -/
theorem gram_preserves_mode (F : Family p s q) {a : Int} {y : Fin (4*p) → Int}
    (mode : IsLeaveMode F a y) : IsLeaveMode F a (action (coreGram F) y) := by
  unfold IsLeaveMode at *
  rw [←action_product,←gram_commutes_leave F,action_product,mode,action_scale]

/-- Distinct leave modes have orthogonal exterior images under Bᵀ. -/
theorem exterior_modes_orthogonal (F : Family p s q) {a b : Int} (different : a≠b)
    (x y : Fin (4*p) → Int) (mx : IsLeaveMode F a x) (my : IsLeaveMode F b y) :
    inner (action (transposed (crossAdj F)) x) (action (transposed (crossAdj F)) y)=0 := by
  let G := coreGram F
  let L := coreLeave F
  let z := action G y
  have mz : action L z=fun i => b*z i := gram_preserves_mode F my
  have sym : transposed L=L := coreLeave_symmetric F
  have same := adjoint_action L x z
  change action L x=fun i => a*x i at mx
  rw [mx,sym,mz,inner_scale_left,inner_scale_right] at same
  have zero : (a-b)*inner x z=0 := by rw [Int.sub_mul,same,Int.sub_self]
  have perp : inner x z=0 := (Int.mul_eq_zero.mp zero).resolve_left (by omega)
  rw [adjoint_action,←action_product]
  exact perp

end Erdos552.ExteriorGraph

#print axioms Erdos552.ExteriorGraph.leave_cubic_action
#print axioms Erdos552.ExteriorGraph.decompose_leave
#print axioms Erdos552.ExteriorGraph.exterior_modes_orthogonal
