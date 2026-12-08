module

public import SquareBlockRestriction

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

private def hostSum (f : Vertex p s → Nat) :=
  finiteSum (fun u => f (.inl u)) + finiteSum (fun w => f (.inr w))

private theorem hs_congr {f g : Vertex p s → Nat} (h : ∀ v, f v=g v) : hostSum f=hostSum g := by
  unfold hostSum
  rw [sum_congr (fun i => h (.inl i)),sum_congr (fun i => h (.inr i))]

private theorem hs_add (f g : Vertex p s → Nat) : hostSum (fun x => f x+g x)=hostSum f+hostSum g := by
  unfold hostSum
  simp only [sum_add]
  omega

private theorem hs_scale (k : Nat) (f : Vertex p s → Nat) :
    hostSum (fun x => k*f x)=k*hostSum f := by
  simp only [hostSum,sum_scale,Nat.mul_add]

private theorem hs_swap (f : Vertex p s → Vertex p s → Nat) :
    hostSum (fun x => hostSum (f x))=hostSum (fun y => hostSum (fun x => f x y)) := by
  unfold hostSum
  simp only [sum_add]
  rw [sum_swap (fun x y => f (.inl x) (.inl y)),sum_swap (fun x y => f (.inl x) (.inr y)),
      sum_swap (fun x y => f (.inr x) (.inl y)),sum_swap (fun x y => f (.inr x) (.inr y))]
  omega

private def hostIndex : Vertex p s → Nat
  | .inl u => u.val
  | .inr v => 4*p+v.val

private theorem index_injective (a b : Vertex p s) (e : hostIndex a=hostIndex b) : a=b := by
  cases a with
  | inl u =>
    cases b with
    | inl v => exact congrArg Sum.inl (Fin.ext e)
    | inr v => simp only [hostIndex] at e; omega
  | inr u =>
    cases b with
    | inl v => simp only [hostIndex] at e; omega
    | inr v => exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel e))

private theorem symmetric_even (K : Vertex p s → Vertex p s → Nat)
    (symm : ∀ x y, K x y=K y x) (zero : ∀ x,K x x=0) :
    ∃ d, hostSum (fun x => hostSum (K x))=d+d := by
  let upper (x y : Vertex p s) := if hostIndex x<hostIndex y then K x y else 0
  have split (x y) : K x y=upper x y+upper y x := by
    by_cases e : hostIndex x=hostIndex y
    · have eq := index_injective x y e
      subst y
      simp [upper,zero]
    · by_cases h : hostIndex x<hostIndex y
      · simp [upper,h,Nat.not_lt.mpr (Nat.le_of_lt h)]
      · have k : hostIndex y<hostIndex x := by omega
        simp [upper,h,k,symm x y]
  refine ⟨hostSum (fun x => hostSum (upper x)),?_⟩
  rw [hs_congr (fun x => (hs_congr (split x)).trans (hs_add (upper x) (fun y => upper y x))),
      hs_add,←hs_swap upper]

/-- At a vertex of odd host degree, some incident original edge joins it
to one of the two neighbors on its entire leave square. -/
theorem odd_incident_leave_edge (F : Family p s q) (even : q%2=0) (i : Fin p) (a : Fin 4) :
    ∃ b, a.val%2≠b.val%2 ∧ squareBlock F i i a b=true := by
  apply Classical.byContradiction
  intro absent
  let u : Vertex p s := .inl (F.label i a)
  let edge (x y : Vertex p s) := (F.adjacent x y).toNat
  let K (x y : Vertex p s) := edge u x * (edge x y * edge y u)
  have esymm (x y) : edge x y = edge y x := congrArg Bool.toNat (F.symmetric x y)
  have symm (x y) : K x y=K y x := by
    dsimp only [K]
    rw [esymm x y,esymm y u,esymm x u]
    ac_rfl
  have zero (x) : K x x=0 := by simp only [K,edge,F.loopless,Bool.toNat_false,Nat.zero_mul,Nat.mul_zero]
  have row (x) : hostSum (K x)=edge u x := by
    rw [show hostSum (K x)=edge u x * walks F x u from hs_scale _ _]
    by_cases h : F.adjacent u x=true
    · have ne : u≠x := by
        intro eq
        subst x
        rw [F.loopless] at h
        contradiction
      have common : ∃ y, F.adjacent u y=true ∧ F.adjacent x y=true := by
        apply Classical.byContradiction
        intro n
        obtain ⟨b,eq,opp⟩ := (F.leave i a x ne).1 n
        subst x
        exact absent ⟨b,opp,h⟩
      obtain ⟨y,h₁,h₂⟩ := common
      rw [unique_walk_count F (Ne.symm ne) ⟨y,h₂,h₁⟩,Nat.mul_one]
    · simp [edge,Bool.eq_false_iff.mpr h]
  obtain ⟨d,hd⟩ := symmetric_even K symm zero
  have e : hostSum (edge u)=q+3 := F.degree (F.label i a)
  rw [hs_congr row,e] at hd
  omega

#print axioms odd_incident_leave_edge

end Erdos552.ExteriorGraph
