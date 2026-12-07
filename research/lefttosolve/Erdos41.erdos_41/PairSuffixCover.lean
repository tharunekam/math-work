module
prelude
public import SingleDeletionCover
public import FrontierExactBitset

@[expose] public section
namespace Erdos41.PairSuffixCover

/-- Between lo inclusive and hi exclusive, every bit outside the live list is
accounted for by one- or two-copy collisions with the old row. -/
def Window (row twice live : List Nat) (lo hi : Nat) : Prop :=
  (((FrontierExactBitset.sparseBlocked twice row ||| SingleDeletionCover.marked live) |||
    (2^lo-1)) &&& (2^hi-1)) = 2^hi-1

instance (row twice live : List Nat) (lo hi : Nat) : Decidable (Window row twice live lo hi) := by
  unfold Window
  infer_instance

theorem within {P : Nat → Prop} (B : PrefixTransplant.B3 P)
    (row twice live : List Nat) (lo hi x : Nat) (inside : ∀ z∈row,P z)
    (fresh : x∉row) (px : P x) (lower : lo≤x) (upper : x<hi)
    (w : Window row twice live lo hi) : x∈live := by
  have bottom : (2^lo-1 : Nat).testBit x=false := by simp [Nat.not_lt.mpr lower]
  have top : (2^hi-1 : Nat).testBit x=true := by simp [upper]
  have flag := congrArg (fun n : Nat => n.testBit x) w
  change ((((FrontierExactBitset.sparseBlocked twice row ||| SingleDeletionCover.marked live) |||
    (2^lo-1)) &&& (2^hi-1)).testBit x) = (2^hi-1).testBit x at flag
  rw [Nat.testBit_and,Nat.testBit_or,Nat.testBit_or,bottom,top] at flag
  cases a : (FrontierExactBitset.sparseBlocked twice row).testBit x with
  | true => exact False.elim ((FrontierExactBitset.sparse_excludes twice B row inside x fresh a) px)
  | false =>
    apply SingleDeletionCover.mark_mem live x
    cases b : (SingleDeletionCover.marked live).testBit x with
    | true => rfl
    | false => simp [a,b] at flag

structure Branch where
  site : Nat
  face : Nat × Nat
  twice : List Nat
deriving Repr, DecidableEq

def check (row : List Nat) (M : Nat) (faces : List (Nat × Nat))
    (pivot : Nat × Nat) (twice : List Nat) (children : List Branch) : Bool :=
  decide (pivot∈faces ∧ pivot.1≤pivot.2) &&
  (decide (Window row twice (children.map Branch.site) (M+1) pivot.2) &&
    children.all (fun c => decide (c.face∈faces ∧ c.face.1≤c.site ∧
      Window (c.site::row) c.twice [] (c.site+1) c.face.2)))

/-- A finite interval certificate dominates every pair of future sites,
including pairs arbitrarily far beyond all tested integers. -/
theorem necessary {P : Nat → Prop} (B : PrefixTransplant.B3 P)
    (row : List Nat) (M : Nat) (faces : List (Nat × Nat)) (pivot : Nat × Nat)
    (twice : List Nat) (children : List Branch) (cert : check row M faces pivot twice children=true)
    (inside : ∀ z∈row,P z) (bounded : ∀ z∈row,z≤M)
    (x y : Nat) (px : P x) (py : P y) (new : M<x) (xy : x<y) :
    ∃ f∈faces, f.1≤x ∧ f.2≤y := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at cert
  obtain ⟨⟨hp,hord⟩,root,child⟩ := cert
  by_cases small : x<pivot.2
  · have fresh : x∉row := fun hx => Nat.not_le_of_gt new (bounded x hx)
    have inSites := within B row twice (children.map Branch.site) (M+1) pivot.2 x
      inside fresh px (by omega) small root
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp inSites
    obtain ⟨hf,hx,clear⟩ := child c hc
    have sub : ∀z∈c.site::row,P z := by
      intro z hz
      rcases List.mem_cons.mp hz with he|old
      · rw [he,eq]
        exact px
      · exact inside z old
    have yFresh : y∉c.site::row := by
      intro hy
      rcases List.mem_cons.mp hy with he|old
      · omega
      · have := bounded y old
        omega
    refine ⟨c.face,hf,by omega,?_⟩
    by_cases before : y<c.face.2
    · have impossible := within B (c.site::row) c.twice [] (c.site+1) c.face.2 y
        sub yFresh py (by omega) before clear
      exact False.elim (List.not_mem_nil impossible)
    · omega
  · exact ⟨pivot,hp,by omega,by omega⟩

end Erdos41.PairSuffixCover
#print axioms Erdos41.PairSuffixCover.within
#print axioms Erdos41.PairSuffixCover.necessary
