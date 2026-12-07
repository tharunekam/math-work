module
prelude
public import Init.Data.List.Lemmas
public import Init.Data.List.Count
public import Init.Data.List.Nat.Range
public import Init.Data.List.Find
public import Init.Data.Bool
public import Init.Omega
public import Init.RCases
public section
namespace Erdos132.ResidualSingletonBudget

structure Model where
  base : List Nat
  stars : List (List Nat)
  masks : List Nat

@[expose] def hasLink (m : Model) (i j c : Nat) : Bool :=
  ((m.masks.getD (i*m.stars.length+j) 0 / 2^c) % 2 == 1)

@[expose] def edges (m : Model) (i j k a b c : Nat) : List Nat :=
  m.base ++ m.stars.getD i [] ++ m.stars.getD j [] ++ m.stars.getD k [] ++ [a,b,c]

@[expose] def deficit (w : List Nat) : Nat :=
  (12-w.count 0)+(12-w.count 1)+(12-w.count 2)+(12-w.count 3)

@[expose] def survives (m : Model) (i j k a b c : Nat) : Bool :=
  let w := edges m i j k a b c
  decide (w.count 4+2≤7 ∧ deficit w+2≤19)

@[expose] def after (m : Model) (i : Nat) : List Nat :=
  (List.range m.stars.length).filter (fun j => decide (i<j))

@[expose] def allowed (m : Model) (i j : Nat) : List Nat :=
  (List.range 5).filter (hasLink m i j)

@[expose] def passes (m : Model) : Bool :=
  (List.range m.stars.length).all (fun i => (after m i).all (fun j =>
    (after m j).all (fun k => (allowed m i j).all (fun a =>
      (allowed m i k).all (fun b => (allowed m j k).all (fun c =>
        !(survives m i j k a b c)))))))

/-- Three distinct singleton stars cannot simultaneously leave enough diameter
edges and unused pairs to complete the four popular short colours. -/
theorem exclude (m : Model) (cert : passes m=true) (i j k a b c : Nat)
    (ij : i<j) (jk : j<k) (present : k<m.stars.length)
    (ltA : a<5) (ltB : b<5) (ltC : c<5)
    (ab : hasLink m i j a=true) (ac : hasLink m i k b=true) (bc : hasLink m j k c=true) :
    ¬ ((edges m i j k a b c).count 4+2≤7 ∧ deficit (edges m i j k a b c)+2≤19) := by
  have fi : i ∈ List.range m.stars.length := List.mem_range.mpr (by omega)
  have fj : j ∈ after m i := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ij⟩
  have fk : k ∈ after m j := List.mem_filter.mpr ⟨List.mem_range.mpr present,decide_eq_true jk⟩
  have fa : a ∈ allowed m i j := List.mem_filter.mpr ⟨List.mem_range.mpr ltA,ab⟩
  have fb : b ∈ allowed m i k := List.mem_filter.mpr ⟨List.mem_range.mpr ltB,ac⟩
  have fc : c ∈ allowed m j k := List.mem_filter.mpr ⟨List.mem_range.mpr ltC,bc⟩
  have P := List.all_eq_true.mp cert i fi
  have Q := List.all_eq_true.mp P j fj
  have R := List.all_eq_true.mp Q k fk
  have S := List.all_eq_true.mp R a fa
  have T := List.all_eq_true.mp S b fb
  have U := List.all_eq_true.mp T c fc
  intro accepted
  have one : survives m i j k a b c = true := decide_eq_true accepted
  simp only [one,Bool.not_true] at U
  cases U

end Erdos132.ResidualSingletonBudget
#print axioms Erdos132.ResidualSingletonBudget.exclude
