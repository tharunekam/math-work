module
prelude
public import Repeated41ForestSplit
import Init.Data.List.Perm
import Init.Data.Nat.Lemmas
import Init.WF
import Init.Omega
import Init.RCases

public section
namespace Repeated41ForestSplit

/-- An ordinary prime's unique supplier is one of the two exceptional factors
or another ordinary prime. -/
inductive Supplier where
  | binary
  | repeated
  | ordinary (p : Nat)
  deriving DecidableEq

/-- Trace suppliers upward. The maximum supported prime strictly bounds the
number of ordinary steps. Values on invalid edges are irrelevant to the lemmas. -/
def binarySide (M : Nat) (source : Nat → Supplier) (p : Nat) : Bool :=
  match source p with
  | .binary => true
  | .repeated => false
  | .ordinary q => if _ : p < q ∧ q ≤ M then binarySide M source q else false
termination_by M-p
decreasing_by omega

theorem side_binary {M p : Nat} {source : Nat → Supplier} (h : source p = .binary) :
    binarySide M source p = true := by rw [binarySide, h]

theorem side_repeated {M p : Nat} {source : Nat → Supplier} (h : source p = .repeated) :
    binarySide M source p = false := by rw [binarySide, h]

theorem side_ordinary {M p q : Nat} {source : Nat → Supplier}
    (h : source p = .ordinary q) (edge : p < q) (bound : q ≤ M) :
    binarySide M source p = binarySide M source q := by
  rw [binarySide,h]
  simp [edge,bound]

private theorem filter_orthogonal (side : Nat → Bool) (vs : List Nat) (b : Bool)
    (same : ∀ p ∈ vs, side p = b) : vs.filter side = if b then vs else [] := by
  induction vs with
  | nil => cases b <;> rfl
  | cons p vs ih =>
    have hp := same p (List.mem_cons_self ..)
    have tail := ih (fun q hq => same q (List.mem_cons_of_mem _ hq))
    cases b <;> simp [hp,tail]

private theorem filter_children (side : Nat → Bool) (children : Nat → List Nat)
    (vs : List Nat) (same : ∀ p ∈ vs, ∀ q ∈ children p, side q = side p) :
    (vs.flatMap children).filter side = (vs.filter side).flatMap children := by
  induction vs with
  | nil => rfl
  | cons p vs ih =>
    have hp := filter_orthogonal side (children p) (side p) (same p (List.mem_cons_self ..))
    have tail := ih (fun q hq => same q (List.mem_cons_of_mem _ hq))
    cases hs : side p <;> simp [hs,List.filter_append,hp,tail]

/-- Restrict the complete list of children and roots to one of the two forests. -/
theorem partition_cover {all r1 r2 : List Nat} {children : Nat → List Nat} {side : Nat → Bool}
    (cover : all.Perm ((r1++r2)++all.flatMap children))
    (in1 : ∀ p ∈ r1, side p = true) (in2 : ∀ p ∈ r2, side p = false)
    (same : ∀ p ∈ all, ∀ q ∈ children p, side q = side p) :
    (all.filter side).Perm (r1 ++ (all.filter side).flatMap children) := by
  have h := cover.filter (p := side)
  have h1 := filter_orthogonal side r1 true in1
  have h2 := filter_orthogonal side r2 false in2
  simpa [List.filter_append,h1,h2,filter_children side children all same] using h

end Repeated41ForestSplit
