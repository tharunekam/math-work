module
prelude
public import PrimitiveSignedCompletion
public import Init.Data.List.Lemmas

@[expose] public section
namespace Erdos41.CriticalGapMatrix

open PrimitiveSignedCompletion

/-- A signed row has one oriented head and tail per occurrence of a role. -/
theorem short_row {h : Nat} {S : Nat → Prop} {ι : Type u} (bh : BH h S)
    (head tail : ι → Nat) (colour : Nat → ι)
    (hs : ∀ i, S (head i)) (ts : ∀ i, S (tail i))
    (hc : ∀ i, colour (head i) = i) (tc : ∀ i, colour (tail i) = i)
    (roles : List ι) (small : roles.length ≤ h)
    (eq : (roles.map head).sum = (roles.map tail).sum) :
    ∀ i ∈ roles, head i = tail i := by
  intro i hi
  let pad := List.replicate (h - roles.length) (tail i)
  have onp : On S pad := by
    intro a ha
    have e := (List.mem_replicate.mp ha).2
    exact e ▸ ts i
  have onm (f : ι → Nat) (hf : ∀ j, S (f j)) : On S (roles.map f ++ pad) := by
    intro a ha
    rcases List.mem_append.mp ha with hx | hy
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact hf j
    · exact onp a hy
  have lengthOk (f : ι → Nat) : (roles.map f ++ pad).length = h := by
    simp only [List.length_append, List.length_map, pad, List.length_replicate]
    omega
  have perm := bh _ _ (lengthOk head) (lengthOk tail) (onm head hs) (onm tail ts)
    (by simp only [List.sum_append, eq])
  have hm : head i ∈ roles.map head ++ pad :=
    List.mem_append_left _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  rcases List.mem_append.mp (perm.mem_iff.mp hm) with hy | hp
  · obtain ⟨j, _, e⟩ := List.mem_map.mp hy
    have ij : j = i := by simpa only [tc, hc] using congrArg colour e
    subst j
    exact e.symm
  · exact (List.mem_replicate.mp hp).2

def front {ι : Type u} (x y : ι → Nat) (orientation : ι → Bool) (i : ι) : Nat :=
  if orientation i then x i else y i

/-- Earlier roles may enter an arbitrary arithmetical elimination, provided their
equality exposes a new h-bounded signed row equation. -/
inductive Certificate {ι : Type u} (h : Nat) (x y : ι → Nat) : List ι → Prop
  | empty : Certificate h x y []
  | step {old : List ι} (prior : Certificate h x y old) (fresh : List ι)
      (orientation : ι → Bool) (small : fresh.length ≤ h)
      (read : (∀ j ∈ old, x j = y j) →
        (fresh.map (front x y orientation)).sum =
        (fresh.map (front y x orientation)).sum) :
      Certificate h x y (old ++ fresh)

theorem checked {h : Nat} {S : Nat → Prop} {ι : Type u} (bh : BH h S)
    {x y : ι → Nat} (colour : Nat → ι) (xs : ∀ i, S (x i)) (ys : ∀ i, S (y i))
    (xc : ∀ i, colour (x i) = i) (yc : ∀ i, colour (y i) = i)
    {roles : List ι} (cert : Certificate h x y roles) :
    ∀ i ∈ roles, x i = y i := by
  induction cert with
  | empty => simp
  | step prior fresh o small read ih =>
    intro i hi
    rcases List.mem_append.mp hi with hold | hf
    · exact ih i hold
    · have e := short_row bh (front x y o) (front y x o) colour
        (fun j => by cases h' : o j <;> simp [front, h', xs, ys])
        (fun j => by cases h' : o j <;> simp [front, h', xs, ys])
        (fun j => by cases h' : o j <;> simp [front, h', xc, yc])
        (fun j => by cases h' : o j <;> simp [front, h', xc, yc])
        fresh small (read ih) i hf
      cases h' : o i <;> simp [front, h'] at e
      · exact e.symm
      · exact e

#print axioms short_row
#print axioms checked
end Erdos41.CriticalGapMatrix
