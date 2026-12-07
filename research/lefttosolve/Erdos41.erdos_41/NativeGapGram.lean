module
prelude
public import ListTripleBridge
public import Init.ByCases
public import Init.Data.List.Perm

@[expose] public section
namespace Erdos41.NativeGapGram

def Supported (P : Nat → Prop) (xs : List Nat) : Prop := ∀ x ∈ xs, P x

def UniqueAt (P : Nat → Prop) (h : Nat) : Prop :=
  ∀ xs ys : List Nat, Supported P xs → Supported P ys →
    xs.length=h → ys.length=h → xs.sum=ys.sum → xs.Perm ys

/-- An off-diagonal native correlation record must arise by adding the two
gap endpoints to one common multiset. No restriction on internal multiplicities. -/
def Faces (P : Nat → Prop) (k : Nat) : Prop :=
  ∀ a b, P a → P b → a ≠ b → ∀ xs ys : List Nat, Supported P xs → Supported P ys →
    xs.length=k → ys.length=k → a+xs.sum=b+ys.sum →
    ∃ rest, xs.Perm (b :: rest) ∧ ys.Perm (a :: rest)

private theorem cons_support {P : Nat → Prop} {a : Nat} {xs : List Nat}
    (ha : P a) (hs : Supported P xs) : Supported P (a :: xs) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | mem
  · exact ha
  · exact hs _ mem

theorem faces_of_unique {P : Nat → Prop} {k : Nat} (h : UniqueAt P (k+1)) : Faces P k := by
  intro a b ha hb ne xs ys sx sy lx ly sum
  have perm : (a :: xs).Perm (b :: ys) := h _ _ (cons_support ha sx) (cons_support hb sy)
    (by simp [lx]) (by simp [ly]) (by simpa only [List.sum_cons] using sum)
  have member : b ∈ xs := by
    have hit := perm.mem_iff.mpr (show b ∈ b :: ys from .head _)
    exact (List.mem_cons.mp hit).resolve_left (fun e => ne e.symm)
  have split := List.perm_cons_erase member
  have common : (b :: a :: xs.erase b).Perm (b :: ys) :=
    (List.Perm.swap _ _ _).trans ((split.symm.cons a).trans perm)
  exact ⟨xs.erase b,split,common.cons_inv.symm⟩

/-- A contributing correlation record has exactly one residual multiset. -/
theorem residual_unique {a : Nat} {xs p q : List Nat}
    (left : xs.Perm (a :: p)) (right : xs.Perm (a :: q)) : p.Perm q :=
  (left.symm.trans right).cons_inv

theorem native_iff {P : Nat → Prop} {k a b : Nat} (h : UniqueAt P (k+1))
    (ha : P a) (hb : P b) (ne : a ≠ b) {xs ys : List Nat}
    (sx : Supported P xs) (sy : Supported P ys) (lx : xs.length=k) (ly : ys.length=k) :
    a+xs.sum=b+ys.sum ↔ ∃ rest, xs.Perm (b :: rest) ∧ ys.Perm (a :: rest) := by
  constructor
  · exact faces_of_unique h a b ha hb ne xs ys sx sy lx ly
  · rintro ⟨rest,hx,hy⟩
    have x := hx.sum_nat
    have y := hy.sum_nat
    simp only [List.sum_cons] at x y
    omega

theorem unique_iff_lower_faces {P : Nat → Prop} {k c : Nat} (hc : P c) :
    UniqueAt P (k+1) ↔ UniqueAt P k ∧ Faces P k := by
  constructor
  · intro h
    refine ⟨?_,faces_of_unique h⟩
    intro xs ys sx sy lx ly sum
    have perm : (c :: xs).Perm (c :: ys) := h _ _ (cons_support hc sx) (cons_support hc sy)
      (by simp [lx]) (by simp [ly]) (by simp [sum])
    exact perm.cons_inv
  · rintro ⟨lower,faces⟩ xs ys sx sy lx ly sum
    cases xs with
    | nil => simp at lx
    | cons a xs =>
      cases ys with
      | nil => simp at ly
      | cons b ys =>
        have ha := sx a (.head _)
        have hb := sy b (.head _)
        have tx : Supported P xs := fun v hv => sx v (.tail _ hv)
        have ty : Supported P ys := fun v hv => sy v (.tail _ hv)
        simp only [List.length_cons] at lx ly
        have lx' : xs.length=k := by omega
        have ly' : ys.length=k := by omega
        simp only [List.sum_cons] at sum
        by_cases eq : a=b
        · subst b
          exact (lower _ _ tx ty lx' ly' (by omega)).cons a
        · obtain ⟨rest,x,y⟩ := faces a b ha hb eq xs ys tx ty lx' ly' sum
          exact (x.cons a).trans ((List.Perm.swap _ _ _).trans (y.symm.cons b))

/-- Specialization to the ordinary genuine triple-uniqueness predicate. -/
theorem triple_faces {P : Nat → Prop} (h : ListTripleBridge.Unique P) : Faces P 2 :=
  faces_of_unique (k := 2) h

end Erdos41.NativeGapGram
