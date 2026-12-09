module
prelude
public import ListTripleBridge
public import Init.Grind

@[expose] public section

namespace Erdos41.RankWindowFourGap

structure Record where
  head₁ : Nat
  head₂ : Nat
  tail₁ : Nat
  tail₂ : Nat

def Valid (P : Nat → Prop) (tag : Nat → Nat) (r : Record) : Prop :=
  P r.head₁ ∧ P r.head₂ ∧ P r.tail₁ ∧ P r.tail₂ ∧
  tag r.head₁ = 0 ∧ tag r.head₂ = 1 ∧ tag r.tail₁ = 2 ∧ tag r.tail₂ = 3

def Shared (r s : Record) : Prop :=
  r.head₁ = s.head₁ ∨ r.head₂ = s.head₂ ∨ r.tail₁ = s.tail₁ ∨ r.tail₂ = s.tail₂

def EqualLabel (r s : Record) : Prop :=
  r.head₁ + r.head₂ + s.tail₁ + s.tail₂ =
    s.head₁ + s.head₂ + r.tail₁ + r.tail₂

private theorem supported {P : Nat → Prop} {x y z : Nat} (hx : P x) (hy : P y)
    (hz : P z) : ∀ t ∈ [x,y,z], P t := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> assumption

private theorem recover {P : Nat → Prop} (uniq : ListTripleBridge.Unique P)
    (tag : Nat → Nat) {a b c x y z : Nat} (ha : P a) (hb : P b) (hc : P c)
    (hx : P x) (hy : P y) (hz : P z) (s : a+b+c=x+y+z)
    (ax : tag a = tag x) (byy : tag b = tag y) (cz : tag c = tag z)
    (xy : tag x ≠ tag y) (xz : tag x ≠ tag z) (yz : tag y ≠ tag z) :
    a=x ∧ b=y ∧ c=z := by
  have perm := uniq _ _ (supported ha hb hc) (supported hx hy hz) rfl rfl
    (by simp only [List.sum_cons, List.sum_nil, Nat.add_zero]; omega)
  have aa := perm.mem_iff.mp (show a ∈ [a,b,c] from .head _)
  have bb := perm.mem_iff.mp (show b ∈ [a,b,c] from .tail _ (.head _))
  have cc := perm.mem_iff.mp (show c ∈ [a,b,c] from .tail _ (.tail _ (.head _)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at aa bb cc
  have ea : a=x := by
    rcases aa with e|e|e
    · exact e
    · exact False.elim (xy (ax.symm.trans (congrArg tag e)))
    · exact False.elim (xz (ax.symm.trans (congrArg tag e)))
  have eb : b=y := by
    rcases bb with e|e|e
    · exact False.elim (xy ((congrArg tag e).symm.trans byy))
    · exact e
    · exact False.elim (yz (byy.symm.trans (congrArg tag e)))
  have ec : c=z := by
    rcases cc with e|e|e
    · exact False.elim (xz ((congrArg tag e).symm.trans cz))
    · exact False.elim (yz ((congrArg tag e).symm.trans cz))
    · exact e
  exact ⟨ea,eb,ec⟩

/-- In a fixed signed label fiber, a shared endpoint forces equality of all four sites. -/
theorem shared_iff_equal {P : Nat → Prop} (uniq : ListTripleBridge.Unique P)
    (tag : Nat → Nat) (r s : Record) (vr : Valid P tag r) (vs : Valid P tag s)
    (labels : EqualLabel r s) : Shared r s ↔ r=s := by
  constructor
  · intro share
    obtain ⟨a,b,c,d⟩ := r
    obtain ⟨e,f,g,h⟩ := s
    rcases vr with ⟨pa,pb,pc,pd,ca,cb,cc,cd⟩
    rcases vs with ⟨pe,pf,pg,ph,ce,cf,cg,ch⟩
    change a+b+g+h=e+f+c+d at labels
    change tag a = 0 at ca
    change tag b = 1 at cb
    change tag c = 2 at cc
    change tag d = 3 at cd
    change tag e = 0 at ce
    change tag f = 1 at cf
    change tag g = 2 at cg
    change tag h = 3 at ch
    change a=e ∨ b=f ∨ c=g ∨ d=h at share
    rcases share with ae | bf | cg' | dh
    · have hh : b=f ∧ g=c ∧ h=d :=
        recover uniq tag pb pg ph pf pc pd (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨h₁,h₂,h₃⟩ := hh
      cases ae
      cases h₁
      cases h₂
      cases h₃
      rfl
    · have hh : a=e ∧ g=c ∧ h=d :=
        recover uniq tag pa pg ph pe pc pd (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨h₁,h₂,h₃⟩ := hh
      cases bf
      cases h₁
      cases h₂
      cases h₃
      rfl
    · have hh : a=e ∧ b=f ∧ h=d :=
        recover uniq tag pa pb ph pe pf pd (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨h₁,h₂,h₃⟩ := hh
      cases cg'
      cases h₁
      cases h₂
      cases h₃
      rfl
    · have hh : a=e ∧ b=f ∧ g=c :=
        recover uniq tag pa pb pg pe pf pc (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨h₁,h₂,h₃⟩ := hh
      cases dh
      cases h₁
      cases h₂
      cases h₃
      rfl
  · intro eq
    cases eq
    exact Or.inl rfl

end Erdos41.RankWindowFourGap
#print axioms Erdos41.RankWindowFourGap.shared_iff_equal

namespace Erdos41.RankWindowMomentConic
open Lean Grind

def total {K : Type} [CommRing K] (f : K → K → K) : List (K × K) → K
  | [] => 0
  | (x,y)::xs => f x y + total f xs

private theorem square_terms {K : Type} [CommRing K] (xs : List (K × K)) :
    total (fun x y => x^2-y^2) xs =
      total (fun x y => (x-y)*(x+y)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨x,y⟩ := a
    simp only [total, ih]
    grind only

private theorem cube_terms {K : Type} [CommRing K] (xs : List (K × K)) :
    4 * total (fun x y => x^3-y^3) xs =
      3 * total (fun x y => (x-y)*(x+y)^2) xs +
        total (fun x y => (x-y)^3) xs := by
  induction xs with
  | nil => simp only [total]; grind only
  | cons a xs ih =>
    obtain ⟨x,y⟩ := a
    simp only [total]
    grind only

/-- Cleared conic equations for a list of matched parameters, in every commutative ring. -/
theorem equations {K : Type} [CommRing K] (xs : List (K × K))
    (squares : total (fun x y => x^2-y^2) xs = 0)
    (cubes : total (fun x y => x^3-y^3) xs = 0) :
    total (fun x y => (x-y)*(x+y)) xs = 0 ∧
      3 * total (fun x y => (x-y)*(x+y)^2) xs +
        total (fun x y => (x-y)^3) xs = 0 := by
  constructor
  · exact (square_terms xs).symm.trans squares
  · rw [← cube_terms, cubes]
    grind only

end Erdos41.RankWindowMomentConic
#print axioms Erdos41.RankWindowMomentConic.equations
