import ApexAmbient

/-! Complete the affine polarity graph and its class vertices with the point at infinity. -/
namespace Ramsey552.InfinityAmbient
open PrimeFiber EdgePentagons

def IsApex {V J : Type} : Sum V J → Prop
  | .inl _ => False
  | .inr _ => True

def Adj {t p : Nat} {J : Type} (label : J → Fin t) :
    Sum (Sum (Vertex t p) J) Unit → Sum (Sum (Vertex t p) J) Unit → Prop
  | .inl x,.inl y => ApexAmbient.Adj label x y
  | .inl x,.inr _ => IsApex x
  | .inr _,.inl y => IsApex y
  | .inr _,.inr _ => False

private theorem uniqueApex {t p : Nat} {J : Type} {label : J → Fin t}
    (inject : ∀ i j,label i=label j → i=j) {a b z : Sum (Vertex t p) J}
    (left : IsApex a) (right : IsApex b)
    (az : ApexAmbient.Adj label a z) (bz : ApexAmbient.Adj label b z) : a=b := by
  cases a with
  | inl a => exact False.elim left
  | inr a =>
    cases b with
    | inl b => exact False.elim right
    | inr b =>
      cases z with
      | inr z => exact False.elim az
      | inl z => exact congrArg Sum.inr (inject a b (Eq.trans (show z.1=label a from az).symm bz))

/-- The point at infinity joins the class apexes. Every two distinct vertices have at most
one common neighbor, including the new point. -/
def graph {t p : Nat} {J : Type} (label : J→Fin t)
    (inject : ∀ i j,label i=label j→i=j) (region : t≤p)
    (prime : PrimeRuler.PrimeDivisor p) : Graph (Sum (Sum (Vertex t p) J) Unit) := by
  let g := ApexAmbient.graph label inject region prime
  refine {adj:=Adj label,symm:=?_,loopless:=?_,unique:=?_}
  · intro x y h
    cases x <;> cases y
    · exact g.symm h
    all_goals exact h
  · intro x
    cases x with
    | inl u => exact g.loopless u
    | inr u => exact id
  · intro u v a b distinct ua va ub vb
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        cases a with
        | inl a =>
          cases b with
          | inl b => exact congrArg Sum.inl (g.unique (fun e=>distinct (congrArg Sum.inl e)) ua va ub vb)
          | inr b => exact (distinct (congrArg Sum.inl (uniqueApex inject ub vb ua va))).elim
        | inr a =>
          cases b with
          | inl b => exact (distinct (congrArg Sum.inl (uniqueApex inject ua va ub vb))).elim
          | inr b => cases a;cases b;rfl
      | inr v =>
        cases a with
        | inr a => exact va.elim
        | inl a =>
          cases b with
          | inr b => exact vb.elim
          | inl b => exact congrArg Sum.inl (uniqueApex inject va vb (g.symm ua) (g.symm ub))
    | inr u =>
      cases v with
      | inr v => cases u;cases v;exact (distinct rfl).elim
      | inl v =>
        cases a with
        | inr a => exact ua.elim
        | inl a =>
          cases b with
          | inr b => exact ub.elim
          | inl b => exact congrArg Sum.inl (uniqueApex inject ua ub (g.symm va) (g.symm vb))

#print axioms graph
end Ramsey552.InfinityAmbient
