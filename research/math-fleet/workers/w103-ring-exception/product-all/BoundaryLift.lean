import BoundaryClasses

/-! Lift the two-clique construction through two coordinate matching systems. -/
namespace Ramsey552.BoundaryLift
open BoundaryClasses

/-- Each pair of class labels specifies a perfect matching of fibers.
A nonzero rectangle of labels cannot have constant differences of matches. -/
structure Coordinate (L : Type u) (X : Type v) where
  next : L→L→X→X
  twice : ∀ a b x, next b a (next a b x)=x
  separate : ∀ a b c d x y, a≠b → c≠d → next a c x=next b c y → next a d x≠next b d y

abbrev Vertex (F : Type u) (X : Type v) (Y : Type w) := Class F × (X × Y)

def step (A : Coordinate Bool X) (B : Coordinate F Y) (i j : Class F) (x : X×Y) :=
  (A.next i.1 j.1 x.1,B.next i.2 j.2 x.2)

def Adj (A : Coordinate Bool X) (B : Coordinate F Y) (f : F→F) (x y : Vertex F X Y) : Prop :=
  Edge f x.1 y.1 ∧ step A B x.1 y.1 x.2=y.2

theorem symmetric (A : Coordinate Bool X) (B : Coordinate F Y) (f : F→F)
    {x y : Vertex F X Y} (h : Adj A B f x y) : Adj A B f y x := by
  refine ⟨BoundaryClasses.symmetric f _ _ h.1,?_⟩
  rw [←h.2]
  exact Prod.ext (A.twice _ _ _) (B.twice _ _ _)

theorem loopless (A : Coordinate Bool X) (B : Coordinate F Y) (f : F→F) (x : Vertex F X Y) :
    ¬Adj A B f x x := fun h=>BoundaryClasses.loopless f x.1 h.1

/-- Two distinct vertices cannot have two distinct common neighbors. -/
theorem common_unique (A : Coordinate Bool X) (B : Coordinate F Y)
    (f : F→F) (inj : ∀ i j, f i=f j→i=j)
    {x y z w : Vertex F X Y} (xy : x≠y) (xz : Adj A B f x z) (yz : Adj A B f y z)
    (xw : Adj A B f x w) (yw : Adj A B f y w) : z=w := by
  have rows : x.1≠y.1 := by
    intro eq
    apply xy
    refine Prod.ext eq ?_
    have toX := (symmetric A B f xz).2
    have toY := (symmetric A B f yz).2
    rw [eq] at toX
    exact toX.symm.trans toY
  by_cases cols:z.1=w.1
  · apply Prod.ext cols
    have X:=xz.2
    rw [cols] at X
    exact X.symm.trans xw.2
  rcases corners f inj rows cols xz.1 yz.1 xw.1 yw.1 with h|h
  · exact False.elim (A.separate _ _ _ _ _ _ h.1 h.2
      (congrArg Prod.fst (xz.2.trans yz.2.symm)) (congrArg Prod.fst (xw.2.trans yw.2.symm)))
  · exact False.elim (B.separate _ _ _ _ _ _ h.1 h.2
      (congrArg Prod.snd (xz.2.trans yz.2.symm)) (congrArg Prod.snd (xw.2.trans yw.2.symm)))

/-- A neighbor bijection for the full lift, with one slot for every other
same-layer class and two additional slots. -/
theorem slots (A : Coordinate Bool X) (B : Coordinate F Y) (f g : F→F)
    (fg : ∀ i,f (g i)=i) (gf : ∀ i,g (f i)=i) (free : ∀ i,f i≠i) (x : Vertex F X Y) :
    ∃ code : Sum {j : F // j≠x.1.2} Bool→Vertex F X Y,
      (∀ a b, code a=code b→a=b) ∧ ∀ y,Adj A B f x y ↔ ∃ a,code a=y := by
  let target:=neighbor f g x.1.1 x.1.2
  let code (a : Sum {j : F // j≠x.1.2} Bool) : Vertex F X Y :=
    (target a,step A B x.1 (target a) x.2)
  refine ⟨code,fun a b eq=>neighbor_injective f g fg free _ _ a b (congrArg Prod.fst eq),?_⟩
  intro y
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (neighbor_image f g fg gf x.1.1 x.1.2 y.1).mp h.1
    refine ⟨a,Prod.ext ha ?_⟩
    change step A B x.1 (neighbor f g x.1.1 x.1.2 a) x.2=y.2
    rw [ha]
    exact h.2
  · rintro ⟨a,rfl⟩
    exact ⟨(neighbor_image f g fg gf _ _ _).mpr ⟨a,rfl⟩,rfl⟩

#print axioms symmetric
#print axioms loopless
#print axioms common_unique
#print axioms slots
end Ramsey552.BoundaryLift
