import NineClassGraph
import BoundaryInfinite

/-! The complete three-part class graph lifted through the two coordinates
of the ring F₃ × F₃. -/
namespace Ramsey552.NineRingLift
open NineClassGraph

private theorem three : BoundaryInfinite.NaturalPrime 3 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have bound:=Nat.le_of_dvd (by decide : 0<3) hd
  have check : ∀ d : Fin 4,3%d.val=0→d.val=1 ∨ d.val=3 := by decide
  exact check ⟨d,by omega⟩ (Nat.mod_eq_zero_of_dvd hd)

def ternary := PrimeBoundary.primeCoordinate (by decide : 0<3) (BoundaryInfinite.product_of_natural three)

abbrev Vertex := Class × Class

def step (i j x : Class) : Class := (ternary.next i.1 j.1 x.1,ternary.next i.2 j.2 x.2)

def Adj (x y : Vertex) : Prop := Edge x.1 y.1 ∧ step x.1 y.1 x.2=y.2

theorem symmetric {x y : Vertex} (h : Adj x y) : Adj y x := by
  refine ⟨Ne.symm h.1,?_⟩
  rw [←h.2]
  exact Prod.ext (ternary.twice _ _ _) (ternary.twice _ _ _)

theorem loopless (x : Vertex) : ¬Adj x x := fun h=>h.1 rfl

theorem common_unique {x y z w : Vertex} (xy : x≠y) (xz : Adj x z) (yz : Adj y z)
    (xw : Adj x w) (yw : Adj y w) : z=w := by
  have rows : x.1≠y.1 := by
    intro eq
    apply xy
    refine Prod.ext eq ?_
    have toX:=(symmetric xz).2
    have toY:=(symmetric yz).2
    rw [eq] at toX
    exact toX.symm.trans toY
  by_cases cols:z.1=w.1
  · apply Prod.ext cols
    have toZ:=xz.2
    rw [cols] at toZ
    exact toZ.symm.trans xw.2
  rcases corners rows cols xz.1 yz.1 xw.1 yw.1 with h|h
  · exact False.elim (ternary.separate _ _ _ _ _ _ h.1 h.2
      (congrArg Prod.fst (xz.2.trans yz.2.symm)) (congrArg Prod.fst (xw.2.trans yw.2.symm)))
  · exact False.elim (ternary.separate _ _ _ _ _ _ h.1 h.2
      (congrArg Prod.snd (xz.2.trans yz.2.symm)) (congrArg Prod.snd (xw.2.trans yw.2.symm)))

theorem degree (x : Vertex) : ∃ f : Fin 6→Vertex,
    (∀ i j,f i=f j→i=j) ∧ ∀ y,Adj x y ↔ ∃ i,f i=y := by
  let dest := slot (color x.1)
  let f (i : Fin 6) : Vertex := (dest i,step x.1 (dest i) x.2)
  refine ⟨f,fun i j eq=>slot_injective _ i j (congrArg Prod.fst eq),?_⟩
  intro y
  constructor
  · intro h
    obtain ⟨i,hi⟩:=(slot_image x.1 y.1).mp h.1
    refine ⟨i,Prod.ext hi ?_⟩
    change step x.1 (slot (color x.1) i) x.2=y.2
    rw [hi]
    exact h.2
  · rintro ⟨i,rfl⟩
    exact ⟨(slot_image _ _).mpr ⟨i,rfl⟩,rfl⟩

#print axioms symmetric
#print axioms loopless
#print axioms common_unique
#print axioms degree
end Ramsey552.NineRingLift
