module
prelude
public import CappedSparseRows

@[expose] public section
namespace Erdos132.CappedSparseRows.DenominatorNorm
open Erdos132.FourCoefficient
set_option Elab.async false

/-- Return the first cofactor column of the multiplication matrix. In the cubic
chart the last two rows determine it by their integer cross product. -/
def adjugate (c : Shape) (v : V) : V :=
  match c with
  | .hex => constant 1
  | .hept =>
    let tv := step (modulus .hept) v
    let ttv := step (modulus .hept) tv
    ⟨tv.b*ttv.c-ttv.b*tv.c, ttv.b*v.c-v.b*ttv.c, v.b*tv.c-tv.b*v.c, 0⟩

def integerNorm (c : Shape) (v : V) : Int :=
  match c with
  | .hex => v.a
  | .hept =>
    let a := adjugate .hept v
    v.a*a.a+v.c*a.b+(v.b+5*v.c)*a.c

def check (p : Certificate) : Bool :=
  decide (integerNorm p.chart p.denominator ≠ 0)

theorem cofactor_identity (c : Shape) (v : V) (h : Closed (modulus c) v) :
    mul (modulus c) (adjugate c v) v = constant (integerNorm c v) := by
  obtain ⟨a,b,d,e⟩ := v
  cases c with
  | hex =>
    obtain ⟨rfl,rfl,rfl⟩ : b=0 ∧ d=0 ∧ e=0 := h
    simp [mul,modulus,adjugate,constant,add,scale,step,integerNorm]
  | hept =>
    have zero : e=0 := h
    subst e
    simp [mul,modulus,adjugate,constant,add,scale,step,integerNorm]
    grind only

theorem check_spec (p : Certificate) (closed : Closed (modulus p.chart) p.denominator)
    (h : check p = true) :
    ∃ a : Int, a ≠ 0 ∧
      mul (modulus p.chart) (adjugate p.chart p.denominator) p.denominator = constant a := by
  exact ⟨_,of_decide_eq_true h,cofactor_identity _ _ closed⟩

end Erdos132.CappedSparseRows.DenominatorNorm
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.check_spec
