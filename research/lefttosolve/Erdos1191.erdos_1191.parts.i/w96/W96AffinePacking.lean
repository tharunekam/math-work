import FormalConjecturesUtil
import Mathlib.Tactic.LinearCombination

/-! Distinct affine graphs on a grid supply disjoint positive-difference
labels after the grid points are injected into an integer Sidon set. -/

namespace W96AffinePacking

/-- Two distinct columns determine the affine function. -/
theorem coefficients_of_two_columns {K : Type*} [Field K] {x y a b c d : K}
    (hxy : x ≠ y) (hx : a*x + b = c*x + d) (hy : a*y + b = c*y + d) :
    a = c ∧ b = d := by
  have hz : (a-c)*(x-y) = 0 := by linear_combination hx - hy
  have hac := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hxy)
  have h := sub_eq_zero.mp hac
  subst c
  exact ⟨rfl, add_left_cancel hx⟩

/-- An oriented positive gap between two marks on one affine graph determines
its graph, even when the real ordering of the marks scrambles the columns. -/
theorem coefficients_of_shared_gap {K : Type*} [Field K]
    (A : Finset ℕ) (hA : IsSidon (A : Set ℕ))
    (place : K × K → ℕ) (hinj : Function.Injective place)
    {a b c d x y u v : K}
    (hx : place (x, a*x+b) ∈ A) (hy : place (y, a*y+b) ∈ A)
    (hu : place (u, c*u+d) ∈ A) (hv : place (v, c*v+d) ∈ A)
    (hxy : place (x,a*x+b) < place (y,a*y+b))
    (huv : place (u,c*u+d) < place (v,c*v+d))
    (hgap : place (y,a*y+b) - place (x,a*x+b) =
      place (v,c*v+d) - place (u,c*u+d)) : a = c ∧ b = d := by
  obtain ⟨hhi, hlo⟩ := Finset.IsSidon.eq_of_tsub hA hy hx hv hu hxy huv hgap
  have ep := hinj hlo
  have eq := hinj hhi
  have xu : x = u := congrArg Prod.fst ep
  have yv : y = v := congrArg Prod.fst eq
  subst u
  subst v
  apply coefficients_of_two_columns (x := x) (y := y)
  · rintro rfl
    exact (lt_irrefl _ hxy)
  · exact congrArg Prod.snd ep
  · exact congrArg Prod.snd eq

/-- The integer marks on one affine graph restricted to the selected columns. -/
def ruler {K : Type*} [Field K] (columns : Finset K) (place : K × K → ℕ)
    (line : K × K) : Finset ℕ :=
  columns.image (fun x => place (x,line.1*x+line.2))

def positiveGaps (B : Finset ℕ) : Set ℕ :=
  {d | ∃ l ∈ B, ∃ h ∈ B, l < h ∧ h - l = d}

/-- If the labelled grid lies in a Sidon set, every line has one distinct
mark per column and different lines consume disjoint sets of positive gaps. -/
theorem grid_packing {K : Type*} [Field K] (columns : Finset K)
    (place : K × K → ℕ) (hinj : Function.Injective place)
    (A : Finset ℕ) (hA : IsSidon (A : Set ℕ))
    (hgrid : ∀ x ∈ columns, ∀ y, place (x,y) ∈ A) :
    (∀ line, (ruler columns place line).card = columns.card) ∧
      ∀ i j : K × K, i ≠ j →
        Disjoint (positiveGaps (ruler columns place i)) (positiveGaps (ruler columns place j)) := by
  classical
  constructor
  · intro line
    unfold ruler
    apply Finset.card_image_of_injective
    intro x y h
    exact congrArg Prod.fst (hinj h)
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro d ⟨l,hl,h,hh,hlt,hg⟩ ⟨l',hl',h',hh',hlt',hg'⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hl'
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hh'
    obtain ⟨h1,h2⟩ := coefficients_of_shared_gap A hA place hinj
      (hgrid x hx _) (hgrid y hy _) (hgrid u hu _) (hgrid v hv _) hlt hlt' (hg.trans hg'.symm)
    exact hij (Prod.ext h1 h2)

end W96AffinePacking
