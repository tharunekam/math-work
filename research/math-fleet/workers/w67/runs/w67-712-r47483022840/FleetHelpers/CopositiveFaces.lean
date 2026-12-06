import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace FleetHelpers.CopositiveFaces
open Finset
variable {I : Type*} [Fintype I]
abbrev Matrix (I : Type*) := I→I→ℝ

def row (M : Matrix I) (x : I→ℝ) (i : I) := ∑ j,M i j*x j
def pair (M : Matrix I) (x y : I→ℝ) := ∑ i,x i*row M y i
def supported (S : Finset I) (x : I→ℝ) := ∀ i∉S,x i=0
def nonnegative (M : Matrix I) (S : Finset I) :=
  ∀ x : I→ℝ,(∀ i,0≤x i)→supported S x→0≤pair M x x

theorem symmetric (M : Matrix I) (sym : ∀ i j,M i j=M j i) (x y : I→ℝ) :
    pair M x y=pair M y x := by
  unfold pair row
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sym j i]
  ring

theorem ray (M : Matrix I) (sym : ∀ i j,M i j=M j i) (x y : I→ℝ) (t : ℝ) :
    pair M (fun i=>x i+t*y i) (fun i=>x i+t*y i)=
      pair M x x+2*t*pair M x y+t^2*pair M y y := by
  have go : pair M (fun i=>x i+t*y i) (fun i=>x i+t*y i)=
      pair M x x+t*pair M x y+t*pair M y x+t^2*pair M y y := by
    unfold pair row
    simp only [mul_sum]
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [go,symmetric M sym y x]
  ring

theorem smaller {M : Matrix I} {S T : Finset I} (sub : T⊆S) (h : nonnegative M S) :
    nonnegative M T := fun x hx xs=>h x hx (fun i hi=>xs i (fun ht=>hi (sub ht)))

theorem empty (M : Matrix I) : nonnegative M ∅ := by
  intro x _ hx
  have h (i : I) : x i=0 := hx i (notMem_empty _)
  simp [pair,h]

private theorem paired_nonneg {M : Matrix I} {S : Finset I} {x y : I→ℝ}
    (xn : ∀ i,0≤x i) (xs : supported S x) (rn : ∀ i∈S,0≤row M y i) :
    0≤pair M x y := by
  apply sum_nonneg
  intro i _
  by_cases hi : i∈S
  · exact mul_nonneg (xn i) (rn i hi)
  · rw [xs i hi,zero_mul]

variable [DecidableEq I]

/-- A nonnegative direction meeting the cone and having nonnegative product
with all of its rows reduces the cone to the faces that delete a positive
coordinate of that direction. -/
theorem positive_direction (M : Matrix I) (sym : ∀ i j,M i j=M j i) (S : Finset I)
    (y : I→ℝ) (yn : ∀ i,0≤y i) (ys : supported S y) (present : ∃ i,0<y i)
    (rn : ∀ i∈S,0≤row M y i)
    (faces : ∀ i,0<y i→nonnegative M (S.erase i)) : nonnegative M S := by
  classical
  intro x xn xs
  let W := univ.filter fun i=>0<y i
  obtain ⟨j,hj⟩ := present
  have nonempty : W.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨i,hi,least⟩ := W.exists_min_image (fun j=>x j/y j) nonempty
  have yi : 0<y i := (mem_filter.mp hi).2
  let t := x i/y i
  have tn : 0≤t := div_nonneg (xn i) yi.le
  let z := fun j=>x j-t*y j
  have zn (j : I) : 0≤z j := by
    by_cases pos : 0<y j
    · have h := least j (mem_filter.mpr ⟨mem_univ _,pos⟩)
      exact sub_nonneg.mpr ((le_div_iff₀ pos).mp h)
    · have eq : y j=0 := le_antisymm (le_of_not_gt pos) (yn j)
      simpa [z,eq] using xn j
  have zi : z i = 0 := by
    change x i - (x i / y i) * y i = 0
    rw [div_mul_cancel₀ _ yi.ne', sub_self]
  have zs : supported S z := by
    intro k hk
    simp [z,xs k hk,ys k hk]
  have sub : supported (S.erase i) z := by
    intro k hk
    by_cases eq : k=i
    · simpa only [eq] using zi
    · exact zs k (fun mem=>hk (mem_erase.mpr ⟨eq,mem⟩))
  have residual := faces i yi z zn sub
  have cross := paired_nonneg zn zs rn
  have own := paired_nonneg yn ys rn
  have recon : (fun j=>z j+t*y j)=x := by funext k; dsimp [z]; ring
  have formula := ray M sym z y t
  rw [recon] at formula
  have one := mul_nonneg tn cross
  have two := mul_nonneg (sq_nonneg t) own
  linarith only [formula,residual,one,two]

end FleetHelpers.CopositiveFaces
