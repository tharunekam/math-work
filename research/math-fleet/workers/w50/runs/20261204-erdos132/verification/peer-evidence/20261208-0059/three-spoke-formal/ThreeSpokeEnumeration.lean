import ThreeSpokeProgram

namespace Erdos132.ThreeSpokeScreen
open Erdos132.ThreeSpokeProfiles Erdos132.ThreeSpokePolynomial Erdos132.PlanarGram

def casePass (h : Shape) (i j : ℕ) (a : ℤ) : Bool :=
  let b : Bank := ⟨h,decode i,decode j,a⟩
  blank b.den || bankPass b

def rowPass (h : Shape) (i : ℕ) : Bool :=
  (List.range i).all (fun j=> ([1,3]:List ℤ).all (casePass h i j))

def Complete : Prop := ∀h:Shape,∀i:ℕ,i<27→rowPass h i=true

theorem blank_zero (p : E) {t : ℝ} (h : blank p=true) : p.atReal t=0 := by
  have eq : strip (compile p)=[] := List.isEmpty_iff.mp h
  have v := value_strip t (compile p)
  rw [eq] at v
  exact (value_compile t p).symm.trans v.symm

theorem realize_sorted (done : Complete) (h : Shape) (o b c x y : Plane)
    {l B t : ℝ} {i j : Code} (lt : index j<index i) {a : ℤ} (ha : a∈([1,3]:List ℤ))
    (data : Base h o b c x y l B t i j a) (real : RealBank h i j a t) (tp : 1<t) :
    allowed t := by
  let bank : Bank := ⟨h,i,j,a⟩
  have hrow := done h (index i) (index_lt i)
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hrow (index j) (List.mem_range.mpr lt)) a ha
  have good : (blank bank.den || bankPass bank) = true := by
    simpa only [casePass,decode_index,bank] using hc
  rcases Bool.or_eq_true.mp good with zero|pass
  · have z := blank_zero (t:=t) bank.den zero
    have p := data.scale
    change (sep h i j).atReal t=0 at z
    rw [z,mul_zero,Int.cast_mul] at p
    have ap : (0:ℝ)<a := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl <;> norm_num
    have dp : (0:ℝ)<h.D := by exact_mod_cast det_pos h
    exact False.elim ((mul_pos ap dp).ne' p.symm)
  · exact bankPass_sound bank tp real pass

theorem physical_ratios (done : Complete) (h : Shape) (o b c : Plane) (x : Fin 6→Plane)
    (xi : Function.Injective x) (w : Fin 6→Code) (child : Fin 6→Fin 3)
    (surj : Function.Surjective child) {l B t : ℝ} (pos : 0<B) (tp : 1<t)
    (sh : ShapeAt h o b c) (sp : ∀k, Spokes o b c (x k) l B t (w k))
    (internal : ∀k u,k≠u→child k=child u→sqDist (x k) (x u)=1 ∨ sqDist (x k) (x u)=3)
    (external : ∀k u,child k≠child u→∃z:Fin 3,sqDist (x k) (x u)=l+B*(offset z).atReal t) :
    t=2 ∨ t=3 ∨ t=3/2 ∨ t=4 ∨ t=3+Real.sqrt 3 ∨ t=3-Real.sqrt 3 := by
  obtain ⟨i,j,a,ha,_,lt,base,real⟩ :=
    physical_bank_sorted h o b c x xi w child surj pos sh sp internal external
  exact explicit_ratios (realize_sorted done h o b c (x i) (x j) lt ha base real tp)

#print axioms physical_ratios
#print axioms realize_sorted
end Erdos132.ThreeSpokeScreen
