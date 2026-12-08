import ThreeSpokeSignedRows

namespace Erdos132.ThreeSpokePositive
open Finset Erdos132.PlanarGram Erdos132.ThreeSpokeProfiles Erdos132.ThreeSpokeScreen
open Erdos132.ThreeSpokeQuadratic

def positiveCase (h : Shape) (i j : ℕ) (a : ℤ) : Bool :=
  ratios.all (positivePass ⟨h,decode i,decode j,a⟩)

def positiveRow (h : Shape) (i : ℕ) : Bool :=
  (List.range i).all (fun j=>([1,3]:List ℤ).all (positiveCase h i j))

def PositiveComplete : Prop := ∀h:Shape,∀i:ℕ,i<27→positiveRow h i=true
def Palette (l B t : ℝ) (quadratic : Bool) : Prop :=
  ∀ k : Fin 3, l+B*(offset k).atReal t=embed (preset quadratic k)

theorem actual_signed (b : Bank) (o u v : Plane) (X : Fin 6→Plane)
    (w : Fin 6→Code) (inj : Function.Injective w) (child : Fin 6→Fin 3)
    (surj : Function.Surjective child) (i j : Fin 6) (ij : i≠j)
    (pi : w i=b.i) (pj : w j=b.j) {l B : ℝ} (z : Q3) (ap : 0<b.a)
    (base : Base b.shape o u v (X i) (X j) l B (embed z) b.i b.j b.a)
    (sp : ∀k, Spokes o u v (X k) l B (embed z) (w k))
    (internal : ∀k q,k≠q→child k=child q→sqDist (X k) (X q)=1 ∨ sqDist (X k) (X q)=3)
    (external : ∀k q,child k≠child q→∃s:Fin 3,sqDist (X k) (X q)=l+B*(offset s).atReal (embed z)) :
    signedScreen b z=true := by
  have jump (k q : Fin 6) (n : child k≠child q) : crossAny b z (w k) (w q)=true := by
    obtain ⟨s,eq⟩ := external k q n
    exact List.any_eq_true.mpr ⟨s,by simp,cross_true ap base (sp k) (sp q) eq⟩
  have nec := six_necessary w inj child surj i j ij
    (fun p=>signedHit b z p=true)
    (fun p q=>(signedInner b z p q || crossAny b z p q)=true)
    (fun p q=>crossAny b z p q=true) (fun k=>hit_true ap base (sp k)) (by
      intro k q ne
      apply Bool.or_eq_true.mpr
      by_cases h : child k=child q
      · exact Or.inl (inner_true base (sp k) (sp q) (internal k q ne h))
      · exact Or.inr (jump k q h)) jump
  rw [pi,pj] at nec
  exact weak_true _ _ _ nec

theorem two_palettes (done : Complete) (posDone : PositiveComplete)
    (h : Shape) (o u v : Plane) (X : Fin 6→Plane)
    (xi : Function.Injective X) (w : Fin 6→Code) (child : Fin 6→Fin 3)
    (surj : Function.Surjective child) {l B t : ℝ} (bp : 0<B) (tp : 1<t)
    (sh : ShapeAt h o u v) (sp : ∀k, Spokes o u v (X k) l B t (w k))
    (internal : ∀k q,k≠q→child k=child q→sqDist (X k) (X q)=1 ∨ sqDist (X k) (X q)=3)
    (external : ∀k q,child k≠child q→∃s:Fin 3,sqDist (X k) (X q)=l+B*(offset s).atReal t) :
    Palette l B t false ∨ Palette l B t true := by
  classical
  have inj : Function.Injective w := fun i j eq => xi (code_injective sh (sp i) (eq.symm ▸ sp j))
  obtain ⟨i,j,a,ha,ij,lt,base,real⟩ :=
    physical_bank_sorted h o u v X xi w child surj bp sh sp internal external
  obtain ⟨z,hz,zt⟩ := selected_of_allowed (realize_sorted done h o u v (X i) (X j) lt ha base real tp)
  subst t
  let b : Bank := ⟨h,w i,w j,a⟩
  have ap : 0<a := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> decide
  have eq : signedScreen b z=true :=
    actual_signed b o u v X w inj child surj i j ij rfl rfl z ap base sp internal external
  have raw := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (posDone h (index (w i)) (index_lt _)) (index (w j)) (List.mem_range.mpr lt)) a ha) z hz
  have tested : positivePass b z=true := by simpa [positiveCase,b,decode_index] using raw
  have good : geZero (neg (Eij b z))=false := by
    apply Bool.eq_false_iff.mpr
    intro test
    have bad := (geZero_iff _).mp test
    rw [embed_neg,neg_nonneg] at bad
    exact (not_le_of_gt (denominator_pos ap base)) bad
  have either : presetPass b z false=true ∨ presetPass b z true=true := by
    simpa [positivePass,good,eq,Bool.or_eq_true] using tested
  have extract (tag : Bool) (yes : presetPass b z tag=true) : Palette l B (embed z) tag := by
    intro k
    exact (level_iff ap base k (preset tag k)).mp (List.all_eq_true.mp yes k (by simp))
  exact either.imp (extract false) (extract true)

#print axioms actual_signed
#print axioms two_palettes
end Erdos132.ThreeSpokePositive
