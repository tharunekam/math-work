import Std

/-! Finite idempotent trace by rank-one elimination. No diagonalization is used. -/
namespace Ramsey552.PivotTrace
open Lean.Grind

variable {F I : Type} [CommRing F]

def total : List I → (I→F) → F
  | [],_ => 0
  | i::t,f => f i + total t f

theorem congr (t : List I) {f g : I→F} (h : ∀i,f i=g i) : total t f=total t g :=
  congrArg (total t) (funext h)

theorem zeros (t : List I) : total t (fun _ =>(0:F))=0 := by
  induction t with
  | nil => rfl
  | cons x t ih => simp only [total,ih];grind +ring

theorem linear (t : List I) (a b c d : F) (f g h z : I→F) :
    total t (fun i=>a*f i+b*g i+c*h i+d*z i)=
    a*total t f+b*total t g+c*total t h+d*total t z := by
  induction t with
  | nil => simp only [total];grind +ring
  | cons x t ih => simp only [total,ih];grind +ring

theorem add (t : List I) (f g : I→F) :
    total t (fun i=>f i+g i)=total t f+total t g := by
  induction t with
  | nil => simp only [total];grind +ring
  | cons x t ih => simp only [total,ih];grind +ring

theorem scale (t : List I) (a : F) (f : I→F) :
    total t (fun i=>a*f i)=a*total t f := by
  induction t with
  | nil => simp only [total];grind +ring
  | cons x t ih => simp only [total,ih];grind +ring

abbrev Matrix (I F : Type) := I→I→F
def mul (t : List I) (A B : Matrix I F) (i j : I) : F := total t (fun u=>A i u*B u j)
def trace (t : List I) (A : Matrix I F) : F := total t (fun u=>A u u)

theorem integral [DecidableEq I] (unit : ∀x:F,x≠0→∃y,x*y=1) (t : List I)
    (cover : ∀ i,i∈t) (E : Matrix I F) (idem : ∀i j,mul t E E i j=E i j) :
    ∃m:Nat,trace t E=(OfNat.ofNat m : F) := by
  classical
  let rec peel (s : List I) (B : Matrix I F) (id : ∀i j,mul t B B i j=B i j)
      (support : ∀i,i∉s→∀j,B i j=0) : ∃m:Nat,trace t B=(OfNat.ofNat m : F) := by
    by_cases no : ∀i,B i i=0
    · refine ⟨0,?_⟩
      change total t (fun i=>B i i)=_
      rw [congr t no,zeros]
    · obtain ⟨i,di⟩:=Classical.not_forall.mp no
      obtain ⟨w,inv⟩:=unit _ di
      have member : i∈s := by
        apply Classical.byContradiction;intro hi;exact di (support i hi i)
      let C : Matrix I F := fun j k=>B j k - B j i*w*B i k
      have eq (j k : I) : mul t C C j k=C j k := by
        let f := fun u=>B j u*B u k
        let g := fun u=>B i u*B u k
        let h := fun u=>B j u*B u i
        let z := fun u=>B i u*B u i
        have exp (u : I) : C j u*C u k=
            1*f u+(-(B j i*w))*g u+(-(w*B i k))*h u+(B j i*w*w*B i k)*z u := by
          dsimp [C,f,g,h,z];grind +ring
        unfold mul
        rw [congr t exp,linear]
        change 1*mul t B B j k+ _*mul t B B i k+ _*mul t B B j i+ _*mul t B B i i = _
        rw [id,id,id,id]
        dsimp [C]
        grind +ring
      have support' (j : I) (absent : j∉s.erase i) (k : I) : C j k=0 := by
        by_cases ji:j=i
        · subst j;dsimp [C];grind +ring
        · have outside : j∉s := fun inside=>absent ((List.mem_erase_of_ne ji).mpr inside)
          dsimp [C];rw [support j outside k,support j outside i];grind +ring
      obtain ⟨m,hm⟩ := peel (s.erase i) C eq support'
      have exp (u : I) : C u u=1*B u u+(-w)*(B i u*B u i)+0*(0:F)+0*0 := by
        dsimp [C];grind +ring
      unfold trace at hm ⊢
      rw [congr t exp,linear] at hm
      change 1*total t (fun u=>B u u)+(-w)*mul t B B i i+_+_=(OfNat.ofNat m : F) at hm
      rw [id] at hm
      refine ⟨m+1,?_⟩
      rw [Semiring.ofNat_succ]
      grind +ring
    termination_by s.length
    decreasing_by simpa [List.length_erase_of_mem member] using (show s.length-1<s.length by
      have pos := List.length_pos_of_mem member;omega)
  exact peel t E idem (fun i absent=>(absent (cover i)).elim)

#print axioms integral
end Ramsey552.PivotTrace
