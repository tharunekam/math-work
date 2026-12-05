import PivotTrace

/-! The two idempotents cut out by a square root of the cubic constant. -/
namespace Ramsey552.CubicProjectors
open Lean.Grind PivotTrace
variable {F I : Type} [CommRing F]

theorem exchanges (s t : List I) (f : I→I→F) :
    total s (fun i=>total t (f i))=total t (fun j=>total s (fun i=>f i j)) := by
  induction s with
  | nil => simp only [total,zeros]
  | cons x s ih =>
    simp only [total]
    rw [add,ih]

private theorem assoc (t : List I) (A B C : Matrix I F) (i j : I) :
    mul t (mul t A B) C i j=mul t A (mul t B C) i j := by
  have left (u : I) : mul t A B i u*C u j=total t (fun v=>A i v*B v u*C u j) := by
    unfold mul
    rw [congr t (fun v=>show A i v*B v u*C u j=C u j*(A i v*B v u) by grind +ring),scale]
    grind +ring
  have right (v : I) : A i v*mul t B C v j=total t (fun u=>A i v*B v u*C u j) := by
    unfold mul
    rw [congr t (fun u=>show A i v*B v u*C u j=A i v*(B v u*C u j) by grind +ring),scale]
  change total t (fun u=>mul t A B i u*C u j)=total t (fun v=>A i v*mul t B C v j)
  rw [congr t left,congr t right,exchanges]

/-- A matrix satisfying M³=r² M has a trace equal to r times a difference of natural numbers. -/
theorem signed [DecidableEq I] (unit : ∀x:F,x≠0→∃y,x*y=1) (t : List I)
    (cover : ∀ i,i∈t) (A : Matrix I F) (r w : F) (invert : (2*(r*r))*w=1)
    (cubic : ∀i j,mul t A (mul t A A) i j=r*r*A i j) :
    ∃ a b : Nat,trace t A = r*((OfNat.ofNat a : F)-OfNat.ofNat b) := by
  let B:=mul t A A
  have ba (i j : I) : mul t B A i j=r*r*A i j := (assoc t A A A i j).trans (cubic i j)
  have square (i j : I) : mul t B B i j=r*r*B i j := by
    rw [show mul t B B i j=mul t A (mul t A B) i j from assoc t A A B i j]
    change total t (fun u=>A i u*mul t A B u j)=r*r*B i j
    have ex (u : I) : A i u*mul t A B u j=(r*r)*(A i u*A u j) := by
      rw [cubic];grind +ring
    rw [congr t ex,scale]
    rfl
  have id (x : F) (xx : x*x=r*r) :
      ∃m:Nat,w*trace t B+w*x*trace t A=(OfNat.ofNat m : F) := by
    let P : Matrix I F := fun i j=>w*(B i j+x*A i j)
    have idem (i j : I) : mul t P P i j=P i j := by
      have ex (u : I) : P i u*P u j=(w*w)*(B i u*B u j)+(w*w*x)*(B i u*A u j)+
        (w*w*x)*(A i u*B u j)+(w*w*x*x)*(A i u*A u j) := by dsimp [P];grind +ring
      unfold mul
      rw [congr t ex,linear]
      change (w*w)*mul t B B i j+(w*w*x)*mul t B A i j+
        (w*w*x)*mul t A B i j+(w*w*x*x)*B i j=P i j
      rw [square,ba,cubic]
      dsimp only [P]
      grind +ring
    obtain ⟨m,hm⟩:=integral unit t cover P idem
    refine ⟨m,?_⟩
    have ex (i : I) : P i i= w*B i i+(w*x)*A i i+0*(0:F)+0*0 := by dsimp [P];grind +ring
    unfold trace at hm ⊢
    rw [congr t ex,linear] at hm
    grind +ring
  obtain ⟨a,pa⟩:=id r rfl
  obtain ⟨b,pb⟩:=id (-r) (by grind +ring)
  refine ⟨a,b,?_⟩
  rw [←pa,←pb]
  grind +ring

#print axioms signed
end Ramsey552.CubicProjectors
