import NineCycleGeometry
import Mathlib.Tactic.Abel

namespace Erdos132.NineCyclePalette
open OddDiameterChords NineCycleGeometry

private theorem sq_symm (a b : Point) : sq a b=sq b a := by
  simp only [sq,q,Prod.fst_sub,Prod.snd_sub]
  ring

def quint (i : Fin 9) (j : Fin 5) : Fin 9 :=
  shift i ([0,1,2,5,6].getD j.val 0)

private theorem quint_injective : ∀ i : Fin 9, ∀ j k : Fin 5, quint i j = quint i k → j=k := by
  decide +kernel

private theorem quint_pair : ∀ i : Fin 9, ∀ j k : Fin 5, j≠k →
    (quint i k=shift (quint i j) 2 ∨ quint i k=shift (quint i j) 7) →
    (quint i j=i ∧ quint i k=shift i 2) ∨ (quint i k=i ∧ quint i j=shift i 2) := by
  decide +kernel

/-- A five-set through each two-step edge meets the two-step cycle only there. -/
theorem equal_two_steps (p : Fin 9 → Point) (R S : ℝ)
    (edge : ∀ a b, neighbour a b → sq (p b) (p a)=R)
    (cross : ∀ a b x y, legal a b x y →
      orient (p a) (p b) (p x)*orient (p a) (p b) (p y)<0)
    (smallest : ∀ a b : Fin 9, a≠b → S≤sq (p a) (p b))
    (uses : ∀ f : Fin 5 → Fin 9, Function.Injective f →
      ∃ j k : Fin 5, j≠k ∧ sq (p (f j)) (p (f k))=S)
    (i : Fin 9) : sq (p i) (p (shift i 2))=S := by
  obtain ⟨a,b,ab,hit⟩ := uses (quint i) (fun _ _ h => quint_injective i _ _ h)
  have ne : quint i a≠quint i b := fun eq => ab (quint_injective i _ _ eq)
  have gap := physical_minimum_gap p R edge cross _ _ ne
    (fun x y xy => by rw [hit]; exact smallest x y xy)
  rcases quint_pair i a b ab gap with ⟨l,r⟩ | ⟨l,r⟩
  · simpa only [l,r] using hit
  · rw [r,l,sq_symm] at hit
    exact hit

private theorem telescope (a b c : Point) : (b-a)+(c-b)=c-a := by abel

private theorem shift_edges : ∀ a : Fin 9, neighbour a (shift a 1) ∧
    neighbour (shift a 1) (shift a 2) ∧ neighbour (shift a 2) (shift a 3) ∧
    neighbour (shift a 3) (shift a 4) ∧ shift (shift a 1) 2=shift a 3 ∧
    shift (shift a 2) 2=shift a 4 ∧ a≠shift a 3 ∧ shift a 1≠shift a 4 := by
  decide +kernel

theorem longer (p : Fin 9 → Point) (R S : ℝ) (positive : 0<S)
    (edge : ∀ a b, neighbour a b → sq (p b) (p a)=R)
    (two : ∀ a : Fin 9, sq (p a) (p (shift a 2))=S)
    (cap : ∀ a b : Fin 9, a≠b → sq (p a) (p b)≤R) (a : Fin 9) :
    R^2*sq (p a) (p (shift a 3))=(S-R)^2*R ∧
    R^2*sq (p a) (p (shift a 4))=(S-2*R)^2*S := by
  obtain ⟨ab,bc,cd,de,bd,ce,ad,be⟩ := shift_edges a
  let v := fun j : Nat => p (shift a j)
  let u := v 1-p a
  let w := v 2-v 1
  let x := v 3-v 2
  let y := v 4-v 3
  have s2 : q (u+w)=S := by
    change q ((v 1-p a)+(v 2-v 1))=S
    rw [telescope]
    exact (sq_symm _ _).trans (two a)
  have s3 : q (w+x)=S := by
    change q ((v 2-v 1)+(v 3-v 2))=S
    rw [telescope]
    have h := two (shift a 1)
    rw [bd] at h
    exact (sq_symm _ _).trans h
  have s4 : q (x+y)=S := by
    change q ((v 3-v 2)+(v 4-v 3))=S
    rw [telescope]
    have h := two (shift a 2)
    rw [ce] at h
    exact (sq_symm _ _).trans h
  have h13 : u+w+x=v 3-p a := by dsimp [u,w,x]; rw [telescope,telescope]
  have h24 : w+x+y=v 4-v 1 := by dsimp [w,x,y]; rw [telescope,telescope]
  have h14 : u+w+x+y=v 4-p a := by rw [h13]; dsimp [y]; rw [telescope]
  have e13 : q (u+w+x)≤R := by
    rw [h13]; exact (sq_symm _ _).le.trans (cap _ _ ad)
  have e24 : q (w+x+y)≤R := by
    rw [h24]; exact (sq_symm _ _).le.trans (cap _ _ be)
  obtain ⟨three,four⟩ := three_four u w x y R S positive
    (edge _ _ ab) (edge _ _ bc) (edge _ _ cd) (edge _ _ de) s2 s3 s4 e13 e24
  rw [h13,show q (v 3-p a)=sq (p a) (v 3) from sq_symm _ _] at three
  rw [h14,show q (v 4-p a)=sq (p a) (v 4) from sq_symm _ _] at four
  exact ⟨three,four⟩

def Values (R S z : ℝ) : Prop :=
  z=R ∨ z=S ∨ z=(S-R)^2*R/R^2 ∨ z=(S-2*R)^2*S/R^2

private theorem short_gap : ∀ i j : Fin 9, i≠j →
  (j=shift i 1 ∨ j=shift i 2 ∨ j=shift i 3 ∨ j=shift i 4) ∨
  (i=shift j 1 ∨ i=shift j 2 ∨ i=shift j 3 ∨ i=shift j 4) := by decide +kernel

theorem four_values (p : Fin 9 → Point) (R S : ℝ) (rpos : 0<R) (spos : 0<S)
    (edge : ∀ a b, neighbour a b → sq (p b) (p a)=R)
    (two : ∀ a : Fin 9, sq (p a) (p (shift a 2))=S)
    (cap : ∀ a b : Fin 9, a≠b → sq (p a) (p b)≤R) (i j : Fin 9) (ij : i≠j) :
    Values R S (sq (p i) (p j)) := by
  have forward (a b : Fin 9) (h : b=shift a 1 ∨ b=shift a 2 ∨ b=shift a 3 ∨ b=shift a 4) :
      Values R S (sq (p a) (p b)) := by
    have rh := longer p R S spos edge two cap a
    have nr : R^2≠0 := pow_ne_zero _ (ne_of_gt rpos)
    rcases h with eq|eq|eq|eq <;> subst b
    · exact Or.inl ((sq_symm _ _).trans (edge _ _ (shift_edges a).1))
    · exact Or.inr (Or.inl (two a))
    · exact Or.inr (Or.inr (Or.inl ((eq_div_iff nr).2 (by simpa only [mul_comm] using rh.1))))
    · exact Or.inr (Or.inr (Or.inr ((eq_div_iff nr).2 (by simpa only [mul_comm] using rh.2))))
  rcases short_gap i j ij with h|h
  · exact forward i j h
  · rw [sq_symm]
    exact forward j i h

end Erdos132.NineCyclePalette
#print axioms Erdos132.NineCyclePalette.equal_two_steps
#print axioms Erdos132.NineCyclePalette.longer
#print axioms Erdos132.NineCyclePalette.four_values
