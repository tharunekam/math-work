import EvenDiameterTwelve
import DiameterSeparation

namespace Erdos132.EvenDiameterTwelve

open Erdos132.CircleChordProgressions renaming sq → chordNormSq, sq_pos → chordNormSq_pos
open Erdos132.DiameterFrame (cyclic Endpoint det sq_swap no_same_arc)

def area (a b c : ℂ) := det (b-a) (c-a)

/-- Across the diagonals of a strictly cyclically ordered quadrilateral,
if c is weakly closer to a than b, then d is strictly closer to a. -/
theorem closer_four {a b c d : ℂ} (ab : a≠b)
    (abc : 0<area a b c) (abd : 0<area a b d)
    (acd : 0<area a c d) (bcd : 0<area b c d)
    (closer : chordNormSq (c-a)≤chordNormSq (c-b)) : chordNormSq (d-a)<chordNormSq (d-b) := by
  let F:=fun z : ℂ=>chordNormSq (z-a)-chordNormSq (z-b)
  have identity : area b c d*F a+area a b d*F c=area a c d*F b+area a b c*F d := by
    simp only [F,area,det,chordNormSq,Complex.sub_re,Complex.sub_im]
    ring
  have fa : F a<0 := by
    have positive:=chordNormSq_pos (sub_ne_zero.mpr ab)
    simpa [F,chordNormSq] using neg_lt_zero.mpr positive
  have fb : 0<F b := by
    have positive:=chordNormSq_pos (sub_ne_zero.mpr ab.symm)
    simpa [F,chordNormSq] using positive
  have fc : F c≤0 := sub_nonpos.mpr closer
  by_contra! bad
  have fd : 0≤F d := sub_nonneg.mpr bad
  exact (ne_of_lt (lt_trans (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg bcd fa)
    (mul_nonpos_of_nonneg_of_nonpos abd.le fc))
    (add_pos_of_pos_of_nonneg (mul_pos acd fb) (mul_nonneg abc.le fd)))) identity

def move (i : Site) (r : Nat) : Site := ⟨(i.val+r)%12,Nat.mod_lt _ (by decide)⟩

private theorem order_step : ∀i : Site,∀s : Fin 4,
    let a:=move i (s.val+1); let b:=move i (s.val+2); let c:=move b 6
    a≠b ∧ cyclic a b c ∧ cyclic a b i ∧ cyclic a c i ∧ cyclic b c i := by
  unfold cyclic
  decide

private theorem forward_distinct : ∀i : Site,∀s : Fin 5,move i (s.val+1)≠i := by decide

theorem matching_step (p : Site → ℂ) (inj : Function.Injective p) (D : ℝ)
    (bound : ∀i j,chordNormSq (p i-p j)≤D)
    (turn : ∀a b c,cyclic a b c → 0<det (p b-p a) (p c-p a))
    (oppositeD : ∀i,chordNormSq (p (move i 6)-p i)=D) (i : Site) (s : Fin 4) :
    chordNormSq (p (move i (s.val+1))-p i)<chordNormSq (p (move i (s.val+2))-p i) := by
  let a:=move i (s.val+1)
  let b:=move i (s.val+2)
  let c:=move b 6
  obtain ⟨ne,abc,abi,aci,bci⟩:=order_step i s
  have far : chordNormSq (p c-p a)≤chordNormSq (p c-p b) := (bound c a).trans_eq (oppositeD b).symm
  have strict:=closer_four (inj.ne ne) (turn a b c abc) (turn a b i abi)
    (turn a c i aci) (turn b c i bci) far
  exact (sq_swap _ _).trans_lt (strict.trans_eq (sq_swap _ _))

private theorem ranks : ∀a b c d e : Fin 5,a<b → b<c → c<d → d<e → e=4 := by decide

/-- A diameter-perfect matching on twelve cyclically enumerated sites forces
at least six squared distances. The upper comparator v 4 is realized by a
matching edge and is therefore the largest of the five ordered palette values. -/
theorem no_five_matching (p : Site → ℂ) (inj : Function.Injective p)
    (v : Fin 5 → ℝ) (sorted : StrictMono v)
    (bound : ∀i j,chordNormSq (p i-p j)≤v 4)
    (turn : ∀a b c,cyclic a b c → 0<det (p b-p a) (p c-p a))
    (oppositeD : ∀i,chordNormSq (p (move i 6)-p i)=v 4)
    (palette : ∀i j,i≠j → ∃c,chordNormSq (p i-p j)=v c) : False := by
  have chain:=matching_step p inj (v 4) bound turn oppositeD
  have last (i : Site) : chordNormSq (p (move i 5)-p i)=v 4 := by
    have available (j : Fin 5) : ∃c,chordNormSq (p (move i (j.val+1))-p i)=v c :=
      palette _ _ (forward_distinct i j)
    choose rank seen using available
    have rise (j : Fin 4) : rank j.castSucc < rank j.succ := by
      apply sorted.lt_iff_lt.mp
      rw [←seen j.castSucc,←seen j.succ]
      exact chain i j
    have atEnd : rank 4=4 := ranks (rank 0) (rank 1) (rank 2) (rank 3) (rank 4)
      (rise 0) (rise 1) (rise 2) (rise 3)
    exact (seen 4).trans (congrArg v atEnd)
  apply no_same_arc p inj (v 4) bound (fun a b c h _ _ _=>turn a b c h)
    (a:=0) (b:=5) (c:=6) (d:=11) (by decide) (by decide) (by decide) (by decide) (by decide)
    (last 0) (last 6) <;> unfold cyclic <;> decide

end Erdos132.EvenDiameterTwelve
#print axioms Erdos132.EvenDiameterTwelve.closer_four
#print axioms Erdos132.EvenDiameterTwelve.matching_step
#print axioms Erdos132.EvenDiameterTwelve.no_five_matching
