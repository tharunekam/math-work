import PrimeImage
import HomRows

/-! A prime-order direction bounds the image of the difference of
two agreeing row maps at the sharper scale q/p. -/
namespace Ramsey552.LargePrimeRows
open Lean.Grind PrincipalColors GroupScalar FiniteGroupImages AffineTranslation

theorem witness {q t k p h:Nat} {A:Type u} [IntModule A] (N:Numbering A q)
    (hp:Prime p) (div:p∣q) (nonpower:∀ e,q≠p^e) (le:h≤p)
    (rows:Fin t→Morphism A) (L:Fin t→A) (r s:Fin t→A) (E:Fin t→Fin t→Prop) [DecidableRel E]
    (many:q<2*t) (dense:h*t+q<h*(2*k))
    (degree:∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) :
    Witness (translate (fun i j=>(rows i).fn (L j)) r s) E := by
  obtain ⟨x,period⟩:=PrimeTorsion.cauchy N hp div
  have active:∃ y,(morphism p).fn y≠(0:A):=by
    apply Classical.byContradiction
    intro absent
    have all (y:A):mulNat p y=0:=Classical.byContradiction (fun bad=>absent ⟨y,bad⟩)
    obtain ⟨d,eq⟩:=PrimeGroupSize.power N hp all
    exact nonpower d eq
  have stays (i:Fin t):(morphism p).fn ((rows i).fn x)=0:=by
    change mulNat p ((rows i).fn x)=0
    rw [←HalfHom.respects,period.2.1,(rows i).zero]
  obtain ⟨a,tag,bound,equal⟩:=HalfHom.kernel_colors N (morphism p) active (fun i=>(rows i).fn x) stays
  apply preserve
  apply AdaptiveRows.witness (0:A) (·+·) (·-·) (fun _=>by grind) (fun _ _=>by grind)
    (fun i j=>(rows i).fn (L j)) E tag (by omega) _ degree
  intro i j _ co
  let D:=HalfHom.difference (rows j) (rows i)
  have kill:D.fn x=0:=by
    change (rows j).fn x-(rows i).fn x=0
    rw [equal i j co];grind
  obtain ⟨b,col,cap,matchcol⟩:=PrimeImage.colors N D period kill
  refine ⟨b,fun j=>col (L j),?_,fun u v eq=>matchcol (L u) (L v) eq⟩
  apply Nat.lt_of_not_ge
  intro high
  have h1:=Nat.mul_le_mul_left h high
  have h2:=Nat.mul_le_mul_right b le
  rw [Nat.mul_add] at h1
  omega

#print axioms witness
end Ramsey552.LargePrimeRows
