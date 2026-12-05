import AdaptiveRows
import HalfHom
import AffineTranslation

/-! Arbitrary additive row maps suffice on the scheduled bands. -/
namespace Ramsey552.HomRows
open Lean.Grind PrincipalColors FiniteGroupImages GroupScalar AffineTranslation

theorem partial_scalar {q t k m:Nat} {A:Type u} [IntModule A] (N:Numbering A q)
    (two:2≤q) (mixed:MixedScalar A m) (rows:Fin t→Morphism A) (L:Fin t→A)
    (r s:Fin t→A) (E:Fin t→Fin t→Prop) [DecidableRel E] (many:q<2*t) (dense:2*t+q<4*k)
    (degree:∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) :
    Witness (translate (fun i j=>(rows i).fn (L j)) r s) E := by
  apply preserve
  obtain ⟨active,missing⟩:=mixed
  obtain ⟨x,nz,killed⟩:=HalfHom.kernel_nonzero N (morphism m) missing
  change mulNat m x=0 at killed
  have stays (i:Fin t):(morphism m).fn ((rows i).fn x)=0:=by
    change mulNat m ((rows i).fn x)=0
    rw [←HalfHom.respects,killed,(rows i).zero]
  obtain ⟨a,tag,bound,matchrow⟩:=HalfHom.kernel_colors N (morphism m) active (fun i=>(rows i).fn x) stays
  apply AdaptiveRows.witness (0:A) (·+·) (·-·) (fun _=>by grind) (fun _ _=>by grind)
    (fun i j=>(rows i).fn (L j)) E tag (by omega) _ degree
  intro i j _ co
  let D:=HalfHom.difference (rows j) (rows i)
  have v:D.fn x=0:=by
    change (rows j).fn x-(rows i).fn x=0
    rw [matchrow i j co];grind
  obtain ⟨b,col,cap,equal⟩:=HalfHom.image_colors N two D nz v
  exact ⟨b,fun h=>col (L h),by omega,fun u v eq=>equal (L u) (L v) eq⟩

theorem partial_bound {q t k:Nat} {A:Type u} [IntModule A] (N:Numbering A q) (two:2≤q)
    (nonpower:∀ p,Prime p→∀ d,q≠p^d) (rows:Fin t→Morphism A) (L:Fin t→A)
    (r s:Fin t→A) (E:Fin t→Fin t→Prop) [DecidableRel E] (many:q<2*t) (dense:2*t+q<4*k)
    (degree:∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) :
    Witness (translate (fun i j=>(rows i).fn (L j)) r s) E := by
  obtain ⟨m,mixed⟩:=PrimeGroupSize.mixed N two nonpower
  exact partial_scalar N two mixed rows L r s E many dense degree

/-- No relation between different row maps is assumed. They may be any
endomorphisms of the finite abelian fiber, with arbitrary affine offsets. -/
theorem uncovered (a b c K:Nat):
    ∃ k,K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ (n q t:Nat) (A:Type u) [IntModule A] (_N:Numbering A q),
      (k+c+1)^2≤n → n<(k+c+3)^2 → (k+1-a)*q≤n → n≤(q+b)^2 → k≤t → t≤q →
      ∀ (rows:Fin t→Morphism A) (L:Fin t→A) (r s:Fin t→A) (E:Fin t→Fin t→Prop) [DecidableRel E],
      (∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) →
      Witness (translate (fun i j=>(rows i).fn (L j)) r s) E := by
  let T:=K+a+(a+c+2)^2+3*(a+2*c+5)+1
  obtain ⟨k,large,two,even,none⟩:=ProjectiveFieldBarrier.uncovered a b c T
  dsimp only [T] at large
  refine ⟨k,by omega,two,even,?_⟩
  intro n q t A _ N lo hi start stop kt tq rows L r s E _ degree
  have bound:=ProjectiveFieldBarrier.field_range (by omega : a≤k) (by omega) lo hi start stop
  exact partial_bound N (by omega) (fun p hp d=>none n q lo hi start stop p d hp) rows L r s E
    (by omega) (by omega) degree

#print axioms partial_scalar
#print axioms partial_bound
#print axioms uncovered
end Ramsey552.HomRows
