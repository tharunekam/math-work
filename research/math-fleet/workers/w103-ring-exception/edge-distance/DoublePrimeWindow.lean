import LargePrimeWindow

/-! Two nested factorial shifts force two distinct large prime divisors
of every candidate order in the same scheduled band. -/
namespace Ramsey552.DoublePrimeWindow
open FieldWindowCore

theorem uncovered (a b c h K:Nat):
    ∃ k,K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ n q,
      (k+c+1)^2≤n → n<(k+c+3)^2 → (k+1-a)*q≤n → n≤(q+b)^2 →
      q≤k+a+2*c+5 ∧ ∃ p p',h<p ∧ p<p' ∧ Prime p ∧ Prime p' ∧ p∣q ∧ p'∣q := by
  let W:=2*(b+2)+a+2*c+5
  obtain ⟨B,large,eb,first⟩:=LargePrimeWindow.shift W h (K+a+(a+c+2)^2+1)
  obtain ⟨V,_,ev,second⟩:=LargePrimeWindow.shift (B+W) (B+W) 0
  let k:=V+B+2*(b+2)
  have keq:k=V+B+2*(b+2):=rfl
  refine ⟨k,by omega,by omega,by omega,?_⟩
  intro n q lo hi start stop
  obtain ⟨low,upper⟩:=ProjectiveFieldBarrier.field_range (by omega : a≤k) (by omega) lo hi start stop
  let v:=q-(V+B)
  have vp:2≤v:=by dsimp [v];omega
  have vw:v≤W:=by dsimp [v,W];omega
  have eq:V+(B+v)=q:=by dsimp [v];omega
  obtain ⟨p,ph,prime,pd,_⟩:=first v vp vw
  obtain ⟨p',great,prime',pd',ud⟩:=second (B+v) (by omega) (by omega)
  have cap:=Nat.le_of_dvd (by omega : 0<B+v) pd
  rw [eq] at pd' ud
  exact ⟨upper,p,p',ph,by omega,prime,prime',Nat.dvd_trans pd ud,pd'⟩

#print axioms uncovered
end Ramsey552.DoublePrimeWindow
