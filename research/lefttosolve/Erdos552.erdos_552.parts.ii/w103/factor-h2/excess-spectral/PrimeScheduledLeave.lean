import PrimeOrderObstruction
import Init.Data.Nat.Sqrt.Lemmas

/-! Prime-order symmetry obstructions at arbitrarily high degrees in every
scheduled square band. The forbidden graph includes a transitive-leave requirement. -/
namespace Ramsey552.PrimeScheduledLeave
open EdgePentagons RegularOrders PrimeRelationAutos

def IsPrime (p:Nat):Prop:=2≤p ∧ ∀d:Nat,d∣p→d=1 ∨ d=p

private theorem factor (n:Nat) (h:2≤n):∃p,IsPrime p ∧ p∣n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases prime:∀d:Nat,d∣n→d=1 ∨ d=n
    · exact ⟨n,⟨h,prime⟩,Nat.dvd_refl _⟩
    · obtain ⟨d,fail⟩:=Classical.not_forall.mp prime
      have hd:d∣n:=Classical.byContradiction (fun no=>fail (fun hn=>(no hn).elim))
      have bad:¬(d=1 ∨ d=n):=fun e=>fail (fun _=>e)
      have cap:=Nat.le_of_dvd (by omega : 0<n) hd
      have nz:d≠0:=by rintro rfl;simp at hd;omega
      obtain ⟨p,pp,pd⟩:=ih d (by omega) (by omega)
      exact ⟨p,pp,Nat.dvd_trans pd hd⟩

private def fac:Nat→Nat
  | 0=>1
  | n+1=>(n+1)*fac n

private theorem fac_pos (n:Nat):0<fac n:=by
  induction n with
  | zero=>decide
  | succ n ih=>exact Nat.mul_pos (by omega) ih

private theorem fac_div {d:Nat} (nz:0<d) (n:Nat) (le:d≤n):d∣fac n:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    by_cases eq:d=n+1
    · subst d;exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

theorem arbitrarily_large_prime (N:Nat):∃p,N<p ∧ IsPrime p := by
  obtain ⟨p,pp,div⟩:=factor (fac N+1) (by have h:=fac_pos N;omega)
  refine ⟨p,?_,pp⟩
  apply Classical.byContradiction;intro no
  have h:=fac_div (d:=p) (by have:=pp.1;omega) N (by omega)
  have one:p∣1:=(Nat.dvd_add_iff_right h).mpr div
  have cap:=Nat.le_of_dvd (by decide : 0<1) one
  have large:=pp.1;omega

theorem band (c K:Nat):
    ∃k p:Nat,K≤k ∧ k%2=0 ∧ IsPrime p ∧ (k+c+1)^2≤p ∧ p<(k+c+3)^2 ∧
      ¬∃G:Graph (Fin p),Degree G k ∧ Transitive (LeaveMatrix.Leave G) := by
  obtain ⟨p,large,pp⟩:=arbitrarily_large_prime ((K+c+6)^2)
  have lower:K+c+6≤p.sqrt := by
    by_cases enough:K+c+6≤p.sqrt
    · exact enough
    · have high:=Nat.lt_succ_sqrt p
      have next:=Nat.mul_self_le_mul_self (show p.sqrt.succ≤K+c+6 by omega)
      simp only [Nat.pow_two] at large;omega
  let k:=2*((p.sqrt-c-1)/2)
  have pos:2<k:=by dsimp [k];omega
  have l:k+c+1≤p.sqrt:=by dsimp [k];omega
  have h:p.sqrt+1≤k+c+3:=by dsimp [k];omega
  refine ⟨k,p,by dsimp [k];omega,by dsimp [k];omega,pp,?_,?_,?_⟩
  · exact Nat.pow_two _ ▸ Nat.le_trans (Nat.mul_self_le_mul_self l) (Nat.sqrt_le p)
  · simpa only [Nat.pow_two] using Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt p) (Nat.mul_self_le_mul_self h)
  · rintro ⟨G,reg,tran⟩;have bound:=PrimeOrderObstruction.degree_bound pp.1 pp.2 G reg tran;omega

#print axioms arbitrarily_large_prime
#print axioms band
end Ramsey552.PrimeScheduledLeave
