import ProjectiveFieldBarrier

/-! Every order in a scheduled band has an arbitrarily large prime
factor and at least one further distinct prime factor. -/
namespace Ramsey552.LargePrimeWindow
open FieldWindowCore

private theorem prime_factor (n:Nat) (two:2≤n):∃ p,Prime p ∧ p∣n:=by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases done:∀ d,d∣n→d=1∨d=n
    · exact ⟨n,⟨two,done⟩,Nat.dvd_refl _⟩
    have proper:∃ d,d∣n ∧ d≠1 ∧ d≠n:=by
      apply Classical.byContradiction
      intro none
      apply done
      intro d hd
      by_cases one:d=1
      · exact Or.inl one
      · exact Or.inr (Classical.byContradiction (fun h=>none ⟨d,hd,one,h⟩))
    obtain ⟨d,div,ne1,ne⟩:=proper
    have cap:=Nat.le_of_dvd (by omega : 0<n) div
    have nz:d≠0:=by intro eq;subst d;simp at div;omega
    obtain ⟨p,hp,pd⟩:=ih d (by omega) (by omega)
    exact ⟨p,hp,Nat.dvd_trans pd div⟩

private def fact:Nat→Nat
  | 0=>1
  | n+1=>(n+1)*fact n

private theorem positive (n:Nat):0<fact n:=by
  induction n with
  | zero=>decide
  | succ n ih=>exact Nat.mul_pos (by omega) ih

private theorem divides {n L:Nat} (pos:0<n) (le:n≤L):n∣fact L:=by
  induction L with
  | zero=>omega
  | succ L ih=>
    by_cases eq:n=L+1
    · subst n;exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

/-- Adding this even base to every prescribed offset preserves divisibility by
that offset and gives an additional prime factor greater than h. -/
theorem shift (L h K:Nat):∃ B,K≤B ∧ B%2=0 ∧ ∀ u,2≤u→u≤L→
    ∃ p,h<p ∧ Prime p ∧ p∣B+u ∧ u∣B+u:=by
  let F:=fact (L+h)
  let M:=K+1
  let B:=2*(M*F*F)
  have fp:0<F:=positive _
  have mp:0<M:=by dsimp [M];omega
  have g1:M≤M*F:=by simpa using Nat.mul_le_mul_left M (show 1≤F by omega)
  have g2:M*F≤M*F*F:=by simpa using Nat.mul_le_mul_left (M*F) (show 1≤F by omega)
  have beq:B=2*(M*F*F):=rfl
  have KM:K≤M:=by dsimp [M];omega
  refine ⟨B,by omega,by omega,?_⟩
  intro u two upper
  obtain ⟨w,hw⟩:=divides (by omega : 0<u) (show u≤L+h by omega)
  change F=u*w at hw
  have wp:0<w:=by by_cases z:w=0;simp [z] at hw;omega;omega
  let T:=2*M*w*w
  have tp:0<T:=Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) mp) wp) wp
  have eq:B+u=u*(u*T+1):=by dsimp [B,T];rw [hw];grind
  have ge:=Nat.mul_pos (show 0<u by omega) tp
  obtain ⟨p,prime,pd⟩:=prime_factor (u*T+1) (by omega)
  have big:h<p:=by
    apply Nat.lt_of_not_ge
    intro small
    have pp:=prime.1
    have pf:p∣F:=divides (by omega) (show p≤L+h by omega)
    have key:u*T=F*(2*M*w):=by dsimp [T];rw [hw];grind
    have cut:p∣u*T:=key ▸ Nat.dvd_trans pf (Nat.dvd_mul_right _ _)
    have cut1:p∣1:=by have sub:=Nat.dvd_sub pd cut;simpa using sub
    have:=Nat.eq_one_of_dvd_one cut1
    omega
  rw [eq]
  exact ⟨p,big,prime,Nat.dvd_trans pd (Nat.dvd_mul_left _ _),Nat.dvd_mul_right _ _⟩

theorem uncovered (a b c h K:Nat):
    ∃ k,K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ n q,
      (k+c+1)^2≤n → n<(k+c+3)^2 → (k+1-a)*q≤n → n≤(q+b)^2 →
      q≤k+a+2*c+5 ∧ ∃ p,h<p ∧ Prime p ∧ p∣q ∧ ∀ e,q≠p^e := by
  let U:=2*(b+2)+a+2*c+5+h
  let F:=fact U
  let M:=K+a+(a+c+2)^2+1
  let k:=2*(M*F*F)+2*(b+2)
  have fp:0<F:=positive _
  have mp:0<M:=by dsimp [M];omega
  have g1:M≤M*F:=by simpa using Nat.mul_le_mul_left M (show 1≤F by omega)
  have g2:M*F≤M*F*F:=by simpa using Nat.mul_le_mul_left (M*F) (show 1≤F by omega)
  have lim:K≤M ∧ a+(a+c+2)^2≤M:=by dsimp [M];omega
  have keq:k=2*(M*F*F)+2*(b+2):=rfl
  refine ⟨k,by omega,by omega,by omega,?_⟩
  intro n q lo hi start stop
  obtain ⟨low,upper⟩:=ProjectiveFieldBarrier.field_range (by omega : a≤k) (by omega) lo hi start stop
  let u:=q-2*(M*F*F)
  have hu:2≤u:=by dsimp [u];omega
  have uU:u≤U:=by dsimp [u,U];omega
  obtain ⟨w,hw⟩:=divides (by omega : 0<u) uU
  change F=u*w at hw
  have wp:0<w:=by by_cases z:w=0;simp [z] at hw;omega;omega
  let T:=2*M*w*w
  have tp:0<T:=Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) mp) wp) wp
  have shift:q=2*(M*F*F)+u:=by dsimp [u];omega
  have eq:q=u*(u*T+1):=by rw [shift,hw];dsimp [T];grind
  have ge:=Nat.mul_pos (show 0<u by omega) tp
  obtain ⟨p,prime,pd⟩:=prime_factor (u*T+1) (by omega)
  have big:h<p:=by
    apply Nat.lt_of_not_ge
    intro small
    have pp:=prime.1
    have pf:p∣F:=divides (by omega) (by dsimp [U];omega)
    have key:u*T=F*(2*M*w):=by dsimp [T];rw [hw];grind
    have cut:p∣u*T:=key ▸ Nat.dvd_trans pf (Nat.dvd_mul_right _ _)
    have cut1:p∣1:=by
      have sub:=Nat.dvd_sub pd cut
      simpa using sub
    have:=Nat.eq_one_of_dvd_one cut1
    omega
  refine ⟨upper,p,big,prime,eq ▸ Nat.dvd_trans pd (Nat.dvd_mul_left _ _),?_⟩
  intro e
  rw [eq]
  exact not_prime_power hu tp prime

#print axioms shift
#print axioms uncovered
end Ramsey552.LargePrimeWindow
