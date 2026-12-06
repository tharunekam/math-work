import W51SponsorGapRigidity
import Ruliology.CellularAutomata.Rule30GapRepetitions

/-! A quantitative version of the causal two-block obstruction. The
finite left row enters only through the kit's repeat-before-edge theorem. -/
namespace W51.SponsorGapDeadline

open Ruliology.CellularAutomata
open Rule30GateTrapWords (Reads)
open Rule30GapRepetitions (BlockEq kicks repeat_before_edge)
open Rule30PeriodTwoSideways (u Psi Psi_free Psi_inX)
open Rule30ZeroBoundary (InX)
open W51.SponsorGapRigidity (pulse slot switch_word)

def Prefix (v a : Nat → Bool) (S N : Nat) := ∀ j, j<18*N → v (S+j)=pulse a j

theorem no_switch_before (R a : Nat → Bool) (S N k : Nat) (fits : Prefix (u R) a S N)
    (lo : 1≤k) (hi : k+1<N) (on : a k=true) : a (k+1)=true := by
  cases val : a (k+1) with
  | true => rfl
  | false =>
    exfalso
    apply W51.CausalW51Word5535535.forbidden R (S+(18*k-5)) (by omega)
    intro i small
    change i<32 at small
    rw [Nat.add_assoc,fits _ (by omega)]
    exact switch_word a k lo on val i small

private theorem split_prefix (a : Nat → Bool) (N : Nat) (pos : 1≤N)
    (mon : ∀ j, 1≤j → j+1<N → a j=true → a (j+1)=true) :
    ∃ k, 1≤k ∧ k≤N ∧ (∀ j, 1≤j → j<k → a j=false) ∧ (∀ j, k≤j → j<N → a j=true) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases zero : n=0
    · subst n
      exact ⟨1,by decide,by decide,fun j h l => by omega,fun j h l => by omega⟩
    obtain ⟨k,hk,ke,off,on⟩ := ih (by omega) (fun j h l => mon j h (by omega))
    cases val : a n with
    | true =>
      refine ⟨k,hk,by omega,off,fun j start stop => ?_⟩
      by_cases endAt : j=n
      · simpa only [endAt] using val
      · exact on j start (by omega)
    | false =>
      have finish : k=n := by
        by_contra ne
        have one := mon (n-1) (by omega) (by omega) (on (n-1) (by omega) (by omega))
        rw [show n-1+1=n by omega,val] at one
        contradiction
      refine ⟨n+1,by omega,by omega,fun j start stop => ?_,fun j h l => by omega⟩
      by_cases endAt : j=n
      · simpa only [endAt] using val
      · exact off j start (by omega)

theorem piece_bound (v a : Nat → Bool) (S N M p q : Nat) (b : Bool)
    (fits : Prefix v a S N) (ordered : p≤q) (last : q≤N)
    (constant : ∀ j, p≤j → j<q → a j=b)
    (bound : ∀ s t w, S≤s → t+w≤S+18*N → s<t → BlockEq v s t w → 2*w+1<M+2*t) :
    36*(q-p)≤M+2*S+36*p+70 := by
  by_cases short : q≤p+1
  · omega
  let w := 18*(q-p-1)
  have rep : BlockEq v (S+18*p) (S+18*(p+1)) w := by
    intro i small
    have room : i<18*(q-p-1) := small
    rw [Nat.add_assoc,Nat.add_assoc,fits _ (by omega),fits _ (by omega)]
    unfold pulse
    rw [constant _ (by omega) (by omega),constant _ (by omega) (by omega),
      show (18*p+i)%18=(18*(p+1)+i)%18 by omega]
  have endBy : S+18*(p+1)+w≤S+18*N := by dsimp only [w]; omega
  have edge := bound (S+18*p) (S+18*(p+1)) w (by omega) endBy (by omega) rep
  dsimp only [w] at edge
  omega

theorem deadline (R v a : Nat → Bool) (S N M : Nat)
    (right : Prefix (u R) a S N) (left : Prefix v a S N)
    (edge : ∀ s t w, S≤s → t+w≤S+18*N → s<t → BlockEq v s t w → 2*w+1<M+2*t) :
    36*N≤3*(M+2*S)+354 := by
  by_cases trivial : N=0
  · omega
  obtain ⟨k,lo,hi,off,on⟩ := split_prefix a N (by omega) (fun j => no_switch_before R a S N j right)
  have first := piece_bound v a S N M 1 k false left lo hi off edge
  have second := piece_bound v a S N M k N true left hi (Nat.le_refl _) on edge
  omega

theorem finite_left (L R a : Nat → Bool) (S N m : Nat) (valid : InX L)
    (positive : 1≤m) (edgeBlack : L m=true) (outside : ∀ j, m<j → L j=false)
    (right : Prefix (u R) a S N) (left : Prefix (kicks L) a S N) :
    36*N≤3*(m+2*S)+354 :=
  deadline R (kicks L) a S N m right left fun _ _ _ _ _ lt rep =>
    repeat_before_edge valid positive edgeBlack outside lt rep

theorem compatible_left (R a : Nat → Bool) (S N m : Nat) (fits : Prefix (u R) a S N)
    (positive : 1≤m) (edgeBlack : Psi R m=true) (outside : ∀ j, m<j → Psi R j=false) :
    36*N≤3*(m+2*S)+354 := by
  have h : kicks (Psi R)=u R := by
    funext j
    simp only [kicks,Psi_free,Bool.not_not]
    rfl
  exact finite_left (Psi R) R a S N m (Psi_inX R) positive edgeBlack outside fits (by rw [h]; exact fits)

#print axioms no_switch_before
#print axioms piece_bound
#print axioms deadline
#print axioms finite_left
#print axioms compatible_left
end W51.SponsorGapDeadline
