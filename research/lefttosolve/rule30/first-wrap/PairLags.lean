prelude
import PairSpacing

namespace Rule30PairLags
open Rule30PairSpacing (window mark collisions)

def pair (f : Nat→Bool) (t d : Nat) : Nat := if f t then mark f (t+d+1) else 0

def overlaps (f : Nat→Bool) (d N : Nat) : Nat := window (fun i=>pair f i d) 0 N

private theorem win_zero (b K : Nat) : window (fun _=>0) b K=0 := by
  induction K generalizing b with
  | zero=>rfl
  | succ K ih=>rw [window,ih]

private theorem win_sum (f g : Nat→Nat) (b K : Nat) :
    window (fun i=>f i+g i) b K=window f b K+window g b K := by
  induction K generalizing b with
  | zero=>rfl
  | succ K ih=>simp only [window,ih];omega

private theorem swap (f : Nat→Nat→Nat) (a b N K : Nat) :
    window (fun i=>window (f i) b K) a N=window (fun j=>window (fun i=>f i j) a N) b K := by
  induction N generalizing a with
  | zero=>exact (win_zero b K).symm
  | succ N ih=>
    change window (f a) b K+window (fun i=>window (f i) b K) (a+1) N=
      window (fun j=>f a j+window (fun i=>f i j) (a+1) N) b K
    rw [ih,win_sum]

private theorem translate (f : Nat→Nat) (a b K : Nat) :
    window (fun i=>f (a+i)) b K=window f (a+b) K := by
  induction K generalizing b with
  | zero=>rfl
  | succ K ih=>rw [window,window,ih,show a+(b+1)=a+b+1 by omega]

private theorem at_site (f : Nat→Bool) (L t : Nat) :
    collisions f L t=window (pair f t) 0 L := by
  cases bit:f t
  · have h : pair f t=(fun _=>0) := by funext d;simp [pair,bit]
    rw [h,win_zero]
    simp [collisions,bit]
  · have h : pair f t=(fun d=>mark f ((t+1)+d)) := by
      funext d
      simp only [pair,bit,if_true,show t+d+1=t+1+d by omega]
    rw [h,translate,Nat.add_zero]
    simp [collisions,bit]

/-- Express the short-range collision count in terms of the individual positive lags 1 through L. -/
theorem all_lags (f : Nat→Bool) (L N : Nat) :
    window (collisions f L) 0 N=window (fun d=>overlaps f d N) 0 L := by
  rw [show collisions f L=(fun t=>window (pair f t) 0 L) by funext t;exact at_site f L t,swap]
  rfl

theorem count_le (f : Nat→Bool) (L N : Nat) :
    window (mark f) 0 N≤N/(L+1)+1+window (fun d=>overlaps f d N) 0 L := by
  rw [←all_lags];exact Rule30PairSpacing.prefix_bound f L N

private theorem win_bound (g : Nat→Nat) (L C N a : Nat) (h : ∀i,a≤i→i<a+L→C*g i≤N) :
    C*window g a L≤L*N := by
  induction L generalizing a with
  | zero=>simp [window]
  | succ L ih=>
    rw [window,Nat.mul_add,Nat.succ_mul]
    have first:=h a (by omega) (by omega)
    have later:=ih (a+1) (fun i lo hi=>h i (by omega) (by omega))
    omega

/-- Uniform finite precision on the first 2k positive pair lags implies precision k for the bits themselves. -/
theorem finite_precision (f : Nat→Bool) (k N : Nat) (big : 4*k≤N)
    (all : ∀d,d<2*k→(4*k*(2*k))*overlaps f d N≤N) : k*window (mark f) 0 N≤N := by
  by_cases z:k=0
  · subst k;simp
  · let L:=2*k
    let q:=N/(L+1)
    let s:=window (fun d=>overlaps f d N) 0 L
    have sum: (4*k*L)*s≤L*N := win_bound _ L _ N 0 (fun i _ hi=>all i (by dsimp [L] at hi;omega))
    rw [Nat.mul_comm (4*k) L,Nat.mul_assoc] at sum
    have positive : 0<L:=by dsimp [L];omega
    have cheap : (4*k)*s≤N:=Nat.le_of_mul_le_mul_left sum positive
    have qn:q*(L+1)≤N:=Nat.div_mul_le_self N (L+1)
    have bound:=count_le f L N
    change window _ _ _≤q+1+s at bound
    have scale:=Nat.mul_le_mul_left (4*k) bound
    have qq:(2*k)*q≤N:=by
      change L*q≤N
      rw [Nat.mul_comm];exact Nat.le_trans (Nat.mul_le_mul_left q (by omega: L≤L+1)) qn
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at scale
    simp only [Nat.mul_assoc] at scale cheap qq
    omega

end Rule30PairLags
#print axioms Rule30PairLags.all_lags
#print axioms Rule30PairLags.count_le
#print axioms Rule30PairLags.finite_precision
