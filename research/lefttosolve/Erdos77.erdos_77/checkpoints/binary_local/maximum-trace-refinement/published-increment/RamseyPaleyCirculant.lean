prelude
import RamseyPaleyUniversalHandle

namespace Erdos77PaleyCirculant

open Erdos77TripleEnergy Erdos77PaleyCompression Erdos77PaleyUniversal

private def coef (a b c : Int) (k : Nat) : Int :=
  if k%5=0 then a else if k%5=1 ∨ k%5=4 then b else c
private def row (a b c : Int) (i j : Nat) : Int :=
  if i<5 then (if j<5 then coef a b c (j+5-i) else 0)
  else if i=5 then (if 5≤j && j<10 then coef a b c j else 0)
  else if i=6 then (if 10≤j && j<15 then coef a b c j else 0) else 0
private def handle (a b c D M : Int) (j : Nat) := if j<5 then D else M*coef a b c j

def D (a b c : Int) := a*a+2*(b*b)+2*(c*c)
def M (a b c : Int) := a+2*b+2*c
def U (a b c : Int) := 5*D a b c+2*(M a b c*M a b c)

private theorem seven {i : Nat} (hi : i<7) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega

private theorem timesTwo (x : Int) : x*2=x+x := by omega
private theorem timesFive (x : Int) : x*5=x+x+x+x+x := by omega

macro "normInt" : tactic => `(tactic| (simp only [Int.add_mul,Int.mul_add,
  Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at * <;> simp only [timesTwo,timesFive,Int.mul_add,Int.add_mul] at * <;> omega))

private theorem diagonal (a b c : Int) (i : Nat) (hi : i<7) :
    total 15 (fun j => row a b c i j*row a b c i j)=D a b c := by
  rcases seven hi with h|h|h|h|h|h|h <;> subst i <;>
    simp (config := {decide:=true}) [row,coef,total,D] <;> normInt

private theorem height (a b c : Int) (i : Nat) (hi : i<7) :
    total 15 (fun j => handle a b c (D a b c) (M a b c) j * row a b c i j) = D a b c*M a b c := by
  rcases seven hi with h|h|h|h|h|h|h <;> subst i <;>
    simp (config := {decide:=true}) [row,coef,total,handle,D,M] <;> normInt

private theorem zero (a b c : Int) (orth : 2*(a*c)+2*(b*c)+b*b=0) (i : Nat) (hi : i<7)
    (k : Nat) (hk : k<7) (bad : smallHit i k=false) :
    total 15 (fun j => row a b c i j * row a b c k j) = 0 := by
  rcases seven hi with h|h|h|h|h|h|h <;> subst i <;>
    rcases seven hk with h|h|h|h|h|h|h <;> subst k <;>
    simp (config := {decide:=true}) at bad <;>
    simp (config := {decide:=true}) [row,coef,total] <;> normInt

private theorem norm (a b c : Int) : total 15 (fun j =>
    handle a b c (D a b c) (M a b c) j * handle a b c (D a b c) (M a b c) j) = D a b c*U a b c := by
  simp (config := {decide:=true}) [handle,coef,total,D,M,U]
  normInt

def certificate (a b c : Int) (pos : 0<D a b c) (orth : 2*(a*c)+2*(b*c)+b*b=0) : Handle where
  row := row a b c
  handle := handle a b c (D a b c) (M a b c)
  D := D a b c
  M := M a b c
  U := U a b c
  positive := pos
  diagonal := diagonal a b c
  height := height a b c
  zero := zero a b c orth
  length := norm a b c

theorem circulant_bound (a b c : Int) (pos : 0<D a b c) (orth : 2*(a*c)+2*(b*c)+b*b=0)
    (n s : Nat) (W : Nat → Nat → Nat)
    (valid : ∀ i, i<n → ∀ j, j<s → W i j∈Erdos77PaleyBase.outside)
    (separate : ∀ i, i<n → ∀ k, k<n → i≠k → ∃ j, j<s ∧ hit (W i j) (W k j)=false) :
    (n:Int)*(M a b c*M a b c)^s ≤ (U a b c)^s :=
  all_lengths (certificate a b c pos orth) s n W valid separate

end Erdos77PaleyCirculant
#print axioms Erdos77PaleyCirculant.circulant_bound
