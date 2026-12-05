module
prelude
public import SlowMinorant
public import FrontierViability

@[expose] public section
namespace Erdos41.SlowMinorantRanks
open SlowMinorant

/-- The rank is bounded by an affine function of the height. -/
def LowerLinear (t : Nat → Nat) : Prop := ∃K C,∀j,j≤K*t j+C

theorem lower_linear_minorant {t : Nat → Nat} {L : Nat} (linear : LowerLinear t)
    (lag : Sublinear (fun j => t j-envelope t L j)) : LowerLinear (envelope t L) := by
  obtain ⟨K,C,base⟩ := linear
  obtain ⟨A,lagbound⟩ := lag (2*K)
  refine ⟨2*K,2*C+A,fun j => ?_⟩
  have e := below t L j
  have split : t j=envelope t L j+(t j-envelope t L j) := by omega
  have decomp : K*t j=K*envelope t L j+K*(t j-envelope t L j) := by
    calc
      K*t j=K*(envelope t L j+(t j-envelope t L j)) := congrArg (fun v => K*v) split
      _=_ := Nat.mul_add _ _ _
  have a : (2*K)*(t j-envelope t L j)≤j+A := lagbound j
  have b := base j
  rw [decomp] at b
  rw [Nat.mul_assoc] at a ⊢
  omega

/-- Sublinear error remains sublinear along any linearly bounded rank sequence. -/
theorem pullback {d s : Nat → Nat} {K C : Nat} (lag : Sublinear d)
    (linear : ∀n,s n≤K*n+C) : Sublinear (fun n => d (s n)) := by
  intro q
  obtain ⟨A,upper⟩ := lag ((K+1)*q)
  refine ⟨C+A,fun n => ?_⟩
  have h := upper (s n)
  have cap := linear n
  dsimp only
  rw [Nat.mul_assoc] at h
  by_cases goal : q*d (s n)≤n+(C+A)
  · exact goal
  · have aux : n+(C+A+1)≤q*d (s n) := by omega
    have many := Nat.mul_le_mul_left (K+1) aux
    have enough := Nat.le_mul_of_pos_left (C+A+1) (show 0<K+1 by omega)
    rw [Nat.mul_add,Nat.add_mul,Nat.one_mul] at many
    omega

noncomputable def firstHit (p : Nat → Nat) (goal : Nat) : Nat := by
  classical
  exact if yes : ∃j,goal≤p j then Classical.choose (FrontierViability.minimum yes) else 0

theorem hit_spec {p : Nat → Nat} {T : Nat} (yes : ∃j,T≤p j) :
    T≤p (firstHit p T) ∧ ∀j,T≤p j → firstHit p T≤j := by
  simpa only [firstHit,dif_pos yes] using Classical.choose_spec (FrontierViability.minimum yes)

theorem mono {p : Nat → Nat} (step : ∀j,p j≤p (j+1)) {i j : Nat} (le : i≤j) : p i≤p j := by
  induction j with
  | zero =>
    obtain rfl : i=0 := by omega
    exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i=j+1
    · subst i; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (step j)

/-- Every integer slope L permitting sublinear lag yields a selected
sequence with lower linear target (L+1)n and sublinear excess above it. -/
theorem select {t : Nat → Nat} {L : Nat} (mon : ∀j,t j≤t (j+1)) (linear : LowerLinear t)
    (lag : Sublinear (fun j => t j-envelope t L j)) :
    ∃s : Nat → Nat,(∀n,s n<s (n+1)) ∧ (∀n,(L+1)*n≤t (s n)) ∧
      Sublinear (fun n => t (s n)-(L+1)*n) := by
  let p := envelope t L
  let B := L+1
  let T := fun n : Nat => p 0+B*n
  let s := fun n : Nat => firstHit p (T n)
  obtain ⟨K,C,rankbound⟩ := lower_linear_minorant linear lag
  have available (n : Nat) : T n≤p (K*T n+C+1) := by
    let k := K*T n+C+1
    have b : k≤K*p k+C := rankbound k
    change T n≤p k
    by_cases done_ : T n≤p k
    · exact done_
    · have bad := Nat.mul_le_mul_left K (show p k≤T n by omega)
      dsimp only [k] at b
      change K*T n+C+1≤K*p k+C at b
      omega
  have hit (n : Nat) : T n≤p (s n) ∧ ∀j,T n≤p j → s n≤j :=
    hit_spec ⟨_,available n⟩
  have overshoot (n : Nat) : p (s n)≤T n+L := by
    by_cases zero : s n=0
    · rw [zero]
      dsimp only [T]
      omega
    · have before : ¬T n≤p (s n-1) := fun yes => by have h := (hit n).2 _ yes; omega
      have step := rise t L (s n-1)
      change p (s n-1+1)≤p (s n-1)+L at step
      rw [show s n-1+1=s n by omega] at step
      omega
  have inc (n : Nat) : s n<s (n+1) := by
    by_cases bad : s (n+1)≤s n
    · have cmp := mono (p:=p) (monotone_step mon L) bad
      have next := (hit (n+1)).1
      have now := overshoot n
      dsimp only [T] at next now
      rw [Nat.mul_succ] at next
      dsimp only [B] at next now
      omega
    · omega
  have cap (n : Nat) : s n≤(K*B)*n+(K*p 0+C+1) := by
    have earliest := (hit n).2 _ (available n)
    dsimp only [T] at earliest
    rw [Nat.mul_add,←Nat.mul_assoc] at earliest
    omega
  have pulled := pullback lag cap
  refine ⟨s,inc,fun n => ?_,?_⟩
  · have h := (hit n).1
    have tp : p (s n)≤t (s n) := below _ _ _
    dsimp only [T,B] at h
    omega
  · intro q
    obtain ⟨A,bound⟩ := pulled q
    refine ⟨A+q*(p 0+L),fun n => ?_⟩
    have a : q*(t (s n)-p (s n))≤n+A := bound n
    have b := overshoot n
    dsimp only [T,B] at b
    have e : t (s n)-(L+1)*n≤(t (s n)-p (s n))+(p 0+L) := by omega
    have scaled := Nat.mul_le_mul_left q e
    rw [Nat.mul_add] at scaled
    change q*(t (s n)-(L+1)*n)≤n+(A+q*(p 0+L))
    omega

end Erdos41.SlowMinorantRanks
#print axioms Erdos41.SlowMinorantRanks.select
#print axioms Erdos41.SlowMinorantRanks.lower_linear_minorant
#print axioms Erdos41.SlowMinorantRanks.pullback
