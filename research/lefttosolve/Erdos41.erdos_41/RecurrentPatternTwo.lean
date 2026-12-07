module
prelude
public import RecurrentPatternPrice

@[expose] public section
namespace Erdos41.RecurrentPatternTwo
open ListTripleBridge CrossPairProgressions RecurrentPairPatterns RecurrentPatternPrice

/-- A twice-occurring width-W pattern of 6*n^2 pair labels forces a
site beyond twice its one-based rank cube. -/
theorem two {P S : Nat → Prop} (B : Unique P) {t t' n W : Nat}
    (different : t≠t') (first : Occurs P S t) (second : Occurs P S t')
    (np : 0<n) (width : W+1<4*n^3) (f s : Nat → Nat)
    (sites : ∀i,P (f i)) (strict : ∀i j,i<j → f i<f j)
    (labels : ∀i,i<6*n^2 → S (s i) ∧ s i≤W)
    (distinct : ∀i j,i<6*n^2 → j<6*n^2 → s i=s j → i=j) :
    2*n^3<f (n-1) := by
  let k := 3*n^2
  have size : 2*k=6*n^2 := by dsimp only [k]; grind
  have wide : 2*W+1<k*k := by
    have le : n^3≤n^3*n := by
      have h := Nat.mul_le_mul_left (n^3) (Nat.succ_le_of_lt np)
      simpa only [Nat.mul_one] using h
    have identity : k*k=9*(n^3*n) := by dsimp only [k]; grind
    rw [identity]
    omega
  have col := collision_of_width k W s (by simpa only [size] using labels)
    (by simpa only [size] using distinct) wide
  have inject := direct B different first second col
  have cap := windows inject n (6*n^2) (f (n-1)) W f s (by
    intro i hi
    refine ⟨sites i,?_⟩
    rcases Nat.lt_or_ge i (n-1) with lt|back
    · exact Nat.le_of_lt (strict i (n-1) lt)
    · have same : i=n-1 := by omega
      rw [same]
      exact Nat.le_refl _) labels (by
    intro i j _ _ eq
    rcases Nat.lt_trichotomy i j with lt|same|gt
    · have z := strict i j lt
      omega
    · exact same
    · have z := strict j i gt
      omega) distinct
  have ident : n*(6*n^2)=6*n^3 := by grind
  rw [ident] at cap
  omega

/-- The same density threshold on arbitrarily large twice-occurring
pair-label windows gives cofinally many ranks exceeding coefficient 2. -/
theorem cofinal {P : Nat → Prop} (B : Unique P) (f : Nat → Nat)
    (sites : ∀i,P (f i)) (strict : ∀i j,i<j → f i<f j)
    (cloud : ∀N : Nat,∃n W t t' : Nat,∃S : Nat → Prop,∃s : Nat → Nat,
      N+1<n ∧ W+1<4*n^3 ∧ t≠t' ∧ Occurs P S t ∧ Occurs P S t' ∧
      (∀i,i<6*n^2 → S (s i) ∧ s i≤W) ∧
      (∀i j,i<6*n^2 → j<6*n^2 → s i=s j → i=j)) (N : Nat) :
    ∃j,N<j ∧ 2*(j+1)^3<f j := by
  obtain ⟨n,W,t,t',S,s,late,width,different,first,second,labels,distinct⟩ := cloud N
  have price := two B different first second (by omega) width f s sites strict labels distinct
  refine ⟨n-1,by omega,?_⟩
  rw [show n-1+1=n by omega]
  exact price

end Erdos41.RecurrentPatternTwo
#print axioms Erdos41.RecurrentPatternTwo.two
#print axioms Erdos41.RecurrentPatternTwo.cofinal
