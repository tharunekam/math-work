import FiveGlobal
import Mathlib.Data.Nat.Prime.Basic

set_option autoImplicit false

namespace A154258.Five

/-- An odd prime represents the target with exactly the original shift condition. -/
def PrimeWitness (p n : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ ∃ d, Eligible d ∧ n = p + d

/-- This prime is the largest among all the prime witnesses for this input. -/
def LargestWitness (p n : ℕ) : Prop :=
  PrimeWitness p n ∧ ∀ q, PrimeWitness q n → q ≤ p

private theorem eligible_min {d : ℕ} (hd : Eligible d) : 2 ≤ d := by
  obtain ⟨s,t,hs,ht,_,e⟩ := hd
  have a : 0 < Nat.fib s := Nat.fib_pos.mpr (by omega)
  have b : 0 < Nat.fib t ^ 2 := pow_pos (Nat.fib_pos.mpr (by omega)) 2
  omega

private theorem odd_shift {p : ℕ} (h : Odd p) (k : ℕ) : Odd (p+2*k) := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j+k,by omega⟩


theorem local_largest_iff (p d : ℕ) (hp : p.Prime) (ho : Odd p)
    (hd : 2 ≤ d) (he : d ≤ 7) :
    LargestWitness p (p+d) ↔
    (4 ≤ d → ¬(p+2).Prime) ∧ (6 ≤ d → ¬(p+4).Prime) := by
  constructor
  · intro h
    constructor
    · intro h4 hprime
      have w : PrimeWitness (p+2) (p+d) :=
        ⟨hprime,odd_shift ho 1,d-2,eligible_small (by omega) (by omega),by omega⟩
      have upper := h.2 (p+2) w
      omega
    · intro h6 hprime
      have w : PrimeWitness (p+4) (p+d) :=
        ⟨hprime,odd_shift ho 2,d-4,eligible_small (by omega) (by omega),by omega⟩
      have upper := h.2 (p+4) w
      omega
  · rintro ⟨a,b⟩
    refine ⟨⟨hp,ho,d,eligible_small hd he,rfl⟩,?_⟩
    rintro q ⟨hq,hodd,k,hk,e⟩
    have hk2 := eligible_min hk
    obtain ⟨u,hu⟩ := ho
    obtain ⟨v,hv⟩ := hodd
    by_contra! hgt
    have alt : (q=p+2 ∧ 4≤d) ∨ (q=p+4 ∧ 6≤d) := by omega
    rcases alt with ⟨rfl,h4⟩ | ⟨rfl,h6⟩
    · exact a h4 hq
    · exact b h6 hq

theorem five_largest_iff (p n : ℕ) (hp : p.Prime) (ho : Odd p) :
    (∀ i, i<5 → LargestWitness p (n+i)) ↔
    (n=p+2 ∨ n=p+3) ∧ ¬(p+2).Prime ∧ ¬(p+4).Prime := by
  constructor
  · intro h
    obtain ⟨_,_,z,_,ez⟩ := (h 0 (by decide)).1
    have le : p≤n := by omega
    have all : ∀ i, i<5 → Eligible (n-p+i) := by
      intro i hi
      obtain ⟨_,_,d,hd,e⟩ := (h i hi).1
      rw [show n-p+i=d by omega]
      exact hd
    have starts := (five_starts_iff (n-p)).mp all
    have place : n=p+2 ∨ n=p+3 := by omega
    have mid : LargestWitness p (p+6) := by
      rcases place with rfl|rfl
      · exact h 4 (by decide)
      · exact h 3 (by decide)
    have both := (local_largest_iff p 6 hp ho (by decide) (by decide)).mp mid
    exact ⟨place,both.1 (by decide),both.2 (by decide)⟩
  · rintro ⟨place,a,b⟩ i hi
    have low : 2≤n-p+i := by omega
    have top : n-p+i≤7 := by omega
    rw [show n+i=p+(n-p+i) by omega]
    exact (local_largest_iff p _ hp ho low top).mpr ⟨fun _ => a,fun _ => b⟩

theorem six_largest_iff (p n : ℕ) (hp : p.Prime) (ho : Odd p) :
    (∀ i, i<6 → LargestWitness p (n+i)) ↔
    n=p+2 ∧ ¬(p+2).Prime ∧ ¬(p+4).Prime := by
  constructor
  · intro h
    have a := (five_largest_iff p n hp ho).mp (fun i hi => h i (by omega))
    have b := (five_largest_iff p (n+1) hp ho).mp (fun i hi => by
      rw [show n+1+i=n+(i+1) by omega]
      exact h (i+1) (by omega))
    exact ⟨by omega,a.2⟩
  · rintro ⟨rfl,a,b⟩ i hi
    rw [show p+2+i=p+(2+i) by omega]
    exact (local_largest_iff p (2+i) hp ho (by omega) (by omega)).mpr ⟨fun _ => a,fun _ => b⟩

/-- Every block of five equal positive largest witnesses extends to its unique six-block. -/
theorem five_extends_to_six (p n : ℕ) (hp : p.Prime) (ho : Odd p)
    (five : ∀ i, i<5 → LargestWitness p (n+i)) :
    (n=p+2 ∨ n=p+3) ∧ ∀ i, i<6 → LargestWitness p (p+2+i) := by
  have h := (five_largest_iff p n hp ho).mp five
  exact ⟨h.1,(six_largest_iff p (p+2) hp ho).mpr ⟨rfl,h.2⟩⟩

#print axioms local_largest_iff
#print axioms five_largest_iff
#print axioms six_largest_iff
#print axioms five_extends_to_six

end A154258.Five
