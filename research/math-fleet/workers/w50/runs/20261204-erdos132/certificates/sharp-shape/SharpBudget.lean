import Mathlib

namespace Erdos132.SharpBudget

/-- Twice the minimum palette size at rank d. Keeping the doubled value
makes the proof independent of any divisibility lemma for triangular numbers. -/
def minimum2 (d : ℕ) : ℕ := (d/2+2)*(d/2+1)+2*(d%2)*(d/2+1)

theorem mono : Monotone minimum2 := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases even : n%2=0
  · have next : (n+1)/2=n/2 := by omega
    have odd : (n+1)%2=1 := by omega
    simp only [minimum2,next,even,odd]
    omega
  · have odd : n%2=1 := by omega
    have next : (n+1)/2=n/2+1 := by omega
    have rem : (n+1)%2=0 := by omega
    simp only [minimum2,next,rem,odd]
    nlinarith

/-- The retained set has two anchors, a two-coordinate sites, and b
one-coordinate sites. Each one-coordinate site can save at most one label. -/
structure Budget (t a b D : ℕ) : Prop where
  population : t=a+b+2
  spectrum : t^2≤2*(D+b)+t

theorem base {D : ℕ} (pos : 0<D) : Budget 2 0 0 D :=
  ⟨rfl,by omega⟩

theorem one {t a b D E : ℕ} (old : Budget t a b D) (gain : D+t≤E+1) :
    Budget (t+1) a (b+1) E := by
  obtain ⟨pop,spec⟩ := old
  exact ⟨by omega,by nlinarith⟩

theorem two {t a b D E : ℕ} (old : Budget t a b D) (gain : D+t≤E) :
    Budget (t+1) (a+1) b E := by
  obtain ⟨pop,spec⟩ := old
  exact ⟨by omega,by nlinarith⟩

theorem exact_bound {t a b D : ℕ} (old : Budget t a b D) : minimum2 (2*a+b)≤2*D := by
  obtain ⟨pop,spec⟩ := old
  let k := b/2
  have div : (2*a+b)/2=a+k := by dsimp [k]; omega
  have rem : (2*a+b)%2=b%2 := by omega
  unfold minimum2
  rw [div,rem]
  by_cases even : b%2=0
  · have eq : b=k+k := by dsimp [k]; omega
    rw [even]
    rw [eq] at pop spec
    rw [pop] at spec
    by_cases zero : k=0
    · rw [zero] at spec ⊢
      nlinarith
    · have kk : k≤k*k := by nlinarith [Nat.mul_le_mul_left k (by omega : 1≤k)]
      nlinarith [Nat.zero_le (a*k)]
  · have odd : b%2=1 := by omega
    have eq : b=k+k+1 := by dsimp [k]; omega
    rw [odd]
    rw [eq] at pop spec
    rw [pop] at spec
    nlinarith [Nat.zero_le (a*k),Nat.zero_le (k*k)]

#print axioms mono
#print axioms one
#print axioms two
#print axioms exact_bound

end Erdos132.SharpBudget
