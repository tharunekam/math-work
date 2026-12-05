import Init

namespace MO515077.FibonacciEnvelope

/-- The missing translation slots and the two consecutive missing
rotation opportunities give the projective sphere defect. -/
theorem projective_defect (h₀ h₁ h₂ a₁ a₂ b₂ : Int)
    (split₂ : h₂=a₂+b₂) (trans₂ : a₂≤h₁) (rot₂ : b₂≤a₁) (trans₁ : a₁≤h₀) :
    0 ≤ h₀+h₁-h₂ ∧
    h₀+h₁-h₂=(h₁-a₂)+(a₁-b₂)+(h₀-a₁) := by omega

def hit (k d : Nat) : Int := if k=d then 1 else 0

def pairCorrection (A B d : Nat) : Int := 2*hit (A+2) d+2*hit (B+1) d

def antipodeCorrection (m d : Nat) : Int := hit m d+2*hit (m+1) d+hit (m+2) d

private theorem hit_bounds (k d : Nat) : 0 ≤ hit k d ∧ hit k d ≤ 1 := by
  unfold hit
  split <;> omega

private theorem pair_bounds (A B d : Nat) :
    0 ≤ pairCorrection A B d ∧ pairCorrection A B d ≤ 4 := by
  have := hit_bounds (A+2) d
  have := hit_bounds (B+1) d
  unfold pairCorrection
  omega

/-- A disappearing pure continuation at B and an unavailable rotation
at the first one-step delay absorb all positive sign corrections. -/
theorem pair_absorbed (A B d : Nat) (b : Int) (hab : A≤B) (hb : 0≤b)
    (atB : d=B → 2≤b) (atA : d=A+1 → d<B → 1≤b) :
    pairCorrection A B (d+1) ≤ 2*b+pairCorrection A B d+pairCorrection A B (d-1) := by
  have n₁ := (pair_bounds A B d).1
  have n₀ := (pair_bounds A B (d-1)).1
  by_cases hB : d=B
  · have big := atB hB
    have bound := (pair_bounds A B (d+1)).2
    omega
  · have offB : B+1 ≠ d+1 := by omega
    by_cases hA : d=A+1
    · have onA : A+2=d+1 := by omega
      have here : pairCorrection A B (d+1)=2 := by simp only [pairCorrection,hit,if_pos onA,if_neg offB] <;> decide
      by_cases lt : d<B
      · have enough := atA hA lt
        omega
      · have onB : B+1=d := by omega
        have extra := (hit_bounds (A+2) d).1
        have eh : hit (B+1) d=1 := by simp [hit,onB]
        have mid : 2≤pairCorrection A B d := by
          unfold pairCorrection
          rw [eh]
          omega
        omega
    · have offA : A+2 ≠ d+1 := by omega
      have here : pairCorrection A B (d+1)=0 := by simp only [pairCorrection,hit,if_neg offA,if_neg offB] <;> decide
      omega

/-- At an even delayed antipode the two possible positive increments
are at most one and coincide with a lost pure continuation. -/
theorem antipode_absorbed (m d : Nat) (b : Int) (hb : 0≤b)
    (edge₁ : d+1=m → 1≤b) (edge₂ : d=m → 1≤b) :
    antipodeCorrection m (d+1) ≤
      2*b+antipodeCorrection m d+antipodeCorrection m (d-1) := by
  have nonneg (k : Nat) : 0≤antipodeCorrection m k := by
    have := (hit_bounds m k).1
    have := (hit_bounds (m+1) k).1
    have := (hit_bounds (m+2) k).1
    unfold antipodeCorrection
    omega
  have p := nonneg d
  have r := nonneg (d-1)
  by_cases h₁ : m=d+1
  · have hm := edge₁ h₁.symm
    have h₂ : m+1≠d+1 := by omega
    have h₃ : m+2≠d+1 := by omega
    have he : antipodeCorrection m (d+1)=1 := by simp only [antipodeCorrection,hit,if_pos h₁,if_neg h₂,if_neg h₃] <;> decide
    omega
  · by_cases h₂ : m+1=d+1
    · have hm := edge₂ (by omega)
      have h₃ : m+2≠d+1 := by omega
      have he : antipodeCorrection m (d+1)=2 := by simp only [antipodeCorrection,hit,if_neg h₁,if_pos h₂,if_neg h₃] <;> decide
      omega
    · by_cases h₃ : m+2=d+1
      · have he : antipodeCorrection m (d+1)=1 := by simp only [antipodeCorrection,hit,if_neg h₁,if_neg h₂,if_pos h₃] <;> decide
        have eq : hit (m+1) d=1 := by unfold hit; rw [if_pos (by omega)]
        have u := (hit_bounds m d).1
        have v := (hit_bounds (m+2) d).1
        have mid : 2≤antipodeCorrection m d := by unfold antipodeCorrection; rw [eq]; omega
        omega
      · have he : antipodeCorrection m (d+1)=0 := by simp only [antipodeCorrection,hit,if_neg h₁,if_neg h₂,if_neg h₃] <;> decide
        omega

/-- Transfer the nonnegative projective defect after the indicated
corrections are absorbed, with integer arithmetic avoiding subtraction truncation. -/
theorem signed_bound (g₀ g₁ g₂ h₀ h₁ h₂ c₀ c₁ c₂ : Int)
    (e₀ : g₀=2*h₀+c₀) (e₁ : g₁=2*h₁+c₁) (e₂ : g₂=2*h₂+c₂)
    (bound : c₂≤2*(h₀+h₁-h₂)+c₀+c₁) : g₂≤g₁+g₀ := by omega

#print axioms projective_defect
#print axioms pair_absorbed
#print axioms antipode_absorbed
#print axioms signed_bound

end MO515077.FibonacciEnvelope
