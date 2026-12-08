module
public import EndpointScale
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1191.EndpointCumulative
open EndpointTriangle EndpointScale

/-- The partial sum of normalized endpoint means through k, multiplied by 4^k. -/
noncomputable def budget (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => value b 1
  | k+1 => 4*budget b k+value b (4^(k+1))

private theorem power_sq (k : ℕ) : ((2 : ℕ)^k)^2 = 4^k := by
  rw [←pow_mul, Nat.mul_comm k 2, pow_mul]; rfl

private theorem count_bound (b : ℕ → ℕ) (h : Consistent b) (k : ℕ) :
    count b k ≤ 2*(2:ℕ)^k := by
  let C := count b k
  have cap := interval_capacity b h (markPrefix b (4^k)) (4^k)
    (fun _ hv => (in_prefix.mp hv).2) (fun x _ y hy => (Nat.sub_le y x).trans (in_prefix.mp hy).1.2)
  change C^2 ≤ C+2*4^k at cap
  change C ≤ _
  by_contra! huge
  have one : 0 < C := by omega
  have add : C=(C-1)+1 := by omega
  have prod : C*(C-1)+C=C^2 := by
    calc C*(C-1)+C = C*((C-1)+1) := by ring
         _ = C^2 := by rw [←add,pow_two]
  have low := Nat.mul_le_mul (show 2*2^k+1 ≤ C by omega) (show 2*2^k ≤ C-1 by omega)
  have p : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  nlinarith only [low,cap,prod,p,power_sq k]

private theorem population (b : ℕ → ℕ) (h : Consistent b) (k : ℕ) :
    aggregate b k ≤ 2*(k+1)*2^k := by
  induction k with
  | zero => simpa [aggregate] using count_bound b h 0
  | succ k ih =>
    have c := count_bound b h (k+1)
    rw [step,pow_succ]
    rw [pow_succ] at c
    nlinarith only [ih,c]

private theorem lower_step (b : ℕ → ℕ) (h : Consistent b) (k : ℕ) :
    (aggregate b (k+1))^2 ≤ 4*(aggregate b k)^2+8*value b (4^(k+1))+2*aggregate b (k+1) := by
  let C := count b (k+1)
  let A := aggregate b k
  let B := aggregate b (k+1)
  let S := value b (4^(k+1))
  have recurrence : B=C+2*A := step b k
  have bound : (C-1)*B ≤ 4*S := (code_bounds b h (k+1)).1
  have le : C*B ≤ 4*S+B := by
    by_cases hz : C=0
    · simp [hz]
    · have split : C*B=(C-1)*B+B := by
        conv_lhs => rw [show C=(C-1)+1 by omega,Nat.add_mul,Nat.one_mul]
      omega
  have identity : B^2+C^2 = 4*A^2+2*(C*B) := by rw [recurrence]; ring
  change B^2 ≤ 4*A^2+8*S+2*B
  nlinarith only [identity,le,Nat.zero_le (C^2)]

/-- Unconditional, fully integral cumulative bounds. Division by 4^k gives
H_k²/8−2 ≤ sum_{j≤k} S(4^j)/4^j ≤ H_{k+1}² for every consistent code. -/
theorem cumulative (b : ℕ → ℕ) (h : Consistent b) (k : ℕ) :
    (aggregate b k)^2 + (4*k+12)*2^k ≤ 8*budget b k + 16*4^k ∧
    4*budget b k ≤ (aggregate b (k+1))^2 := by
  induction k with
  | zero =>
    have one : count b 0 ≤ 2 := by simpa using count_bound b h 0
    have initial : aggregate b 0 = count b 0 := by simp [aggregate]
    have upper := (code_bounds b h 0).2
    simp only [pow_zero] at upper
    have eq := step b 0
    change (aggregate b 0)^2+12 ≤ 8*value b 1+16 ∧ 4*value b 1 ≤ (aggregate b 1)^2
    constructor
    · have sq := Nat.pow_le_pow_left one 2
      rw [initial]; nlinarith only [sq, Nat.zero_le (value b 1)]
    · rw [eq]
      nlinarith only [upper,Nat.zero_le ((count b 1)^2),Nat.zero_le ((aggregate b 0)^2)]
  | succ k ih =>
    obtain ⟨lower,upper⟩ := ih
    have lo := lower_step b h k
    have pop := population b h (k+1)
    have hi := (code_bounds b h (k+1)).2
    have next := step b (k+1)
    rw [pow_succ] at pop
    constructor
    · rw [budget, pow_succ (2:ℕ), pow_succ (4:ℕ)]
      rw [pow_succ (4:ℕ)] at lo
      nlinarith only [lower,lo,pop]
    · rw [budget,next]
      nlinarith only [upper,hi,Nat.zero_le ((count b (k+1+1))^2)]

end Erdos1191.EndpointCumulative

#print axioms Erdos1191.EndpointCumulative.cumulative
