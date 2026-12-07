module
prelude
public import Mathlib.Order.Interval.Set.Nat

@[expose] public section
namespace Erdos41.TerminalPhysicalMass
open Set

def goodTimes (count : Nat → Nat) (N h d : Nat) : Set Nat :=
  {T | 0 < T ∧ T ≤ N ∧ h * (count T)^3 < d * T}

/-- At a single low endpoint the exact strict density fraction holds
for every rational threshold h/d with qh ≤ pd. -/
theorem at_endpoint (count : Nat → Nat) (mono : ∀ i j, i ≤ j → count i ≤ count j)
    (p q N : Nat) (low : p * (count N)^3 < q * N)
    (h d : Nat) (hp : 0 < h) (dp : 0 < d) (rate : q * h ≤ p * d) :
    (p*d-q*h)*N < (p*d)*(goodTimes count N h d).ncard := by
  let k := h * (count N)^3 / d
  have includes : Ioc k N ⊆ goodTimes count N h d := by
    intro T ht
    have legal : h * (count N)^3 < T*d := (Nat.div_lt_iff_lt_mul dp).mp ht.1
    have before := Nat.mul_le_mul_left h (Nat.pow_le_pow_left (mono T N ht.2) 3)
    refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le k) ht.1, ht.2, ?_⟩
    simpa only [Nat.mul_comm T d] using (Nat.lt_of_le_of_lt before legal)
  have finite : (goodTimes count N h d).Finite :=
    (Set.finite_Iic N).subset (fun _ mem => mem.2.1)
  have lower := Set.ncard_le_ncard includes finite
  rw [Set.ncard_Ioc_nat] at lower
  have loss : (p*d)*k < (q*h)*N := calc
    (p*d)*k = p*(d*k) := Nat.mul_assoc _ _ _
    _ ≤ p*(h*(count N)^3) := Nat.mul_le_mul_left p (Nat.mul_div_le _ _)
    _ = h*(p*(count N)^3) := Nat.mul_left_comm _ _ _
    _ < h*(q*N) := Nat.mul_lt_mul_of_pos_left low hp
    _ = (q*h)*N := by rw [Nat.mul_left_comm h q, Nat.mul_assoc]
  have ordered : k < N := by
    apply Nat.lt_of_not_ge
    intro rev
    exact Nat.not_lt_of_ge (Nat.mul_le_mul_left (p*d) rev)
      (Nat.lt_of_lt_of_le loss (Nat.mul_le_mul_right N rate))
  have full : (p*d)*(N-k) + (p*d)*k = (p*d)*N := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt ordered)]
  have split : (p*d-q*h)*N + (q*h)*N = (p*d)*N := by
    rw [← Nat.add_mul, Nat.sub_add_cancel rate]
  have scaled := Nat.mul_le_mul_left (p*d) lower
  omega

end Erdos41.TerminalPhysicalMass
#print axioms Erdos41.TerminalPhysicalMass.at_endpoint
