module
prelude
public import Init.Data.List.Pairwise
public import Init.Data.List.Perm
public import Init.Data.List.Nat.Sum
public import Init.Omega

@[expose] public section
namespace Erdos41.FourSumDeficitLedger

/-- A fibre together with every missed site, keeping multiplicities explicit. -/
def Partition (row miss : List Nat) (edges : List (List Nat)) (r t : Nat) : Prop :=
  (miss ++ edges.flatten).Perm row ∧
    ∀ e ∈ edges, e.length = r ∧ e.sum = t

private theorem flat_totals (edges : List (List Nat)) (r t : Nat)
    (common : ∀ e ∈ edges, e.length = r ∧ e.sum = t) :
    edges.flatten.length = r*edges.length ∧ edges.flatten.sum = edges.length*t := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    have head := common e (by simp)
    have tail := ih fun f hf => common f (by simp [hf])
    simp only [List.flatten_cons,List.length_append,List.sum_append_nat,List.length_cons,
      head.1,head.2,tail.1,tail.2,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

theorem counts (row miss : List Nat) (edges : List (List Nat)) (r t : Nat)
    (p : Partition row miss edges r t) :
    row.length = miss.length + r*edges.length ∧
    row.sum = miss.sum + edges.length*t := by
  obtain ⟨perm,common⟩ := p
  have totals := flat_totals edges r t common
  exact ⟨by simpa only [List.length_append,totals.1] using perm.length_eq.symm,
    by simpa only [List.sum_append_nat,totals.2] using perm.sum_nat.symm⟩

private theorem member_le_sum (e : List Nat) {z : Nat} (mem : z ∈ e) : z ≤ e.sum := by
  induction e with
  | nil => simp at mem
  | cons y e ih =>
    rcases List.mem_cons.mp mem with he | he
    · simp only [List.sum_cons]; omega
    · have h := ih he
      simp only [List.sum_cons]; omega

/-- For every common sum, either every site beyond the threshold is missed,
or the total available mass controls the number of sites which are covered. -/
theorem split (row miss : List Nat) (edges : List (List Nat)) (r t x : Nat)
    (p : Partition row miss edges r t) :
    (∀ z ∈ row, x ≤ z → z ∈ miss) ∨
      row.length*x ≤ r*row.sum + miss.length*x := by
  rcases Nat.lt_or_ge t x with below | big
  · left
    intro z hz large
    rcases List.mem_append.mp (p.1.mem_iff.mpr hz) with left | right
    · exact left
    · obtain ⟨e,he,hm⟩ := List.mem_flatten.mp right
      have bound := member_le_sum e hm
      have total := (p.2 e he).2
      omega
  · right
    obtain ⟨lengths,mass⟩ := counts row miss edges r t p
    have ax : x ≤ t := by omega
    have paid : edges.length*x ≤ row.sum := by
      have m := Nat.mul_le_mul_left edges.length ax
      omega
    have mul := Nat.mul_le_mul_left r paid
    rw [lengths,Nat.add_mul,Nat.mul_assoc]
    omega

theorem excess (row miss : List Nat) (edges : List (List Nat)) (r t x k : Nat)
    (p : Partition row miss edges r t)
    (small : r*row.sum + k*x < row.length*x) :
    (∀ z ∈ row, x ≤ z → z ∈ miss) ∨ k < miss.length := by
  rcases split row miss edges r t x p with high | cost
  · exact Or.inl high
  · right
    rcases Nat.lt_or_ge k miss.length with n | n
    · exact n
    · have m := Nat.mul_le_mul_right x n
      omega

/-- Sum of one plus the uncovered count between successive matching records. -/
def ramp (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ramp start n + (start+n+1)

theorem ramp_mass (start len : Nat) :
    2*ramp start len = len*len + 2*(len*start) + len := by
  induction len with
  | zero => simp [ramp]
  | succ n ih =>
    simp only [ramp,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

/-- The square of the inter-record gap and its product with the final
deficit are both paid for by the actual integer uncovered-site ledger. -/
theorem ramp_charges (start len finish : Nat) (final_cap : finish ≤ start+len) :
    len*len ≤ 2*ramp start len ∧ len*finish ≤ 2*ramp start len := by
  have m := Nat.mul_le_mul_left len final_cap
  rw [Nat.mul_add] at m
  rw [ramp_mass]
  omega

end Erdos41.FourSumDeficitLedger
#print axioms Erdos41.FourSumDeficitLedger.counts
#print axioms Erdos41.FourSumDeficitLedger.split
#print axioms Erdos41.FourSumDeficitLedger.excess
#print axioms Erdos41.FourSumDeficitLedger.ramp_mass
#print axioms Erdos41.FourSumDeficitLedger.ramp_charges

