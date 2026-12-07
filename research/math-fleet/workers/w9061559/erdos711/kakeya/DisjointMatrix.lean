prelude
import Init.Data.Nat.Basic
import Init.NotationExtra

namespace BlockMass

/-- Sum over the first n natural indices. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

private theorem totalCongr (f g : Nat → Nat) (n : Nat) :
    (∀ i, i<n → f i=g i) → total f n = total g n := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [total, total, ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

private theorem totalZero (n : Nat) : total (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem totalAdd (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i+g i) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total (fun i => f i+g i) n + (f n + g n) = (total f n + f n) + (total g n + g n)
    rw [ih]
    simp only [Nat.add_left_comm, Nat.add_comm]

private theorem exchange (f : Nat → Nat → Nat) (m n : Nat) :
    total (fun i => total (f i) n) m = total (fun j => total (fun i => f i j) m) n := by
  induction m with
  | zero => exact (totalZero n).symm
  | succ m ih =>
    change total (fun i => total (f i) n) m + total (f m) n =
      total (fun j => total (fun i => f i j) m + f m j) n
    rw [totalAdd, ih]

private theorem totalBound (f : Nat → Nat) (n c : Nat) :
    (∀ i, i<n → f i ≤ c) → total f n ≤ n*c := by
  induction n with
  | zero => intro _; simp [total]
  | succ n ih =>
    intro h
    rw [total,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))) (h n (Nat.lt_succ_self n))

private theorem atMostOne (bit : Nat → Bool) (n : Nat) :
    (∀ i, i<n → ∀ j, j<n → bit i=true → bit j=true → i=j) →
    total (fun i => if bit i then 1 else 0) n ≤ 1 := by
  induction n with
  | zero => intro _; exact Nat.zero_le _
  | succ n ih =>
    intro unique
    cases hn : bit n with
    | false =>
      have old := ih (fun i hi j hj => unique i (Nat.lt_trans hi (Nat.lt_succ_self n))
        j (Nat.lt_trans hj (Nat.lt_succ_self n)))
      simpa [total, hn] using old
    | true =>
      have rest : total (fun i => if bit i then 1 else 0) n = 0 := by
        apply Eq.trans (totalCongr _ (fun _ => 0) n ?_) (totalZero n)
        intro i hi
        cases hv : bit i with
        | false => rfl
        | true => exact False.elim (Nat.ne_of_lt hi
            (unique i (Nat.lt_trans hi (Nat.lt_succ_self n)) n (Nat.lt_succ_self n) hv hn))
      simp [total, rest, hn]

private theorem sumLower (f : Nat → Nat) (n scale demand : Nat) :
    (∀ i, i<n → demand ≤ scale * f i) →
    n*demand ≤ scale * total f n := by
  induction n with
  | zero => intro _; simp [total]
  | succ n ih =>
    intro lower
    rw [Nat.succ_mul, total, Nat.mul_add]
    exact Nat.add_le_add (ih (fun i hi => lower i (Nat.lt_trans hi (Nat.lt_succ_self n))))
      (lower n (Nat.lt_succ_self n))

/-- Each of t disjoint blocks contains at least a 1/t share of the demand.
Therefore the w available positions meet the whole demand. -/
theorem disjointBlockCardinality (t w d : Nat) (positive : 0<t) (hit : Nat → Nat → Bool)
    (disjoint : ∀ j, j<w → ∀ a, a<t → ∀ b, b<t → hit a j=true → hit b j=true → a=b)
    (localMass : ∀ a, a<t → d ≤ t * total (fun j => if hit a j then 1 else 0) w) :
    d ≤ w := by
  let v (a j : Nat) : Nat := if hit a j then 1 else 0
  have lower := sumLower (fun a => total (v a) w) t t d localMass
  rw [exchange v t w] at lower
  have upper := totalBound (fun j => total (fun a => v a j) t) w 1 (by
    intro j hj
    exact atMostOne (fun a => hit a j) t (disjoint j hj))
  exact Nat.le_trans (Nat.le_of_mul_le_mul_left lower positive) (by simpa using upper)

#print axioms disjointBlockCardinality

end BlockMass
