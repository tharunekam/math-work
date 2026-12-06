import JoinedSlices
import Prepared4

namespace W844MiddlePartitions4.Joined

open H2MiddleRange H2EasyI W844MiddleExact Prepared

/-- Combine the two sign masks already cached in this prepared prime row. -/
noncomputable def piece (mask positive negative w a b A S : ℕ) : ℤ :=
  let u := cut w a b (A+S)
  let v := cut w a b A
  let project := fun n => target w n - A
  W844.JoinedSlices.joined chunkExact 524286 mask S
    ((cutCountE positive a u : ℤ) - cutCountE negative a u)
    ((ivalA positive u v).reverse.map project) ((ivalA negative u v).reverse.map project)

theorem piece_eq (mask positive negative w a b A S : ℕ) :
    piece mask positive negative w a b A S =
      (pieceSlices mask positive w a b A S : ℤ) - pieceSlices mask negative w a b A S := by
  unfold piece pieceSlices
  have spec (m n : ℕ) (bound : n ≤ 524286) :
      chunkExact m n = W844.PrefixSlices.rank m n := chunk_rank m n bound
  let u := cut w a b (A+S)
  let v := cut w a b A
  have transported := W844.JoinedSlices.joined_weighted chunkExact 524286 spec mask S
    (cutCountE positive a u) (cutCountE negative a u) (fun n => target w n - A)
    (ivalA positive u v) (ivalA negative u v) (chunkExact_zero mask)
  simp only [W844.PrefixSlices.weighted_correct chunkExact 524286 spec] at transported
  simp only [W844MiddlePartitions4.Slices.weighted_correct chunkExact 524286 chunk_rank]
  exact transported

noncomputable def evaluate (y A S : ℕ) : List PrimeRow → ℕ → ℤ
  | [], _ => 0
  | row :: rest, mask =>
    if Nat.ble (row.quotient / (2*A+1)) row.prime then 0 else
      let part := if 17 ≤ row.prime then
        piece mask row.positive row.negative row.quotient row.lower (y+1) A S else 0
      let phase := (A + (row.prime+1)/2) % row.prime
      part + evaluate y A S rest (mask &&& (row.pattern >>> phase))

theorem evaluate_eq (y A S : ℕ) (rows : List PrimeRow) (mask : ℕ) :
    evaluate y A S rows mask = Prepared.evaluate y A S rows mask := by
  induction rows generalizing mask with
  | nil => rfl
  | cons row rest ih => simp only [evaluate, Prepared.evaluate, piece_eq, ih]

noncomputable def many (y S : ℕ) (rows : List PrimeRow) (initial : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, A => evaluate y A S rows initial + many y S rows initial n (A+S)

theorem many_eq (y S : ℕ) (rows : List PrimeRow) (initial n A : ℕ) :
    many y S rows initial n A = Prepared.many y S rows initial n A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => simp only [many, Prepared.many, evaluate_eq, ih]

open W844Large4

noncomputable def run (S n A : ℕ) : ℤ :=
  many 31110 S (Prepared.rows 30110134441897 31110 S PLm NLm MLm RLm) (2^S-1) n A

theorem run_eq (S n A : ℕ) : run S n A = runL S n A := by
  unfold run
  rw [many_eq]
  exact Prepared.run_eq S n A

end W844MiddlePartitions4.Joined

#print axioms W844MiddlePartitions4.Joined.piece_eq
#print axioms W844MiddlePartitions4.Joined.evaluate_eq
#print axioms W844MiddlePartitions4.Joined.run_eq
