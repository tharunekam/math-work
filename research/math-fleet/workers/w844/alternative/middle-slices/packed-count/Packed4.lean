import OMAReductions.W844PackedCountFilter
import OMAReductions.W844PackedShared
import OMAReductions.W844Prepared4

/-!
# Prepared endpoint 4 evaluation with packed population counts

The signed prefix sum and shared prime rows follow
the segmented construction of @tushargupta-hy and the W844 endpoint refinements.
The population count combines adjacent fields in five stages.
-/

namespace W844MiddlePartitions4.Packed

open W844MiddleExact H2EasyI H2MiddleRange Prepared

/-- Packed addition counts every bounded physical word. The original evaluator handles larger inputs. -/
noncomputable def population (z length : ℕ) : ℕ :=
  if length ≤ 524286 then W844.PackedCount.shared32 ((length+31)/32) z % 4294967295
  else H1P2E.ecnt z length

theorem population_eq {z length : ℕ} (hz : z < 2^length) :
    population z length = H1P2E.ecnt z length := by
  unfold population
  split_ifs with hs
  · rw [W844.PackedCount.shared_eq]
    exact (W844.PackedCount.count_filter hz hs).trans (H1P2E.ecnt_spec hz hs le_rfl).symm
  · rfl

noncomputable def count (mask length : ℕ) : ℕ :=
  Bool.rec (population (Nat.mod mask (Nat.pow 2 length)) length) 0 (Nat.beq length 0)

theorem count_eq : count = chunkExact := by
  funext mask length
  unfold count chunkExact
  rw [population_eq (Nat.mod_lt mask (Nat.two_pow_pos length))]

/-- Evaluate the signed-prefix machinery for one sign using packed additions. -/
noncomputable def piece (mask entries quotient lower upper start width : ℕ) : ℕ :=
  let low := cut quotient lower upper (start + width)
  let high := cut quotient lower upper start
  Slices.weighted count 524286 mask width (cutCountE entries lower low)
    (fun n => target quotient n - start) (ivalA entries low high)

theorem piece_eq (mask entries quotient lower upper start width : ℕ) :
    piece mask entries quotient lower upper start width =
      pieceSlices mask entries quotient lower upper start width := by
  unfold piece pieceSlices
  rw [count_eq]

/-- Process the prepared prime rows in a single segment. -/
noncomputable def evaluate (y A S : ℕ) : List PrimeRow → ℕ → ℤ
  | [], _ => 0
  | row :: rest, mask =>
    if Nat.ble (row.quotient / (2*A+1)) row.prime then 0 else
      let part := if 17 ≤ row.prime then
        (piece mask row.positive row.quotient row.lower (y+1) A S : ℤ) -
          piece mask row.negative row.quotient row.lower (y+1) A S else 0
      let phase := (A + (row.prime+1)/2) % row.prime
      part + evaluate y A S rest (mask &&& (row.pattern >>> phase))

theorem evaluate_eq (y A S : ℕ) (rows : List PrimeRow) (mask : ℕ) :
    evaluate y A S rows mask = Prepared.evaluate y A S rows mask := by
  induction rows generalizing mask with
  | nil => rfl
  | cons row rest ih => simp only [evaluate, Prepared.evaluate, piece_eq, ih]

/-- Sum consecutive segments of one width with shared prime data. -/
noncomputable def many (y S : ℕ) (rows : List PrimeRow) (initial : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, A => evaluate y A S rows initial + many y S rows initial n (A+S)

theorem many_eq (y S : ℕ) (rows : List PrimeRow) (initial n A : ℕ) :
    many y S rows initial n A = Prepared.many y S rows initial n A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => simp only [many, Prepared.many, evaluate_eq, ih]

open W844Large4

/-- Exact signed middle-sum changes over consecutive segments. -/
noncomputable def run (S n A : ℕ) : ℤ :=
  many 31110 S (Prepared.rows 30110134441897 31110 S PLm NLm MLm RLm) (2^S-1) n A

theorem run_eq (S n A : ℕ) : run S n A = runL S n A := by
  unfold run
  rw [many_eq]
  exact Prepared.run_eq S n A

end W844MiddlePartitions4.Packed

#print axioms W844MiddlePartitions4.Packed.count_eq
#print axioms W844MiddlePartitions4.Packed.evaluate_eq
#print axioms W844MiddlePartitions4.Packed.run_eq
