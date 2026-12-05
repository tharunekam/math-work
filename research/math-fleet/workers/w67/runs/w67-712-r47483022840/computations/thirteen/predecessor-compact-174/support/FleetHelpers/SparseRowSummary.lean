import FleetHelpers.PackedDual
import FleetHelpers.DegreeCertificate

namespace FleetHelpers.SparseRowSummary

open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.DegreeCertificate FleetHelpers.PackedLinear FleetHelpers.PackedDual

/-- Positional weight of a single coefficient. -/
def place (base : Nat) : Nat → Int
  | 0 => 1
  | j + 1 => (base : Int) * place base j

/-- Sum of the positional weights on a sparse list of indices. -/
def supportKey (base : Nat) (q : List Nat) (v : Int) : Int :=
  (q.map (fun i => place base i * v)).sum

def support (n : Nat) (q : List Nat) : List Nat :=
  (List.range n).filter (fun i => decide (i ∈ q))

def geometric (base : Nat) : Nat → Int
  | 0 => 0
  | n+1 => 1 + (base : Int) * geometric base n

private theorem encode_snoc (base : Nat) (xs : List Int) (v : Int) :
    encode base (xs ++ [v]) = encode base xs + place base xs.length * v := by
  induction xs with
  | nil => simp [encode, place]
  | cons a xs ih =>
    simp only [List.cons_append, encode, ih, List.length_cons, place, Int.mul_add,
      Int.mul_assoc, Int.add_assoc]

private theorem norm_snoc (xs : List Int) (v : Int) :
    norm (xs ++ [v]) = norm xs + v.natAbs := by
  induction xs with
  | nil => simp [norm]
  | cons a xs ih => simp [norm, ih, Nat.add_assoc]

private theorem indicator_key (base n : Nat) (q : List Nat) (v : Int) :
    encode base ((List.range n).map (fun i => if i ∈ q then v else 0)) =
      supportKey base (support n q) v := by
  induction n with
  | zero => simp [support, supportKey, encode]
  | succ n ih =>
    by_cases h : n ∈ q
    · simpa [List.range_succ, support, supportKey, h, encode_snoc] using
        congrArg (fun x : Int => x + place base n * v) ih
    · simpa [List.range_succ, support, supportKey, h, encode_snoc] using ih

private theorem indicator_norm (n : Nat) (q : List Nat) (v : Int) :
    norm ((List.range n).map (fun i => if i ∈ q then v else 0)) =
      (support n q).length * v.natAbs := by
  induction n with
  | zero => simp [support, norm]
  | succ n ih =>
    by_cases h : n ∈ q
    · simpa [List.range_succ, support, h, norm_snoc, Nat.add_mul] using
        congrArg (fun x : Nat => x + v.natAbs) ih
    · simpa [List.range_succ, support, h, norm_snoc] using ih

private theorem encode_entry (base i : Nat) (v : Int) :
    encode base (entry i v) = place base i * v := by
  induction i with
  | zero => simp [entry, encode, place]
  | succ i ih =>
    have h : entry (i+1) v = 0 :: entry i v := by simp [entry, List.replicate_succ]
    rw [h]
    simp [encode, ih, place, Int.mul_assoc]

private theorem norm_entry (i : Nat) (v : Int) :
    norm (entry i v) = v.natAbs := by
  induction i with
  | zero => simp [entry, norm]
  | succ i ih =>
    have h : entry (i+1) v = 0 :: entry i v := by simp [entry, List.replicate_succ]
    rw [h]
    simp [norm, ih]

private theorem encode_replicate (base n : Nat) (v : Int) :
    encode base (List.replicate n v) = v * geometric base n := by
  induction n with
  | zero => simp [geometric, encode]
  | succ n ih =>
    simp [List.replicate_succ, geometric, encode, ih, Int.mul_add, Int.mul_left_comm]

private theorem norm_replicate (n : Nat) (v : Int) :
    norm (List.replicate n v) = n * v.natAbs := by
  induction n with
  | zero => simp [norm]
  | succ n ih => simp [List.replicate_succ, norm, ih, Nat.add_mul, Nat.add_comm]

theorem describe_lower (base i : Nat) :
    describe base (lowerRow i) = ⟨0, place base i, 1⟩ := by
  simp [describe, lowerRow, encode_entry, norm_entry]

theorem describe_upper (base i : Nat) :
    describe base (upperRow i) = ⟨1, -(place base i), 1⟩ := by
  simp [describe, upperRow, encode_entry, norm_entry]

theorem describe_budget (base n b : Nat) :
    describe base (budgetRow n b) = ⟨b, -(geometric base n), n⟩ := by
  simp [describe, budgetRow, encode_replicate, norm_replicate]

theorem describe_exact (base n b : Nat) :
    describe base (exactRow n b) = ⟨-(b : Int), geometric base n, n⟩ := by
  simp [describe, exactRow, encode_replicate, norm_replicate]

/-- The support equality permits using an externally enumerated sparse row;
the kernel still checks that it contains exactly the active in-range indices. -/
theorem describe_clause (base n : Nat) (q indices : List Nat) (h : support n q = indices) :
    describe base (clauseRow n q) = ⟨-1, supportKey base indices 1, indices.length⟩ := by
  simp [describe, clauseRow, indicator_key, indicator_norm, h]

theorem describe_degree (base n : Nat) (d : DegreeCut) (indices : List Nat)
    (h : support n d.star = indices) :
    describe base (degreeRow n d) =
      ⟨(indices.length : Int) - d.minimum, supportKey base indices (-1), indices.length⟩ := by
  change (⟨((support n d.star).length : Int) - d.minimum, _, _⟩ : Summary) = _
  simp [degreeRow, indicator_key, indicator_norm, h]

end FleetHelpers.SparseRowSummary
