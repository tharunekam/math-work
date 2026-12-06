import OMAReductions.W844PackedRankIndex
import OMAReductions.W844Prepared4

/-! Shared arithmetic prime-rank indices for dense groups of signed E4 prefix
queries. The segmented arithmetic is due to @tushargupta-hy. The registered
target comes from @VestigeClub's reduction of Khai-Hoan Nguyen-Dang's
counterexample. -/

namespace W844MiddlePartitions4.Indexed

open W844.PackedCount.RankWord W844MiddleExact H2EasyI H2MiddleRange Prepared

structure Plan where
  whole : ℕ
  ends : List ℕ

private def plan (B quotient lower upper start width : ℕ) : Plan :=
  let low := cut quotient lower upper (start+width)
  let high := cut quotient lower upper start
  ⟨cutCountE B lower low, (ivalA B low high).map (fun n => target quotient n - start)⟩

private def size (p : Plan) : ℕ := p.ends.length + if p.whole = 0 then 0 else 1

private noncomputable def sparse (mask width : ℕ) (p : Plan) : ℕ :=
  Slices.weighted chunkExact 524286 mask width p.whole id p.ends

private theorem sparse_eq (mask B quotient lower upper start width : ℕ) :
    sparse mask width (plan B quotient lower upper start width) =
      pieceSlices mask B quotient lower upper start width := by
  unfold sparse plan pieceSlices
  simp only [Slices.weighted_correct chunkExact 524286 chunk_rank, id,
    List.map_map, Function.comp_def]

private noncomputable def lookup (width mask : ℕ) (table : Index) (n : ℕ) : ℕ :=
  if n ≤ width ∧ width ≤ 524286 then rank table mask n else chunkExact mask n

private theorem lookup_eq (width mask n : ℕ) :
    lookup width mask (index ((width+31)/32) mask) n = chunkExact mask n := by
  unfold lookup
  split_ifs with h
  · obtain ⟨hn, hwidth⟩ := h
    rw [rank_eq _ _ _ (by omega) (by omega), chunk_rank _ _ (by omega)]
    unfold Slices.rank
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases mask.testBit i <;> rfl
  · rfl

private noncomputable def dense (mask width : ℕ) (table : Index) (p : Plan) : ℕ :=
  let value := lookup width mask table
  p.whole * value width + (p.ends.map value).sum

private theorem dense_eq (mask width : ℕ) (p : Plan) :
    dense mask width (index ((width+31)/32) mask) p = sparse mask width p := by
  have same : lookup width mask (index ((width+31)/32) mask) = chunkExact mask :=
    funext (lookup_eq width mask)
  unfold dense sparse
  simp only [same, Slices.weighted_correct chunkExact 524286 chunk_rank, id]

private noncomputable def signed (mask width : ℕ) (pos neg : Plan) : ℤ :=
  if 64 ≤ size pos + size neg then
    let table := index ((width+31)/32) mask
    (dense mask width table pos : ℤ) - dense mask width table neg
  else (sparse mask width pos : ℤ) - sparse mask width neg

private theorem signed_eq (mask width : ℕ) (pos neg : Plan) :
    signed mask width pos neg = (sparse mask width pos : ℤ) - sparse mask width neg := by
  unfold signed
  split_ifs <;> simp only [dense_eq]

noncomputable def evaluate (y A S : ℕ) : List PrimeRow → ℕ → ℤ
  | [], _ => 0
  | r :: rest, mask =>
    if Nat.ble (r.quotient/(2*A+1)) r.prime then 0 else
      let part := if 17 ≤ r.prime then
        signed mask S (plan r.positive r.quotient r.lower (y+1) A S)
          (plan r.negative r.quotient r.lower (y+1) A S) else 0
      let phase := (A+(r.prime+1)/2)%r.prime
      part + evaluate y A S rest (mask &&& (r.pattern >>> phase))

theorem evaluate_eq (y A S : ℕ) (rows : List PrimeRow) (mask : ℕ) :
    evaluate y A S rows mask = Prepared.evaluate y A S rows mask := by
  induction rows generalizing mask with
  | nil => rfl
  | cons row rest ih => simp only [evaluate, Prepared.evaluate, signed_eq, sparse_eq, ih]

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

end W844MiddlePartitions4.Indexed

#print axioms W844MiddlePartitions4.Indexed.evaluate_eq
#print axioms W844MiddlePartitions4.Indexed.run_eq
