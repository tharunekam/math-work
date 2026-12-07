import BandDomination

namespace Fleet687.Rosser

variable {ι : Type*}

private theorem forward_mono (stop : Bool) (gate : Gate) (charge : ι → ℕ) (v : ι → ℝ)
    (nonneg : ∀ p, 0≤v p) {f g : Bool → ℕ → ℝ} (bounded : ∀ p n, f p n≤g p n)
    (xs : List ι) (parity : Bool) (cost : ℕ) :
    forward stop gate charge v f xs parity cost ≤ forward stop gate charge v g xs parity cost := by
  induction xs generalizing parity cost with
  | nil => exact bounded parity cost
  | cons p rest ih =>
    simp only [forward]
    apply add_le_add (ih parity cost)
    split
    · exact le_refl _
    · exact mul_le_mul_of_nonneg_left (ih (!parity) (cost+charge p)) (nonneg p)

private theorem forward_scale (stop : Bool) (gate : Gate) (charge : ι → ℕ) (v : ι → ℝ)
    (f : Bool → ℕ → ℝ) (scale : ℝ) (xs : List ι) (parity : Bool) (cost : ℕ) :
    forward stop gate charge v (fun p n => scale*f p n) xs parity cost =
      scale*forward stop gate charge v f xs parity cost := by
  induction xs generalizing parity cost with
  | nil => rfl
  | cons p rest ih =>
    simp only [forward, ih]
    split <;> ring

/-- The positive real recurrence for one charged band. It bounds the full
normalized alternating-sieve error, including the actual unprocessed lower
bands and the actual incoming parity and charge. -/
theorem one_band_recurrence [DecidableEq ι] (stop : Bool) (gate : Gate) (charge : ι → ℕ)
    (v : ι → ℝ) (c : ℕ) (ps later : List ι) (flat : ∀ p ∈ ps, charge p=c)
    (distinct : ps.Nodup) (parity : Bool) (cost cutRank : ℕ)
    (first : FirstHit (bandHit stop gate parity cost c) cutRank)
    {S : ℝ} (positive : ∀ p, 0≤v p ∧ v p<1) (mass : ∑ p ∈ ps.toFinset, v p ≤ S)
    (small : S<1) (finish : Bool → ℕ → ℝ) (finishPos : ∀ p n, 0≤finish p n)
    (laterBound : ∀ p n, boundary stop gate charge v later p n / remaining v later ≤ finish p n) :
    boundary stop gate charge v (ps++later) parity cost / remaining v (ps++later) ≤
      (S^cutRank / cutRank.factorial +
        ∑ k ∈ Finset.range (ps.toFinset.card+1), (S^k / k.factorial) *
          (if ∀ i : Fin k, bandHit stop gate parity cost c (i.val+1)=false then
             finish (afterSelections parity k) (cost+k*c) else 0)) * (1/(1-S)) := by
  classical
  let F := forward stop gate charge v finish ps parity cost
  let A := boundary stop gate charge v ps parity cost
  let B := boundary stop gate charge v later
  let u := remaining v ps
  let w := remaining v later
  have up : 0<u := remaining_positive v (fun p => (positive p).2) ps
  have wp : 0<w := remaining_positive v (fun p => (positive p).2) later
  have bound (p : Bool) (n : ℕ) : B p n ≤ w*finish p n := by
    simpa only [mul_comm w] using (div_le_iff₀ wp).mp (laterBound p n)
  have next : forward stop gate charge v B ps parity cost ≤ w*F := by
    exact (forward_mono stop gate charge v (fun p => (positive p).1) bound ps parity cost).trans_eq
      (forward_scale stop gate charge v finish w ps parity cost)
  have normalized : boundary stop gate charge v (ps++later) parity cost /
      remaining v (ps++later) ≤ A/u + F/u := by
    rw [boundary_forward_append, remaining_append]
    apply (div_le_iff₀ (mul_pos up wp)).mpr
    change A*w + forward stop gate charge v B ps parity cost ≤ (A/u+F/u)*(u*w)
    calc
      _ ≤ A*w+w*F := add_le_add_left next _
      _ = _ := by field_simp [up.ne']; ring
  have Fpos : 0≤F := by
    have zero := forward_scale stop gate charge v finish 0 ps parity cost
    simp only [zero_mul] at zero
    have comp := forward_mono stop gate charge v (fun p => (positive p).1)
      (f:=fun _ _ => 0) (g:=finish) finishPos ps parity cost
    simpa only [zero] using comp
  have weight : weightSum v (ps++[])≤S := by
    simp only [List.append_nil]
    rw [weightSum_eq_prime_sum v ps distinct]
    exact mass
  have inv : 1/u ≤ 1/(1-S) := prefix_inverse_bound v
    (fun p => ⟨(positive p).1,(positive p).2.le⟩) ps [] weight small
  have firstCut := cut_band_bound stop gate charge v c ps flat distinct parity cost cutRank
    first positive mass small
  have transfer := forward_band_bound stop gate charge v finish c ps flat distinct parity cost
    (fun p => (positive p).1) mass finishPos
  have chargeNext := (mul_le_mul_of_nonneg_left inv Fpos).trans
    (mul_le_mul_of_nonneg_right transfer (one_div_nonneg.mpr (sub_nonneg.mpr small.le)))
  calc
    _ ≤ A/u+F/u := normalized
    _ ≤ _ := by rw [add_mul]; exact add_le_add firstCut (by simpa only [div_eq_mul_inv,one_mul] using chargeNext)

end Fleet687.Rosser

#print axioms Fleet687.Rosser.one_band_recurrence
