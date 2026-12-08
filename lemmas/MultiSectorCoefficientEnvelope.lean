import Init

namespace MultiSectorCoefficientEnvelope

def plusProduct (A : Nat) (xs : List Nat) : Nat :=
  (xs.map (fun i => A ^ i + 1)).prod

def powerProduct (A : Nat) (xs : List Nat) : Nat :=
  (xs.map (fun i => A ^ i)).prod

theorem lower (A : Nat) (xs : List Nat) : powerProduct A xs ≤ plusProduct A xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    exact Nat.mul_le_mul (Nat.le_succ _) ih

private theorem prod_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.prod = ys.prod := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap a b xs => simp [Nat.mul_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- If the next power is at least A times the previous cutoff, the ratio bound
survives multiplication by its plus factor. Here c = A - 2. -/
private theorem extend {c y m P Q : Nat} (hm : 0 < m) (hy : y * (c + 2) ≤ m)
    (ht : c * m * P ≤ (c * m + 1) * Q) :
    c * y * ((m + 1) * P) ≤ (c * y + 1) * (m * Q) := by
  have cross : y * ((c+1)*m+1) ≤ m*m := calc
    y * ((c+1)*m+1) ≤ y * ((c+1)*m+m) := Nat.mul_le_mul_left _ (by omega)
    _ = (y * (c+2)) * m := by
      simp only [Nat.mul_assoc, show c+2=(c+1)+1 by omega, Nat.add_mul, Nat.one_mul]
    _ ≤ m * m := Nat.mul_le_mul_right _ hy
  have step : y * (m+1) * (c*m+1) ≤ (c*y+1)*m*m := calc
    _ = c*y*m*m + y*((c+1)*m+1) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; ac_rfl
    _ ≤ c*y*m*m + m*m := Nat.add_le_add_left cross _
    _ = _ := by simp only [Nat.add_mul, Nat.one_mul]
  apply Nat.le_of_mul_le_mul_left (c := m) _ hm
  calc
    m * (c*y*((m+1)*P)) = y*(m+1)*(c*m*P) := by ac_rfl
    _ ≤ y*(m+1)*((c*m+1)*Q) := Nat.mul_le_mul_left _ ht
    _ = (y*(m+1)*(c*m+1))*Q := by ac_rfl
    _ ≤ ((c*y+1)*m*m)*Q := Nat.mul_le_mul_right _ step
    _ = m*((c*y+1)*(m*Q)) := by ac_rfl

/-- For every i in a strictly increasing list with k < i, the product of
(1 + A^(-i)) is at most 1 + 1 / ((A-2) A^k). -/
private theorem tail_bound {A : Nat} (hA : 3 ≤ A) (xs : List Nat)
    (sorted : xs.Pairwise (· < ·)) (k : Nat) (hk : ∀ i ∈ xs, k < i) :
    ((A-2) * A^k) * plusProduct A xs ≤ ((A-2) * A^k + 1) * powerProduct A xs := by
  induction xs generalizing k with
  | nil => simp [plusProduct, powerProduct]
  | cons i xs ih =>
    obtain ⟨hfirst, rest⟩ := List.pairwise_cons.mp sorted
    have hi := hk i (List.mem_cons_self ..)
    have step := Nat.pow_le_pow_right (n := A) (by omega) (show k+1 ≤ i by omega)
    rw [Nat.pow_succ] at step
    have hclosed : A^k * (A-2+2) ≤ A^i := by rwa [Nat.sub_add_cancel (by omega)]
    exact extend (Nat.pow_pos (by omega)) hclosed (ih rest i hfirst)

/-- The tail estimate for arbitrary order, with all exponents greater than k. -/
theorem tail_envelope {A : Nat} (hA : 3 ≤ A) (k : Nat) (xs : List Nat) (hd : xs.Nodup)
    (hpos : ∀ i ∈ xs, k < i) :
    ((A-2) * A^k) * plusProduct A xs ≤ ((A-2) * A^k + 1) * powerProduct A xs := by
  let le := fun (a b : Nat) => decide (a ≤ b)
  have hp := List.mergeSort_perm xs le
  have sorted := List.pairwise_mergeSort (le := le)
    (by intro a b c; simp [le]; omega) (by intro a b; simp [le]; omega) xs
  have strict : (xs.mergeSort le).Pairwise (· < ·) :=
    (sorted.and (hp.nodup_iff.mpr hd)).imp (by intro a b h; simp [le] at h; omega)
  have raw := tail_bound hA _ strict k (fun i hi => hpos i (hp.mem_iff.mp hi))
  have plus : plusProduct A (xs.mergeSort le) = plusProduct A xs :=
    prod_perm (hp.map _)
  have power : powerProduct A (xs.mergeSort le) = powerProduct A xs :=
    prod_perm (hp.map _)
  simpa only [plus, power] using raw

/-- Uniform coefficient bound for an arbitrary set of distinct positive exponents. -/
theorem envelope {A : Nat} (hA : 3 ≤ A) (xs : List Nat) (hd : xs.Nodup)
    (hpos : ∀ i ∈ xs, 0 < i) :
    (A-2) * plusProduct A xs ≤ (A-1) * powerProduct A xs := by
  simpa only [Nat.pow_zero, Nat.mul_one, show A-2+1=A-1 by omega] using
    tail_envelope hA 0 xs hd hpos

end MultiSectorCoefficientEnvelope
