import GhostHOneStepCandidate

/- Source module: TriangleEvaluator -/
section
noncomputable section
namespace WastlundTriangleEvaluator

def height (n k i : ℕ) : ℂ := ((n-k+i : ℕ) : ℂ)
def pivot (m n k i j : ℕ) (z : ℂ) : ℂ :=
  ((m-j:ℕ):ℂ)*height n k i-((i-j:ℕ):ℂ)*z
def side (m i j : ℕ) (z : ℂ) : ℂ := ((i-j+1:ℕ):ℂ)*((m-j:ℕ):ℂ)*z
def corner (m n k i j : ℕ) : ℂ := ((m-j:ℕ):ℂ)*height n k i

/-- Nonzero pivots on the catalog disk. This calculation is from Artnoage's
proposed reduction #172896, file blob 2179c94aa0dc5e15c9e902b785911eceafad4a45. -/
theorem rec_denom_ne_zero {k m n i j : ℕ} {z : ℂ}
    (hk : 0 < k) (hkm : k ≤ m) (hkn : k ≤ n) (hi : i ≤ k) (hji : j < i)
    (hz : ‖z‖ < ((m : ℝ) * n) / k) :
    (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) ≠ 0 := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hij_pos : (0 : ℝ) < ((i - j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hji)
  have h1 : ((i - j : ℕ) : ℝ) * ‖z‖ < ((i - j : ℕ) : ℝ) * (((m : ℝ) * n) / k) :=
    mul_lt_mul_of_pos_left hz hij_pos
  have h2 : ((i - j : ℕ) : ℝ) * (((m : ℝ) * n) / k) ≤ ((m - j : ℕ) : ℝ) * ((n - k + i : ℕ) : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ hkR]
    have hjm : j ≤ m := le_trans hji.le (le_trans hi hkm)
    have hcast_ij : ((i - j : ℕ) : ℝ) = (i : ℝ) - j := Nat.cast_sub hji.le
    have hcast_mj : ((m - j : ℕ) : ℝ) = (m : ℝ) - j := Nat.cast_sub hjm
    have hcast_nki : ((n - k + i : ℕ) : ℝ) = (n : ℝ) - k + i := by
      rw [Nat.cast_add, Nat.cast_sub hkn]
    rw [hcast_ij, hcast_mj, hcast_nki]
    have hkmR : (0 : ℝ) ≤ (m : ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hkm)
    have hknR : (0 : ℝ) ≤ (n : ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hkn)
    have hiR : (0 : ℝ) ≤ (k : ℝ) - i := sub_nonneg.mpr (Nat.cast_le.mpr hi)
    have hjR : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hdiff : ((m : ℝ) - j) * ((n : ℝ) - k + i) * k - ((i : ℝ) - j) * ((m : ℝ) * n) =
        (j : ℝ) * n * (m - k) + ((k : ℝ) - i) * m * (n - k) + k * j * (k - i) := by ring
    have hnn : 0 ≤ (j : ℝ) * n * (m - k) + ((k : ℝ) - i) * m * (n - k) + k * j * (k - i) := by
      positivity
    linarith
  intro hzero
  have heq : (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ)) = ((i - j : ℕ) : ℂ) * z :=
    sub_eq_zero.mp hzero
  have hnorm := congrArg norm heq
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast] at hnorm
  linarith

/-- One row of scalar divisions. The values past the row's diagonal are
irrelevant; a required output uses only earlier entries in its own triangle. -/
def row (m n k i : ℕ) (z : ℂ) (prev : ℕ → ℂ) : ℕ → ℂ
  | 0 => (height n k i * prev 0) / pivot m n k i 0 z
  | j+1 =>
    if j+1=i then (z*row m n k i z prev j + height n k i * prev j) / height n k i
    else (height n k i * prev (j+1) + (side m i (j+1) z * row m n k i z prev j +
      corner m n k i (j+1) * prev j)) / pivot m n k i (j+1) z

/-- The deterministic triangular evaluation anchored at L₀₀=1. -/
def evaluate (m n k : ℕ) (z : ℂ) : ℕ → ℕ → ℂ
  | 0 => fun _ => 1
  | i+1 => row m n k (i+1) z (evaluate m n k z i)

def off (k m n : ℕ) (z : ℂ) (L : ℕ → ℕ → ℂ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
    pivot m n k i j z * L i j = height n k i * L (i-1) j +
      if j=0 then 0 else side m i j z * L i (j-1) + corner m n k i j * L (i-1) (j-1)

def diagonal (k n : ℕ) (z : ℂ) (L : ℕ → ℕ → ℂ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ k →
    height n k i * L i i = z*L i (i-1)+height n k i * L (i-1) (i-1)

/-- Every array satisfying the original cleared equations agrees with the
explicit evaluation throughout the feasible triangle, not just at its tip. -/
theorem agrees {k m n : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) (L : ℕ → ℕ → ℂ) (h0 : L 0 0=1)
    (ho : off k m n z L) (hd : diagonal k n z L) :
    ∀ i : ℕ, i ≤ k → ∀ j : ℕ, j ≤ i → evaluate m n k z i j = L i j := by
  intro i
  induction i with
  | zero =>
    intro hi j hj
    have hj' : j=0 := by omega
    subst j
    exact h0.symm
  | succ i prev =>
    intro hi j
    have hprev := prev (by omega : i ≤ k)
    have step : ∀ t : ℕ, t ≤ i+1 →
        row m n k (i+1) z (evaluate m n k z i) t = L (i+1) t := by
      intro t
      induction t with
      | zero =>
        intro _
        rw [row,hprev 0 (Nat.zero_le _)]
        have hp : pivot m n k (i+1) 0 z ≠ 0 := rec_denom_ne_zero hk hm hn hi (Nat.zero_lt_succ _) hz
        apply (div_eq_iff hp).mpr
        rw [mul_comm (L (i+1) 0) (pivot m n k (i+1) 0 z)]
        have h := ho (i+1) (by omega) hi 0 (by omega)
        simpa using h.symm
      | succ t curr =>
        intro ht
        have low := curr (by omega : t ≤ i+1)
        by_cases eq : t=i
        · subst t
          rw [row,if_pos rfl,low,hprev i le_rfl]
          have hp : height n k (i+1) ≠ 0 := by
            unfold height
            exact_mod_cast (show n-k+(i+1) ≠ 0 by omega)
          apply (div_eq_iff hp).mpr
          have h := hd (i+1) (by omega) hi
          rw [mul_comm (L _ _) (height n k (i+1))]
          simpa only [Nat.add_sub_cancel] using h.symm
        · have lt : t+1 < i+1 := by omega
          rw [row,if_neg (show t+1 ≠ i+1 by omega),low,hprev (t+1) (by omega),hprev t (by omega)]
          have hp : pivot m n k (i+1) (t+1) z ≠ 0 := rec_denom_ne_zero hk hm hn hi lt hz
          apply (div_eq_iff hp).mpr
          rw [mul_comm (L _ _) (pivot m n k (i+1) (t+1) z)]
          have h := ho (i+1) (by omega) hi (t+1) lt
          simpa using h.symm
    exact step j

end WastlundTriangleEvaluator
end
end

/- Source module: QueueOccupationRow -/
section
noncomputable section
open scoped BigOperators
namespace WastlundQueueOccupationRow

/-- The discounted rate when r+1 particles are alive. -/
def rate (nu : ℕ) (t : ℂ) (r : ℕ) : ℂ :=
  (nu:ℂ)+((r:ℂ)+1)-((r:ℂ)+1)*t

/-- Finite backward substitution through the positive-population states. -/
def descend (nu : ℕ) (t : ℂ) (e : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | length+1, r => (e r+((r:ℂ)+1+1)*descend nu t e length (r+1))/rate nu t r

def occupations (n nu : ℕ) (t : ℂ) (e : ℕ → ℂ) (r : ℕ) : ℂ :=
  descend nu t e (n-r) r

theorem outside {n r : ℕ} (hr : n ≤ r) (nu : ℕ) (t : ℂ) (e : ℕ → ℂ) :
    occupations n nu t e r = 0 := by
  simp [occupations, Nat.sub_eq_zero_of_le hr, descend]

theorem flow {n r : ℕ} (hr : r < n) (nu : ℕ) (t : ℂ) (e : ℕ → ℂ)
    (h : rate nu t r ≠ 0) :
    rate nu t r * occupations n nu t e r =
      e r+((r:ℂ)+1+1)*occupations n nu t e (r+1) := by
  unfold occupations
  have hd : n-r = (n-(r+1))+1 := by omega
  rw [hd, descend, mul_comm (rate nu t r), div_mul_cancel₀ _ h]

/-- Absorption at zero has incoming flux u₀ at all horizon rates, including zero. -/
def endpoint (nu : ℕ) (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => u 0
  | r+1 => (nu:ℂ)*u r

def price (n k i : ℕ) (z : ℂ) : ℂ := z / ((n-k+i:ℕ):ℂ)

/-- The equality of this queue rate with the original nonzero pivot uses only
the reindexing j=i-(r+1). -/
theorem pivotOnDisk {m n k i r : ℕ} {z : ℂ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (hi : i ≤ k) (hr : r < i) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    rate (m-i) (price n k i z) r ≠ 0 := by
  let j := i-(r+1)
  have hj : j < i := by dsimp [j]; omega
  have h₁ : m-j = m-i+(r+1) := by dsimp [j]; omega
  have h₂ : i-j=r+1 := by dsimp [j]; omega
  have hp := WastlundTriangleEvaluator.rec_denom_ne_zero hk hm hn hi hj hz
  rw [h₁,h₂,Nat.cast_add,Nat.cast_add,Nat.cast_one] at hp
  have hh : ((n-k+i : ℕ):ℂ) ≠ 0 := by exact_mod_cast (show n-k+i ≠ 0 by omega)
  intro he
  apply hp
  change ((m-i:ℕ):ℂ)+((r:ℂ)+1)-((r:ℂ)+1)*(z/((n-k+i:ℕ):ℂ))=0 at he
  field_simp [hh] at he
  linear_combination he

/-- Actual endpoint transforms, recursively from the single empty initial state. -/
def stages (m n k : ℕ) (z : ℂ) : ℕ → ℕ → ℂ
  | 0 => fun r => if r = 0 then 1 else 0
  | i+1 => endpoint (m-(i+1))
      (occupations (i+1) (m-(i+1)) (price n k (i+1) z) (stages m n k z i))

def unscaled (m n k : ℕ) (z : ℂ) (i : ℕ) : ℕ → ℂ :=
  occupations i (m-i) (price n k i z) (stages m n k z (i-1))

theorem stageFlow {m n k i r : ℕ} {z : ℂ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (hi : i ≤ k) (hr : r < i) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    rate (m-i) (price n k i z) r * unscaled m n k z i r =
      stages m n k z (i-1) r + ((r:ℂ)+1+1) * unscaled m n k z i (r+1) :=
  flow hr _ _ _ (pivotOnDisk hk hm hn hi hr hz)

end WastlundQueueOccupationRow
end
end

/- Source module: QueueDeathFlux -/
section
noncomputable section
namespace WastlundQueueDeathFlux
open WastlundQueueOccupationRow

/-- Death count is the number of particle births minus the number of survivors. -/
def mass (m n k : ℕ) (z : ℂ) (i d : ℕ) : ℂ :=
  if d ≤ i then stages m n k z i (i-d) else 0

theorem survivor_flux {m n k i r : ℕ} {z : ℂ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hr : r < i+1) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    rate (m-(i+1)) (price n k (i+1) z) r * stages m n k z (i+1) (r+1) =
      ((m-(i+1):ℕ):ℂ)*stages m n k z i r+
      ((r:ℂ)+1+1)*stages m n k z (i+1) (r+1+1) := by
  let a : ℂ := ((m-(i+1):ℕ):ℂ)
  let t := price n k (i+1) z
  let U := unscaled m n k z (i+1)
  have h := stageFlow (i:=i+1) (r:=r) hk hm hn hi hr hz
  change rate (m-(i+1)) t r*U r=stages m n k z i r+((r:ℂ)+1+1)*U (r+1) at h
  change rate (m-(i+1)) t r*(a*U r)=a*stages m n k z i r+((r:ℂ)+1+1)*(a*U (r+1))
  linear_combination a*h

theorem absorbing_flux (m n k i : ℕ) (z : ℂ) :
    ((m-(i+1):ℕ):ℂ)*stages m n k z (i+1) 0=stages m n k z (i+1) 1 := rfl

theorem outside_survivors (m n k : ℕ) (z : ℂ) (i r : ℕ) (h : i < r) :
    stages m n k z i r=0 := by
  cases i with
  | zero => simp [stages,show r ≠ 0 by omega]
  | succ i =>
    cases r with
    | zero => omega
    | succ r =>
      simp only [stages,endpoint]
      rw [outside (by omega : i+1 ≤ r)]
      simp

theorem noDeath (m n k i : ℕ) (z : ℂ) (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    ((m:ℂ)-((i:ℂ)+1)*price n k (i+1) z)*mass m n k z (i+1) 0 =
      ((m-(i+1):ℕ):ℂ)*mass m n k z i 0 := by
  have h := survivor_flux (i:=i) (r:=i) hk hm hn hi (by omega) hz
  rw [outside_survivors m n k z (i+1) (i+1+1) (by omega),mul_zero,add_zero] at h
  have e : ((m-(i+1):ℕ):ℂ)+((i:ℂ)+1)=(m:ℂ) := by
    rw [Nat.cast_sub (hi.trans hm),Nat.cast_add,Nat.cast_one]
    ring
  simpa only [mass,Nat.zero_le,if_true,Nat.sub_zero,rate,e] using h

/-- The uniform recurrence for positive death levels, including the corner
with no survivors. No extrapolation from positive survivor count is used. -/
theorem deathFlux {m n k i d : ℕ} {z : ℂ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hd : d+1 ≤ i+1) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    (((m-(d+1):ℕ):ℂ)-((i-d:ℕ):ℂ)*price n k (i+1) z)*mass m n k z (i+1) (d+1) =
      ((m-(i+1):ℕ):ℂ)*mass m n k z i (d+1)+
      (((i-d:ℕ):ℂ)+1)*mass m n k z (i+1) d := by
  by_cases he : d=i
  · subst d
    simpa [mass] using absorbing_flux m n k i z
  · let r := i-(d+1)
    have hr : r < i+1 := by dsimp [r]; omega
    have er : i-d=r+1 := by dsimp [r]; omega
    have ep : i+1-d=r+1+1 := by dsimp [r]; omega
    have eh : i+1-(d+1)=r+1 := by dsimp [r]; omega
    have ec : m-(i+1)+(r+1)=m-(d+1) := by dsimp [r]; omega
    have ec' : ((m-(i+1):ℕ):ℂ)+((r:ℂ)+1)=((m-(d+1):ℕ):ℂ) := by exact_mod_cast ec
    have h := survivor_flux (i:=i) (r:=r) hk hm hn hi hr hz
    simp only [rate,ec'] at h
    simp only [mass,if_pos hd,if_pos (show d+1 ≤ i by omega),if_pos (show d ≤ i+1 by omega),
      er,eh,ep,Nat.cast_add,Nat.cast_one]
    exact h

end WastlundQueueDeathFlux
end
end

/- Source module: QueueDeathReference -/
section
noncomputable section
namespace WastlundQueueDeathReference
open WastlundQueueDeathFlux WastlundQueueOccupationRow

/-- Complex contribution relative to the actual path on which no death occurred. -/
def Q (m n k : ℕ) (z : ℂ) (j d : ℕ) : ℂ := mass m n k z j d / mass m n k z j 0

theorem reference_ne {m n k : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hz : ‖z‖ < ((m:ℝ)*n)/k) (j : ℕ) (hj : j ≤ k) : mass m n k z j 0 ≠ 0 := by
  induction j with
  | zero => simp [mass,stages]
  | succ i ih =>
    have h := noDeath m n k i z hk hm.le hn hj hz
    have hsurv : ((m-(i+1):ℕ):ℂ) ≠ 0 := by exact_mod_cast (show m-(i+1) ≠ 0 by omega)
    intro he
    rw [he,mul_zero] at h
    exact (mul_ne_zero hsurv (ih (by omega))) h.symm

theorem base {m n k : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hz : ‖z‖ < ((m:ℝ)*n)/k) (j : ℕ) (hj : j ≤ k) : Q m n k z j 0=1 :=
  div_self (reference_ne hk hm hn hz j hj)

theorem recover {m n k : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hz : ‖z‖ < ((m:ℝ)*n)/k) (j d : ℕ) (hj : j ≤ k) :
    Q m n k z j d * mass m n k z j 0=mass m n k z j d :=
  div_mul_cancel₀ _ (reference_ne hk hm hn hz j hj)

theorem flux {m n k i d : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hj : i+1 ≤ k) (hd : d+1 ≤ i+1) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    (((m-(d+1):ℕ):ℂ)-((i-d:ℕ):ℂ)*price n k (i+1) z)*Q m n k z (i+1) (d+1) =
      ((m:ℂ)-((i:ℂ)+1)*price n k (i+1) z)*Q m n k z i (d+1)+
      (((i-d:ℕ):ℂ)+1)*Q m n k z (i+1) d := by
  have h := deathFlux hk hm.le hn hj hd hz
  have hr := noDeath m n k i z hk hm.le hn hj hz
  have he : (((m:ℂ)-((i:ℂ)+1)*price n k (i+1) z)*Q m n k z i (d+1))*
      mass m n k z (i+1) 0 = ((m-(i+1):ℕ):ℂ)*mass m n k z i (d+1) := by
    calc
      _ = Q m n k z i (d+1)*(((m:ℂ)-((i:ℂ)+1)*price n k (i+1) z)*mass m n k z (i+1) 0) := by ring
      _ = _ := by
        rw [hr, mul_left_comm, recover hk hm hn hz i (d+1) (by omega)]
  apply mul_right_cancel₀ (reference_ne hk hm hn hz (i+1) hj)
  rw [add_mul,he,mul_assoc,mul_assoc, recover hk hm hn hz (i+1) (d+1) hj,
    recover hk hm hn hz (i+1) d hj]
  exact h

end WastlundQueueDeathReference
end
end

/- Source module: QueueDeathBinomial -/
section
noncomputable section

namespace WastlundQueueDeathBinomial
open WastlundQueueDeathReference WastlundQueueDeathFlux WastlundQueueOccupationRow

/-- The literal binomial moments used in the uniform rectangular estimates. -/
def q (m n k : ℕ) (z : ℂ) (i d : ℕ) : ℂ :=
  Q m n k z i d / (i.choose d : ℂ)

theorem expansion (m n k : ℕ) (z : ℂ) (i d : ℕ) :
    (i.choose d : ℂ)*q m n k z i d=Q m n k z i d := by
  by_cases h : d ≤ i
  · have hp : (i.choose d : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
    rw [q,mul_comm,div_mul_cancel₀ _ hp]
  · simp [q,Q,mass,h]

theorem base {m n k : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hz : ‖z‖ < ((m:ℝ)*n)/k) (j : ℕ) (hj : j ≤ k) : q m n k z j 0=1 := by
  simpa [q,Nat.choose_zero_right] using WastlundQueueDeathReference.base hk hm hn hz j hj

/-- The exact row, with no division by the preceding binomial coefficient.
In particular it includes the upper death level and all saturated short dimensions. -/
theorem row {m n k i d : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hj : i+1 ≤ k) (hd : d+1 ≤ i+1) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    ((i:ℂ)+1)*(((m-(d+1):ℕ):ℂ)-((i-d:ℕ):ℂ)*price n k (i+1) z)*q m n k z (i+1) (d+1) =
      ((m:ℂ)-((i:ℂ)+1)*price n k (i+1) z)*((i-d:ℕ):ℂ)*q m n k z i (d+1)+
      ((i:ℂ)+1)*((d:ℂ)+1)*q m n k z (i+1) d := by
  have hp : (((i+1).choose (d+1)):ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hd).ne'
  have ca : ((i:ℂ)+1)*(i.choose (d+1):ℂ) =
      (((i+1).choose (d+1)):ℂ)*((i-d:ℕ):ℂ) := by
    have h := congrArg (fun a : ℕ => (a:ℂ)) (Nat.choose_mul_succ_eq i (d+1))
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_add_right,
      mul_comm (i.choose (d+1):ℂ)] using h
  have cb : (((i+1).choose d):ℂ)*(((i-d:ℕ):ℂ)+1) =
      (((i+1).choose (d+1)):ℂ)*((d:ℂ)+1) := by
    have eq : i+1-d=(i-d)+1 := by omega
    have h := congrArg (fun a : ℕ => (a:ℂ)) (Nat.choose_succ_right_eq (i+1) d).symm
    simpa only [eq,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using h
  have hf := WastlundQueueDeathReference.flux hk hm hn hj hd hz
  rw [← expansion m n k z (i+1) (d+1),
    ← expansion m n k z i (d+1),← expansion m n k z (i+1) d] at hf
  apply mul_left_cancel₀ hp
  linear_combination ((i:ℂ)+1)*hf+
    (((m:ℂ)-((i:ℂ)+1)*price n k (i+1) z)*q m n k z i (d+1))*ca+
    (((i:ℂ)+1)*q m n k z (i+1) d)*cb

end WastlundQueueDeathBinomial
end
end

/- Source module: QueueOccupationMoments -/
section
noncomputable section
open scoped BigOperators

namespace WastlundQueueOccupationMoments

/-- An ordinary binomial coefficient viewed in the transform's scalar field. -/
def c (q l : ℕ) : ℂ := q.choose l

theorem pascal (q l : ℕ) : c (q+1) (l+1) = c q l + c q (l+1) := by
  simp only [c, Nat.choose_succ_succ', Nat.cast_add]

theorem death (q l : ℕ) : ((q:ℂ)+1) * c q l = ((l:ℂ)+1) * c (q+1) (l+1) := by
  have h := congrArg (fun x : ℕ => (x : ℂ)) (Nat.add_one_mul_choose_eq q l)
  simpa only [c, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm ((l:ℂ)+1)] using h

theorem population (q l : ℕ) : (q:ℂ) * c q l =
    (l:ℂ) * c q l + ((l:ℂ)+1) * c q (l+1) := by
  have h := death q l
  rw [pascal] at h
  linear_combination h

/-- Binomial moment of positive occupations indexed by population minus one. -/
def occupation (n l : ℕ) (u : ℕ → ℂ) : ℂ :=
  ∑ r ∈ Finset.range n, c (r+1) l * u r

/-- Binomial moment of the incoming distribution, before the new birth. -/
def incoming (n l : ℕ) (e : ℕ → ℂ) : ℂ :=
  ∑ r ∈ Finset.range n, c r l * e r

private theorem telescope (n : ℕ) (f : ℕ → ℂ) :
    (∑ r ∈ Finset.range n, (f (r+1)-f r)) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private theorem localStep (nu t q l a b v x y e : ℂ)
    (pop : q*a = l*a+(l+1)*v) (up : (q+1)*a=(l+1)*b)
    (flow : (nu+q-q*t)*x=e+(q+1)*y) :
    (nu+l-l*t)*(a*x)-(l+1)*t*(v*x)-a*e = (l+1)*b*y-(l+1)*v*x := by
  linear_combination a*flow - (1-t)*x*pop + y*up

/-- All levels, including level zero and a terminal stage with zero horizon rate. -/
theorem balance (n l : ℕ) (nu t : ℂ) (e u : ℕ → ℂ)
    (flow : ∀ r < n, (nu+((r:ℂ)+1)-((r:ℂ)+1)*t)*u r =
      e r+((r:ℂ)+1+1)*u (r+1)) (ult : u n = 0) :
    (nu+(l:ℂ)-(l:ℂ)*t)*occupation n l u -
      ((l:ℂ)+1)*t*occupation n (l+1) u -
      (∑ r ∈ Finset.range n, c (r+1) l*e r) =
      -(((l:ℂ)+1)*c 1 (l+1)*u 0) := by
  let f (r : ℕ) := ((l:ℂ)+1)*c (r+1) (l+1)*u r
  have eq (r : ℕ) (hr : r ∈ Finset.range n) :
      (nu+(l:ℂ)-(l:ℂ)*t)*(c (r+1) l*u r) -
        ((l:ℂ)+1)*t*(c (r+1) (l+1)*u r) - c (r+1) l*e r =
        f (r+1)-f r := by
    have hpop := population (r+1) l
    have hup := death (r+1) l
    simp only [Nat.cast_add, Nat.cast_one] at hpop hup
    exact localStep nu t ((r:ℂ)+1) l _ _ _ _ _ _ hpop hup (flow r (Finset.mem_range.mp hr))
  unfold occupation
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl eq, telescope]
  simp [f, ult]

theorem positiveBalance (n l : ℕ) (nu t : ℂ) (e u : ℕ → ℂ)
    (flow : ∀ r < n, (nu+((r:ℂ)+1)-((r:ℂ)+1)*t)*u r =
      e r+((r:ℂ)+1+1)*u (r+1)) (ult : u n = 0) :
    (nu+((l:ℂ)+1)-((l:ℂ)+1)*t)*occupation n (l+1) u =
      incoming n l e + incoming n (l+1) e +
      ((l:ℂ)+1+1)*t*occupation n (l+1+1) u := by
  have h := balance n (l+1) nu t e u flow ult
  have hz : c 1 (l+1+1) = 0 := by simp [c, Nat.choose_eq_zero_of_lt (show 1 < l+1+1 by omega)]
  simp only [Nat.cast_add, Nat.cast_one, hz, mul_zero, zero_mul, neg_zero] at h
  have hs : (∑ r ∈ Finset.range n, c (r+1) (l+1)*e r) = incoming n l e+incoming n (l+1) e := by
    simp only [pascal, add_mul, Finset.sum_add_distrib, incoming]
  rw [hs] at h
  linear_combination h

theorem totalBalance (n : ℕ) (nu t : ℂ) (e u : ℕ → ℂ)
    (flow : ∀ r < n, (nu+((r:ℂ)+1)-((r:ℂ)+1)*t)*u r =
      e r+((r:ℂ)+1+1)*u (r+1)) (ult : u n = 0) :
    nu*occupation n 0 u + u 0 = incoming n 0 e + t*occupation n 1 u := by
  have h := balance n 0 nu t e u flow ult
  simp [c, incoming] at h ⊢
  linear_combination h

end WastlundQueueOccupationMoments
end
end

/- Source module: QueueDeathPolynomial -/
section
noncomputable section
open scoped BigOperators

namespace WastlundQueueDeathPolynomial
open WastlundQueueDeathBinomial WastlundQueueDeathReference WastlundQueueDeathFlux
open WastlundQueueOccupationMoments WastlundQueueOccupationRow

/-- The complete marked relative death polynomial on the actual board. -/
def polynomial (m n k : ℕ) (z w : ℂ) (i : ℕ) : ℂ :=
  ∑ d ∈ Finset.range (i+1), (i.choose d : ℂ)*w^d*q m n k z i d

theorem reflect (m n k i : ℕ) (z : ℂ) :
    (∑ d ∈ Finset.range (i+1), mass m n k z i d) =
      incoming (i+1) 0 (stages m n k z i) := by
  simp only [incoming,c,Nat.choose_zero_right,Nat.cast_one,one_mul]
  apply Finset.sum_bij (fun d _ => i-d)
  · intro d hd
    exact Finset.mem_range.mpr (by omega)
  · intro d hd e he eq
    simp only [Finset.mem_range] at hd he
    omega
  · intro e he
    simp only [Finset.mem_range] at he
    exact ⟨i-e,Finset.mem_range.mpr (by omega),by omega⟩
  · intro d hd
    simp only [Finset.mem_range] at hd
    simp only [mass,if_pos (show d ≤ i by omega)]

theorem recover_at_one {m n k : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hz : ‖z‖ < ((m:ℝ)*n)/k) (i : ℕ) (hi : i ≤ k) :
    polynomial m n k z 1 i * mass m n k z i 0 =
      incoming (i+1) 0 (stages m n k z i) := by
  rw [← reflect,polynomial,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [one_pow,mul_one,expansion,recover hk hm hn hz i d hi]

end WastlundQueueDeathPolynomial
end
end

/- Source module: QueueBinomialTranslation -/
section
noncomputable section
namespace WastlundQueueBinomialTranslation

abbrev Seq := ℕ → ℂ

def next (s : ℂ) (f : Seq) (j : ℕ) : ℂ := f (j+1)+s*f j

/-- The degree-d binomial translation of raw moments, evaluated by Horner shifts. -/
def tr (s : ℂ) : ℕ → Seq → ℂ
  | 0, f => f 0
  | d+1, f => tr s d (next s f)

theorem linear (s a b : ℂ) (d : ℕ) (f g : Seq) :
    tr s d (fun j => a*f j+b*g j) = a*tr s d f+b*tr s d g := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    have e : next s (fun j => a*f j+b*g j) =
        fun j => a*next s f j+b*next s g j := by funext j; simp [next]; ring
    simp only [tr,e,ih]

theorem locality (s : ℂ) (d : ℕ) (f g : Seq) (h : ∀ j ≤ d, f j=g j) :
    tr s d f=tr s d g := by
  induction d generalizing f g with
  | zero => exact h 0 le_rfl
  | succ d ih =>
    apply ih
    intro j hj
    simp only [next,h (j+1) (by omega),h j (by omega)]

theorem combine (s t : ℂ) (d : ℕ) (f : Seq) :
    tr s d (fun j => tr t j f) = tr (s+t) d f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    have e : next s (fun j => tr t j f) = fun j => tr t j (next (s+t) f) := by
      funext j
      have h := linear t 1 s j (next t f) f
      have hc : (fun l => 1*next t f l+s*f l) = next (s+t) f := by
        funext l; simp [next]; ring
      rw [hc,one_mul] at h
      exact h.symm
    simp only [tr,e,ih]

theorem unshifted (d : ℕ) (f : Seq) : tr 0 d f=f d := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => simp [tr,ih,next]

def lower (f : Seq) (l : ℕ) : ℂ := (l:ℂ)*f (l-1)

theorem lower_succ (s : ℂ) (d : ℕ) (f : Seq) :
    tr s (d+1) (lower f)=((d:ℂ)+1)*tr s d f := by
  have comm (g : Seq) : next s (lower g) = fun j => 1*lower (next s g) j+1*g j := by
    funext j
    cases j with
    | zero => simp [next,lower]
    | succ j => simp [next,lower]; ring
  induction d generalizing f with
  | zero => simp [tr, next,lower]
  | succ d ih =>
    rw [tr,comm,linear,ih]
    simp only [one_mul,Nat.cast_add,Nat.cast_one,tr]
    ring

theorem index_succ (s : ℂ) (d : ℕ) (f : Seq) :
    tr s (d+1) (fun j => (j:ℂ)*f j) =
      ((d:ℂ)+1)*(tr s (d+1) f-s*tr s d f) := by
  let e : Seq := fun j => f (j+1)
  have he : (fun j : ℕ => (j:ℂ)*f j)=lower e := by
    funext j
    cases j <;> simp [lower,e]
  have hl := linear s 1 s d e f
  have ha : (fun j => 1*e j+s*f j)=next s f := by funext j; simp [e,next]
  rw [ha,one_mul] at hl
  rw [he,lower_succ,tr]
  linear_combination -((d:ℂ)+1)*hl

theorem norm_bound (s : ℂ) (d : ℕ) (f : Seq) (B C : ℝ) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (h : ∀ j ≤ d, ‖f j‖ ≤ C*B^j) :
    ‖tr s d f‖ ≤ C*(B+‖s‖)^d := by
  induction d generalizing f C with
  | zero => simpa [tr] using h 0 le_rfl
  | succ d ih =>
    have plus : 0 ≤ B+‖s‖ := add_nonneg hB (norm_nonneg _)
    have hs (j : ℕ) (hj : j ≤ d) : ‖next s f j‖ ≤ (C*(B+‖s‖))*B^j := by
      calc
        _ ≤ ‖f (j+1)‖+‖s*f j‖ := norm_add_le _ _
        _ ≤ C*B^(j+1)+‖s‖*(C*B^j) := by
          rw [norm_mul]
          exact add_le_add (h _ (by omega)) (mul_le_mul_of_nonneg_left (h _ (by omega)) (norm_nonneg _))
        _ = _ := by rw [pow_succ]; ring
    calc
      _ ≤ (C*(B+‖s‖))*(B+‖s‖)^d := ih (next s f) _ (mul_nonneg hC plus) hs
      _ = _ := by rw [pow_succ]; ring

end WastlundQueueBinomialTranslation
end
end

/- Source module: QueueTrueCenter -/
section
noncomputable section

namespace WastlundQueueTrueCenter

open WastlundQueueBinomialTranslation

/-- Translation of an arbitrary death row to a center chosen from its
actual first moment. The price and previous-row scale are independent. -/
theorem translated (d : ℕ) (r g e h : ℂ) (q old : Seq)
    (flow : ∀ j ≤ d+1, q j+g*((j:ℂ)*q j)-e*lower q j = old j-h*((j:ℂ)*old j)) :
    (1+((d:ℂ)+1)*g)*tr (-r) (d+1) q+
      ((d:ℂ)+1)*(g*r-e)*tr (-r) d q =
    (1-((d:ℂ)+1)*h)*tr (-r) (d+1) old-
      ((d:ℂ)+1)*h*r*tr (-r) d old := by
  let n (f : Seq) : Seq := fun j => (j:ℂ)*f j
  have he := locality (-r) (d+1)
    (fun j => 1*q j+1*(g*n q j+(-e)*lower q j))
    (fun j => 1*old j+(-h)*n old j)
    (by intro j hj; simpa [n,sub_eq_add_neg,add_assoc] using flow j hj)
  rw [linear (-r) 1 1,linear (-r) g (-e),linear (-r) 1 (-h)] at he
  dsimp only [n] at he
  rw [index_succ,index_succ,lower_succ] at he
  linear_combination he

/-- Exact first-moment cancellation, including the terminal column of a row. -/
theorem mean_row (D T g e h r delta t v s w : ℂ)
    (hT : T*(1+D*g)=1)
    (hm : g*r-e=(1-h)*delta-r*h)
    (hrow : (1+D*g)*t+D*(g*r-e)*v=(1-D*h)*s-D*h*r*w) :
    t=(1-D*h)*T*s-D*T*(1-h)*delta*v+D*h*T*r*(v-w) := by
  rw [hm] at hrow
  linear_combination T*hrow-t*hT

/-- After the linear part of the old translation is expanded, the
remaining first-order shift has the small factor (d-1)/j. -/
theorem shift_cancel (D T h r delta t vold old lower rem diff : ℂ)
    (flow : t=(1-D*h)*T*(old+D*delta*lower+rem)-
      D*T*(1-h)*delta*vold+D*h*T*r*diff)
    (err : vold=lower+diff) :
    t=(1-D*h)*T*(old+rem)-D*T*(D-1)*h*delta*lower+
      (D*h*T*r-D*T*(1-h)*delta)*diff := by
  rw [err] at flow
  linear_combination flow

/-- Scalar induction budget for the explicit three-halves dimension bound. -/
theorem energy_budget (g e v : ℝ) (hg : 0 ≤ g) (h1 : g ≤ 1)
    (he : 0 ≤ e) (he1 : e ≤ 1/50) (hv : 0 ≤ v) (hvs : v^2=g) :
    (1-g)*(1-2500*e^2)+74*e^2+18*g*e+17*e*v ≤ 1 := by
  have hes : e^2 ≤ 1/2500 := by nlinarith [mul_nonneg (sub_nonneg.mpr he1) (show 0 ≤ 1/50+e by linarith)]
  have hge := mul_le_mul_of_nonneg_left he1 hg
  by_cases h : g < 1/2
  · have hab : 17*e*v ≤ g/2+145*e^2 := by nlinarith [sq_nonneg (v-17*e)]
    have hb := mul_nonneg (show 0 ≤ 1/2-g by linarith) (sq_nonneg e)
    nlinarith
  · have ve : v ≤ (3/2)*g := by
      by_contra! hn
      have hp := mul_pos (sub_pos.mpr hn) (show 0 < v+(3/2)*g by linarith)
      nlinarith [mul_nonneg (show 0 ≤ g-1/2 by linarith) (show 0 ≤ g by linarith)]
    have het := mul_le_mul_of_nonneg_right ve he
    have hb := mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg e)
    nlinarith

end WastlundQueueTrueCenter
end
end

/- Source module: QueueCenteredTerminal -/
section
open scoped BigOperators
namespace WastlundQueueCenteredTerminal

/-- A missing linear term leaves a geometric margin on every prefix. -/
theorem prefix_bound (c : ℕ → ℂ) (h0 : c 0 = 1) (h1 : c 1 = 0)
    (h : ∀ d : ℕ, 2 ≤ d → ‖c d‖ ≤ (1/2 : ℝ)^d) (p : ℕ) :
    ‖(∑ d ∈ Finset.range (p+2), c d) - 1‖ ≤ 1/2 - (1/2 : ℝ)^(p+1) := by
  induction p with
  | zero => norm_num [Finset.sum_range_succ, h0, h1]
  | succ p ih =>
    rw [show p.succ + 2 = (p+2)+1 by omega, Finset.sum_range_succ]
    rw [show (∑ d ∈ Finset.range (p+2), c d) + c (p+2) - 1 =
      ((∑ d ∈ Finset.range (p+2), c d) - 1) + c (p+2) by ring]
    refine (norm_add_le _ _).trans ?_
    have ht := add_le_add ih (h (p+2) (by omega))
    convert ht using 1 <;> first | rfl | (simp only [Nat.succ_eq_add_one, show p+2=(p+1)+1 by omega, pow_succ]; ring)

/-- Exclusion theorem for the centered, binomially marked polynomial. -/
theorem binomial_nonzero (k : ℕ) (hk : 1 ≤ k) (w : ℂ) (b : ℝ) (hb : 0 ≤ b)
    (t : ℕ → ℂ) (h0 : t 0 = 1) (h1 : t 1 = 0)
    (ht : ∀ d ≤ k, ‖t d‖ ≤ (d.factorial : ℝ)*b^d)
    (hs : (k : ℝ)*‖w‖*b ≤ 1/2) :
    (∑ d ∈ Finset.range (k+1), (k.choose d : ℂ)*w^d*t d) ≠ 0 := by
  let c (d : ℕ) : ℂ := (k.choose d : ℂ)*w^d*t d
  have hc0 : c 0 = 1 := by simp [c,h0]
  have hc1 : c 1 = 0 := by simp [c,h1]
  have hc (d : ℕ) (_ : 2 ≤ d) : ‖c d‖ ≤ (1/2 : ℝ)^d := by
    by_cases hd : d ≤ k
    · have hn := Nat.descFactorial_le_pow k d
      rw [Nat.descFactorial_eq_factorial_mul_choose] at hn
      have hh : (d.factorial : ℝ)*(k.choose d : ℝ) ≤ (k : ℝ)^d := by exact_mod_cast hn
      calc
        ‖c d‖ = ((k.choose d : ℝ)*‖w‖^d)*‖t d‖ := by simp [c,norm_mul,norm_pow]
        _ ≤ ((k.choose d : ℝ)*‖w‖^d)*((d.factorial : ℝ)*b^d) :=
          mul_le_mul_of_nonneg_left (ht d hd) (by positivity)
        _ = ((d.factorial : ℝ)*(k.choose d : ℝ))*(‖w‖^d*b^d) := by ring
        _ ≤ (k : ℝ)^d*(‖w‖^d*b^d) := mul_le_mul_of_nonneg_right hh (by positivity)
        _ = ((k : ℝ)*‖w‖*b)^d := by simp only [mul_pow]; ring
        _ ≤ (1/2 : ℝ)^d := pow_le_pow_left₀ (by positivity) hs d
    · simp [c, Nat.choose_eq_zero_of_lt (show k < d by omega)] <;> positivity
  have H := prefix_bound c hc0 hc1 hc (k-1)
  rw [show k-1+2 = k+1 by omega] at H
  change (∑ d ∈ Finset.range (k+1), c d) ≠ 0
  intro hz
  rw [hz] at H
  have H' : (1 : ℝ) ≤ 1/2 - (1/2 : ℝ)^(k-1+1) := by
    simpa only [zero_sub, norm_neg, norm_one] using H
  have hn : 0 ≤ (1/2 : ℝ)^(k-1+1) := by positivity
  linarith

end WastlundQueueCenteredTerminal
end

/- Source module: QueueTerminalTranslation -/
section
noncomputable section
open scoped BigOperators

namespace WastlundQueueTerminalTranslation
open WastlundQueueBinomialTranslation

/-- Pascal's recursion summed against an arbitrary finite sequence. -/
theorem pascal_sum (d : ℕ) (f : Seq) :
    (∑ j ∈ Finset.range (d+1+1), ((d+1).choose j:ℂ)*f j) =
      ∑ j ∈ Finset.range (d+1), (d.choose j:ℂ)*(f j+f (j+1)) := by
  have hleft : (∑ j ∈ Finset.range (d+1), (d.choose (j+1):ℂ)*f (j+1))+f 0 =
      ∑ j ∈ Finset.range (d+1), (d.choose j:ℂ)*f j := by
    have h := Finset.sum_range_succ' (fun j => (d.choose j:ℂ)*f j) (d+1)
    rw [Finset.sum_range_succ] at h
    simpa only [Nat.choose_eq_zero_of_lt (by omega : d < d+1),Nat.cast_zero,zero_mul,add_zero,
      Nat.choose_zero_right,Nat.cast_one,one_mul] using h.symm
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_succ_succ',Nat.cast_add,add_mul,
    Finset.sum_add_distrib,mul_add]
  linear_combination hleft

theorem explicit (s : ℂ) (d : ℕ) (f : Seq) :
    tr s d f=∑ j ∈ Finset.range (d+1), (d.choose j:ℂ)*s^(d-j)*f j := by
  induction d generalizing f with
  | zero => simp [tr]
  | succ d ih =>
    rw [tr,ih]
    have h := pascal_sum d (fun j => s^(d+1-j)*f j)
    simp only [←mul_assoc] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ d := by simpa using Finset.mem_range.mp hj
    have e : d+1-j=(d-j)+1 := by omega
    simp only [next,e,pow_succ,Nat.add_sub_add_right]
    ring

def mark (w : ℂ) (d : ℕ) (f : Seq) : ℂ :=
  ∑ j ∈ Finset.range (d+1), (d.choose j:ℂ)*w^j*f j

theorem invert_mark (w : ℂ) (hw : w ≠ 0) (d : ℕ) (f : Seq) :
    mark w d f=w^d*tr w⁻¹ d f := by
  rw [mark,explicit,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ d := by simpa using Finset.mem_range.mp hj
  have e : w^d*(w⁻¹)^(d-j)=w^j := by
    rw [inv_pow,←div_eq_mul_inv,div_eq_iff (pow_ne_zero _ hw),←pow_add,Nat.add_sub_of_le hle]
  linear_combination -((d.choose j:ℂ)*f j)*e

/-- Exact finite binomial change of the marking variable at a moving center. -/
theorem recenter (w r : ℂ) (hw : w ≠ 0) (h : 1+w*r ≠ 0) (d : ℕ) (f : Seq) :
    mark w d f = (1+w*r)^d*mark (w/(1+w*r)) d (fun j => tr (-r) j f) := by
  rw [invert_mark w hw,invert_mark _ (div_ne_zero hw h),combine]
  have e : (w/(1+w*r))⁻¹ + -r=w⁻¹ := by
    field_simp
    <;> ring
  rw [e,←mul_assoc,←mul_pow]
  have e' : (1+w*r)*(w/(1+w*r))=w := by field_simp
  rw [e']

theorem nonzero_of_center (k : ℕ) (hk : 1 ≤ k) (w r : ℂ)
    (hw : w ≠ 0) (h : 1+w*r ≠ 0) (b : ℝ) (hb : 0 ≤ b) (f : Seq)
    (h0 : tr (-r) 0 f=1) (h1 : tr (-r) 1 f=0)
    (ht : ∀ j ≤ k, ‖tr (-r) j f‖ ≤ (j.factorial:ℝ)*b^j)
    (hs : (k:ℝ)*‖w/(1+w*r)‖*b ≤ 1/2) : mark w k f ≠ 0 := by
  rw [recenter w r hw h]
  exact mul_ne_zero (pow_ne_zero _ h)
    (WastlundQueueCenteredTerminal.binomial_nonzero k hk _ b hb _ h0 h1 ht hs)

end WastlundQueueTerminalTranslation
end
end

/- Source module: QueueScaledDeathRow -/
section
noncomputable section
open scoped BigOperators
namespace WastlundQueueScaledDeathRow
open WastlundQueueDeathBinomial WastlundQueueOccupationRow WastlundQueueBinomialTranslation

def v (m n k : ℕ) (z : ℂ) (i d : ℕ) : ℂ := ((m:ℂ)/k)^d*q m n k z i d
def r (m n k : ℕ) (z : ℂ) (i : ℕ) := v m n k z i 1
def pivot (m n k j : ℕ) (z : ℂ) := (m:ℂ)-(j:ℂ)*price n k j z
def gamma (m n k j : ℕ) (z : ℂ) := (price n k j z-1)/pivot m n k j z
def forcing (m n k j : ℕ) (z : ℂ) := ((m:ℂ)/k)/pivot m n k j z

theorem base {m n k : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hz : ‖z‖ < ((m:ℝ)*n)/k) (j : ℕ) (hj : j ≤ k) : v m n k z j 0=1 := by
  simp [v,WastlundQueueDeathBinomial.base hk hm hn hz j hj]

theorem first_center {m n k : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hz : ‖z‖ < ((m:ℝ)*n)/k) (j : ℕ) (hj : j ≤ k) :
    tr (-r m n k z j) 1 (v m n k z j)=0 := by
  simp [tr,next,r,base hk hm hn hz j hj]

theorem pivot_ne {m n k i : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hz : ‖z‖ < ((m:ℝ)*n)/k) : pivot m n k (i+1) z ≠ 0 := by
  have hp := WastlundQueueDeathFlux.noDeath m n k i z hk hm.le hn hi hz
  have hnon : ((m-(i+1):ℕ):ℂ) ≠ 0 := by exact_mod_cast (show m-(i+1) ≠ 0 by omega)
  intro h
  simp only [pivot,Nat.cast_add,Nat.cast_one] at h
  rw [h,zero_mul] at hp
  exact (mul_ne_zero hnon (WastlundQueueDeathReference.reference_ne hk hm hn hz i (by omega))) hp.symm

theorem cleared {m n k i d : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hd : d+1 ≤ i+1) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    ((i:ℂ)+1)*(pivot m n k (i+1) z+((d:ℂ)+1)*(price n k (i+1) z-1))*v m n k z (i+1) (d+1) =
    pivot m n k (i+1) z*((i:ℂ)-(d:ℂ))*v m n k z i (d+1)+
      ((i:ℂ)+1)*((d:ℂ)+1)*((m:ℂ)/k)*v m n k z (i+1) d := by
  have eq := WastlundQueueDeathBinomial.row hk hm hn hi hd hz
  rw [Nat.cast_sub (by omega : d+1 ≤ m),Nat.cast_sub (by omega : d ≤ i)] at eq
  simp only [v,pivot,Nat.cast_add,Nat.cast_one,pow_succ] at eq ⊢
  linear_combination (((m:ℂ)/k)^d*((m:ℂ)/k))*eq

theorem flow {m n k i : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hz : ‖z‖ < ((m:ℝ)*n)/k) (d : ℕ) (hd : d ≤ i+1) :
    v m n k z (i+1) d + gamma m n k (i+1) z*((d:ℂ)*v m n k z (i+1) d) -
      forcing m n k (i+1) z * lower (v m n k z (i+1)) d =
    v m n k z i d - (1/((i:ℂ)+1))*((d:ℂ)*v m n k z i d) := by
  cases d with
  | zero => simp [lower,base hk hm hn hz (i+1) hi,base hk hm hn hz i (by omega)]
  | succ d =>
    have hc := cleared hk hm hn hi hd hz
    have hp := pivot_ne hk hm hn hi hz
    have hj : (i:ℂ)+1 ≠ 0 := by exact_mod_cast (show i+1 ≠ 0 by omega)
    simp only [gamma,forcing,lower,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp
    linear_combination hc

theorem polynomial_eq {m n k : ℕ} (hm : 0 < m) (hk : 0 < k) (z : ℂ) (i : ℕ) :
    WastlundQueueDeathPolynomial.polynomial m n k z 1 i =
    WastlundQueueTerminalTranslation.mark ((k:ℂ)/m) i (v m n k z i) := by
  unfold WastlundQueueDeathPolynomial.polynomial WastlundQueueTerminalTranslation.mark
  apply Finset.sum_congr rfl
  intro j _
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have e : ((k:ℂ)/m)*((m:ℂ)/k)=1 := by field_simp
  simp only [v,one_pow,mul_one]
  rw [show (i.choose j:ℂ)*((k:ℂ)/m)^j*(((m:ℂ)/k)^j*q m n k z i j)=
      (i.choose j:ℂ)*((((k:ℂ)/m)*((m:ℂ)/k))^j)*q m n k z i j by rw [mul_pow]; ring,
    e,one_pow,mul_one]

end WastlundQueueScaledDeathRow
end
end

/- Source module: QueueActualCentered -/
section
noncomputable section
namespace WastlundQueueActualCentered
open WastlundQueueBinomialTranslation WastlundQueueScaledDeathRow

def centered (m n k : ℕ) (z : ℂ) (j d : ℕ) := tr (-r m n k z j) d (v m n k z j)
def previous (m n k : ℕ) (z : ℂ) (i d : ℕ) :=
  if d ≤ i then centered m n k z i d else 0

theorem move_center (m n k i d : ℕ) (z : ℂ) :
    tr (r m n k z i-r m n k z (i+1)) d (centered m n k z i)=
    tr (-r m n k z (i+1)) d (v m n k z i) := by
  unfold centered
  rw [combine]
  congr 1
  ring

theorem previous_eq (m n k i d : ℕ) (z : ℂ) (hd : d ≤ i) (s : ℂ) :
    tr s d (previous m n k z i)=tr s d (centered m n k z i) := by
  apply locality
  intro l hl
  simp [previous,hl.trans hd]

theorem mean_cancel {m n k i : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    gamma m n k (i+1) z*r m n k z (i+1)-forcing m n k (i+1) z =
      (1-1/((i:ℂ)+1))*(r m n k z i-r m n k z (i+1))-r m n k z (i+1)*(1/((i:ℂ)+1)) := by
  have h := flow hk hm hn hi hz 1 (by omega)
  simp only [Nat.cast_one,one_mul,lower,Nat.sub_self,base hk hm hn hz (i+1) hi,mul_one] at h
  unfold r
  linear_combination h

theorem row {m n k i l : ℕ} {z T : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hl : l+1 ≤ i+1) (hz : ‖z‖ < ((m:ℝ)*n)/k)
    (hT : T*(1+((l:ℂ)+1)*gamma m n k (i+1) z)=1) :
    let J := ((i:ℂ)+1)
    let D := ((l:ℂ)+1)
    let δ := r m n k z i-r m n k z (i+1)
    let f := previous m n k z i
    let t := centered m n k z (i+1)
    t (l+1)=((1-D/J)*T)*tr δ (l+1) f-
      D*T*(1-1/J)*δ*t l + D*T*(r m n k z (i+1)/J)*(t l-tr δ l f) := by
  dsimp only
  have hr := WastlundQueueTrueCenter.translated l (r m n k z (i+1))
    (gamma m n k (i+1) z) (forcing m n k (i+1) z) (1/((i:ℂ)+1))
    (v m n k z (i+1)) (v m n k z i) (fun d hd => flow hk hm hn hi hz d (hd.trans hl))
  have h := WastlundQueueTrueCenter.mean_row _ _ _ _ _ _ _ _ _ _ _ hT
    (mean_cancel hk hm hn hi hz) hr
  have hmove := move_center m n k i l z
  have hmove' := move_center m n k i (l+1) z
  have hlow := previous_eq m n k i l z (by omega) (r m n k z i-r m n k z (i+1))
  rw [←hmove,←hmove',←hlow] at h
  by_cases hli : l+1 ≤ i
  · rw [←previous_eq m n k i (l+1) z hli] at h
    unfold centered
    linear_combination h
  · have hel : l=i := by omega
    subst l
    have hj : (i:ℂ)+1 ≠ 0 := by exact_mod_cast (show i+1≠0 by omega)
    rw [div_self hj,sub_self,zero_mul,zero_mul] 
    have hunit : ((i:ℂ)+1)*(1/((i:ℂ)+1))=1 := by field_simp
    rw [hunit,sub_self,zero_mul,zero_mul] at h
    rw [show ((i:ℂ)+1)*T*(r m n k z (i+1)/((i:ℂ)+1))=T*r m n k z (i+1) by field_simp [hj]]
    unfold centered
    linear_combination h

end WastlundQueueActualCentered
end
end

/- Source module: QueuePhysicalMean -/
section
noncomputable section
namespace WastlundQueuePhysicalMean
open WastlundQueueScaledDeathRow WastlundQueueOccupationRow

def normalized (m n k : ℕ) (z : ℂ) := (k:ℂ)*z/((m:ℂ)*n)
def G (m n k j : ℕ) (z : ℂ) := ((j:ℂ)-1)*pivot m n k j z/((m:ℂ)-j)
def H (m k j : ℕ) : ℂ := (j:ℂ)*((m:ℂ)/k)/((m:ℂ)-j)

theorem normalized_disk {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    {z : ℂ} (hz : ‖z‖ < ((m:ℝ)*n)/k) : ‖normalized m n k z‖ < 1 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hm' : (0:ℝ) < m := by exact_mod_cast hk.trans_le hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hk.trans_le hn
  simp only [normalized,norm_div,norm_mul,Complex.norm_natCast]
  apply (div_lt_one (mul_pos hm' hn')).mpr
  linarith only [(lt_div_iff₀ hk').mp hz]

theorem zero (m n k : ℕ) (z : ℂ) : r m n k z 0=0 := by
  simp [r,v,WastlundQueueDeathBinomial.q]

theorem row {m n k i : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    (1+G m n k (i+1) z)*r m n k z (i+1)=G m n k (i+1) z*r m n k z i+H m k (i+1) := by
  have e := cleared (d:=0) hk hm hn hi (by omega) hz
  rw [base hk hm hn hz (i+1) hi] at e
  simp only [Nat.cast_zero,zero_add,sub_zero,mul_one] at e
  have hdiff : (m:ℂ)-((i:ℂ)+1) ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (show m ≠ i+1 by omega))
  have hP : pivot m n k (i+1) z=(m:ℂ)-((i:ℂ)+1)*price n k (i+1) z := by
    simp only [pivot,Nat.cast_add,Nat.cast_one]
  simp only [G,H,r,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  generalize hb : (m:ℂ)/k = B at e ⊢
  field_simp [hdiff]
  rw [hP] at e ⊢
  linear_combination e

theorem pivot_identification {m n k i : ℕ} (z : ℂ) (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n) :
    pivot m n k (i+1) z=(m:ℂ)*(1-Complex.ofReal ((n:ℝ)*((i:ℝ)+1)/
      ((k:ℝ)*((n:ℝ)-k+((i:ℝ)+1))))*normalized m n k z) := by
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast (hk.trans_le hm).ne'
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (hk.trans_le hn).ne'
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hden : (n:ℂ)-k+((i:ℂ)+1) ≠ 0 := by
    have h0 : (0:ℝ) < (n:ℝ)-k+((i:ℝ)+1) := by
      have hle : (k:ℝ) ≤ n := by exact_mod_cast hn
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    exact_mod_cast h0.ne'
  simp only [pivot,price,normalized,Nat.cast_add,Nat.cast_one,Nat.cast_sub hn]
  push_cast
  field_simp [hm',hn',hk',hden] <;> ring

end WastlundQueuePhysicalMean
end
end

/- Source module: QueuePivotRatio -/
section
noncomputable section
namespace WastlundQueuePivotRatio

private theorem affine_sq (a : ℝ) (u : ℂ) :
    ‖1-(a:ℂ)*u‖^2 = 1-2*a*u.re+a^2*‖u‖^2 := by
  simp [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im]
  <;> ring

/-- Exact sharp disk maximum of a paired holding ratio, stated without division. -/
theorem paired (a b : ℝ) (u : ℂ) (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1)
    (hu : ‖u‖ ≤ 1) :
    (1+b)*‖1-(a:ℂ)*u‖ ≤ (1+a)*‖1-(b:ℂ)*u‖ := by
  have hpa : 0 ≤ a := hb.trans hba
  have hprod : a*b ≤ 1 := by
    exact (mul_le_of_le_one_left hb ha).trans (hba.trans ha)
  have hre : 0 ≤ 1+u.re := by
    have h := (neg_le_of_abs_le (Complex.abs_re_le_norm u)).trans' (neg_le_neg hu)
    linarith
  have hsq : 0 ≤ 1-‖u‖^2 := by
    have h := (sq_le_sq₀ (norm_nonneg u) (show 0 ≤ (1:ℝ) by norm_num)).mpr hu
    nlinarith
  have hid : ((1+a)*‖1-(b:ℂ)*u‖)^2-((1+b)*‖1-(a:ℂ)*u‖)^2 =
      (a-b)*(2*(1-a*b)*(1+u.re)+(a+b+2*a*b)*(1-‖u‖^2)) := by
    rw [mul_pow,mul_pow,affine_sq,affine_sq]
    ring
  have hn : 0 ≤ (a-b)*(2*(1-a*b)*(1+u.re)+(a+b+2*a*b)*(1-‖u‖^2)) := by
    apply mul_nonneg (sub_nonneg.mpr hba) (add_nonneg _ _)
    · exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hprod)) hre
    · exact mul_nonneg (by positivity) hsq
  exact le_of_sq_le_sq (by linarith only [hid,hn]) (mul_nonneg (by linarith) (norm_nonneg _))

/-- A lower bound for the complex normalizing factor of the binomial recursion. -/
theorem damping (a b y h : ℝ) (u : ℂ) (hu : ‖u‖ ≤ 1) (hb : 0 ≤ b)
    (hba : b ≤ a) (ha : a ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hβ : a*(1-y) ≤ b) (hh : 0 ≤ 1-h) :
    ((1-h)*(1-y/2))*‖1-(a:ℂ)*u‖ ≤ ‖((1-h:ℝ):ℂ)*(1-(b:ℂ)*u)‖ := by
  have hcross : (1+a)*(1-y/2) ≤ 1+b := by
    nlinarith only [hβ,mul_nonneg hy (sub_nonneg.mpr ha)]
  have h := (mul_le_mul_of_nonneg_right hcross (norm_nonneg (1-(a:ℂ)*u))).trans
    (paired a b u hb hba ha hu)
  have h' : (1-y/2)*‖1-(a:ℂ)*u‖ ≤ ‖1-(b:ℂ)*u‖ := by
    apply le_of_mul_le_mul_left ?_ (by linarith : 0 < 1+a)
    simpa only [mul_assoc] using h
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh,mul_assoc]
  exact mul_le_mul_of_nonneg_left h' hh

theorem slack (y c h : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hc : 0 ≤ c)
    (hh : h ≤ c*y) :
    (1-y)+(1/2-c)*y ≤ (1-h)*(1-y/2) := by
  have e := mul_le_mul_of_nonneg_right (sub_le_sub_left hh 1) (by linarith : 0 ≤ 1-y/2)
  nlinarith only [e,mul_nonneg hc (sq_nonneg y)]

end WastlundQueuePivotRatio
end
end

/- Source module: QueueCenteredPivot -/
section
noncomputable section
namespace WastlundQueueCenteredPivot

def den (t y : ℝ) (x : ℂ) : ℂ := ((1-y:ℝ):ℂ)*x+((y*(1-t):ℝ):ℂ)
def T (t y : ℝ) (x : ℂ) : ℂ := x/den t y x
def A (t y : ℝ) (x : ℂ) : ℂ := ((1-y:ℝ):ℂ)*T t y x

theorem den_ne {t y : ℝ} {x : ℂ} (ht : t < 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : 0 < x.re) : den t y x ≠ 0 := by
  have hre : (den t y x).re = (1-y)*x.re+y*(1-t) := by
    simp [den,Complex.add_re,Complex.mul_re]
  have hp : 0 < (den t y x).re := by
    rw [hre]
    rcases hy1.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hx)
        (mul_nonneg hy (sub_nonneg.mpr ht.le))
    · subst y
      simpa using sub_pos.mpr ht
  intro he
  simp [he] at hp

/-- The actual affine pivot lies in the disk centered at one of radius one.
The reciprocal lower bound controls arbitrary tangential approach. -/
theorem disk_geometry (a : ℝ) (u : ℂ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hu : ‖u‖ < 1) :
    0 < (1-(a:ℂ)*u).re ∧ 1/2 ≤ ((1-(a:ℂ)*u)⁻¹).re := by
  let w : ℂ := (a:ℂ)*u
  have hw : ‖w‖ < 1 := by
    rw [show ‖w‖=a*‖u‖ by simp [w,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans_lt hu
  have hp : 0 < (1-w).re := by
    simp only [Complex.sub_re,Complex.one_re]
    linarith only [Complex.re_le_norm w,hw]
  have hn : 1-w ≠ 0 := by intro he; simp [he] at hp
  have he : Complex.normSq (1-w) = 1-2*w.re+‖w‖^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] <;> ring
  refine ⟨hp,?_⟩
  change 1/2 ≤ ((1-w)⁻¹).re
  rw [Complex.inv_re,le_div_iff₀ (Complex.normSq_pos.mpr hn),he,Complex.sub_re,Complex.one_re]
  nlinarith only [(sq_le_sq₀ (norm_nonneg w) zero_le_one).mpr hw.le]

/-- Uniform norm and contraction bounds on the whole normalized disk. -/
theorem bounds {t y : ℝ} {x : ℂ} (ht : t ≤ 1/30) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : 0 < x.re) (hi : 1/2 ≤ (x⁻¹).re) :
    ‖T t y x‖ ≤ 3 ∧ y ≤ 3*(1-‖A t y x‖) := by
  let N : ℂ := ((1-y:ℝ):ℂ)+((y*(1-t):ℝ):ℂ)*x⁻¹
  have hnre : N.re = 1-y+y*(1-t)*(x⁻¹).re := by
    simp [N,Complex.add_re,Complex.mul_re]
  have hN : 1-2*y/3 ≤ ‖N‖ := by
    apply le_trans _ (Complex.re_le_norm N)
    rw [hnre]
    have he := mul_le_mul_of_nonneg_left hi (mul_nonneg hy (by linarith : 0 ≤ 1-t))
    nlinarith only [he,mul_nonneg hy (by linarith : 0 ≤ 1/3-t)]
  have hp : 0 < ‖N‖ := by linarith
  have hn : N ≠ 0 := norm_pos_iff.mp hp
  have hx' : x ≠ 0 := by intro he; simp [he] at hx
  have hden : den t y x = x*N := by
    unfold den
    dsimp [N]
    field_simp [hx'] <;> ring
  have hT : T t y x = N⁻¹ := by
    rw [T,hden]
    field_simp [hx',hn]
  have htN : ‖T t y x‖ = 1/‖N‖ := by rw [hT,norm_inv,one_div]
  have haN : ‖A t y x‖ = (1-y)/‖N‖ := by
    rw [A,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hy1),htN]
    ring
  rw [htN,haN]
  refine ⟨(div_le_iff₀ hp).mpr (by linarith),?_⟩
  have hcon : (1-y)/‖N‖ ≤ 1-y/3 := by
    apply (div_le_iff₀ hp).mpr
    have he := mul_le_mul_of_nonneg_left hN (by linarith : 0 ≤ 1-y/3)
    nlinarith only [he,sq_nonneg y]
  linarith

theorem disk_bounds {t y a : ℝ} {u : ℂ} (ht : t ≤ 1/30) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hu : ‖u‖ < 1) :
    ‖T t y (1-(a:ℂ)*u)‖ ≤ 3 ∧ y ≤ 3*(1-‖A t y (1-(a:ℂ)*u)‖) := by
  obtain ⟨hx,hi⟩ := disk_geometry a u ha ha1 hu
  exact bounds ht hy hy1 hx hi

theorem normalize {t y : ℝ} {x d g : ℂ} (hx : x ≠ 0) (hd : den t y x ≠ 0)
    (hg : d*g=(y:ℂ)*(((1-t:ℝ):ℂ)-x)/x) :
    T t y x*(1+d*g)=1 := by
  rw [hg,T]
  have he : x*(1+(y:ℂ)*(((1-t:ℝ):ℂ)-x)/x)=den t y x := by
    unfold den
    push_cast
    field_simp [hx] <;> ring
  calc
    _ = (x*(1+(y:ℂ)*(((1-t:ℝ):ℂ)-x)/x))/den t y x := by ring
    _ = _ := by rw [he,div_self hd]

private theorem den_sq (t y : ℝ) (x : ℂ) :
    ‖den t y x‖^2 = (1-y)^2*‖x‖^2+2*(1-y)*y*(1-t)*x.re+(y*(1-t))^2 := by
  simp [den,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im] <;> ring

private theorem norms {t y : ℝ} {x : ℂ} (ht : t < 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : 0 < x.re) :
    ‖1-A t y x‖ = y*(1-t)/‖den t y x‖ ∧
    ‖A t y x‖ = (1-y)*‖x‖/‖den t y x‖ := by
  have hd := den_ne ht hy hy1 hx
  have he : 1-A t y x = ((y*(1-t):ℝ):ℂ)/den t y x := by
    rw [A,T]
    field_simp [hd]
    unfold den
    ring
  constructor
  · rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hy (sub_nonneg.mpr ht.le))]
  · rw [A,T,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hy1)]
    ring

/-- On the whole right half-plane the complement satisfies the semidisk estimate. -/
theorem complement_sq {t y : ℝ} {x : ℂ} (ht : t < 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : 0 < x.re) : ‖1-A t y x‖^2 ≤ 2*(1-‖A t y x‖) := by
  have hd := norm_pos_iff.mpr (den_ne ht hy hy1 hx)
  obtain ⟨he,ha⟩ := norms ht hy hy1 hx
  have hsum : ‖1-A t y x‖^2+‖A t y x‖^2 ≤ 1 := by
    calc
      _ = ((y*(1-t))^2+((1-y)*‖x‖)^2)/‖den t y x‖^2 := by rw [he,ha]; ring
      _ ≤ 1 := by
        apply (div_le_one (sq_pos_of_pos hd)).mpr
        rw [den_sq]
        nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hy1) hy)
          (sub_nonneg.mpr ht.le)) hx.le]
  nlinarith only [hsum,sq_nonneg (1-‖A t y x‖)]

/-- The norm of the complementary coefficient is nondecreasing throughout a row,
including at y=0 and y=1. -/
theorem complement_mono {t y₁ y₂ : ℝ} {x : ℂ} (ht : t < 1) (h₁ : 0 ≤ y₁)
    (h12 : y₁ ≤ y₂) (h₂ : y₂ ≤ 1) (hx : 0 < x.re) :
    ‖1-A t y₁ x‖ ≤ ‖1-A t y₂ x‖ := by
  have h₁' := h12.trans h₂
  have h₂' := h₁.trans h12
  have hnorm : y₁*‖den t y₂ x‖ ≤ y₂*‖den t y₁ x‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg h₂' (norm_nonneg _))
    rw [mul_pow,mul_pow,den_sq,den_sq]
    have hp := mul_nonneg (sub_nonneg.mpr h12)
      (add_nonneg (mul_nonneg (add_nonneg (mul_nonneg h₁ (sub_nonneg.mpr h₂))
        (mul_nonneg h₂' (sub_nonneg.mpr h₁'))) (sq_nonneg ‖x‖))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h₁) h₂')
        (sub_nonneg.mpr ht.le)) hx.le))
    nlinarith only [hp]
  rw [(norms ht h₁ h₁' hx).1,(norms ht h₂' h₂ hx).1]
  apply (div_le_div_iff₀ (norm_pos_iff.mpr (den_ne ht h₁ h₁' hx))
    (norm_pos_iff.mpr (den_ne ht h₂' h₂ hx))).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hnorm (sub_nonneg.mpr ht.le)]

theorem complement_sqrt {t y : ℝ} {x : ℂ} (ht : t < 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : 0 < x.re) : 2*‖1-A t y x‖ ≤ (17/6)*Real.sqrt (1-‖A t y x‖) := by
  have h := complement_sq ht hy hy1 hx
  have hg : 0 ≤ 1-‖A t y x‖ := by nlinarith only [h,sq_nonneg ‖1-A t y x‖]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hg]
  nlinarith only [h,hg]

end WastlundQueueCenteredPivot
end
end

/- Source module: QueueStageGeometry -/
section
noncomputable section
namespace WastlundQueueStageGeometry
open WastlundQueueCenteredPivot

def fraction (J d : ℕ) : ℝ := (d:ℝ)/J
def keep (J : ℕ) : ℂ := 1-1/(J:ℂ)
def gain (J : ℕ) (t : ℝ) (x : ℂ) (d : ℕ) := T t (fraction J d) x
def carry (J : ℕ) (t : ℝ) (x : ℂ) (d : ℕ) := A t (fraction J d) x
def previousFraction (J d : ℕ) : ℂ := (fraction J (d-1):ℂ)

theorem frac_bounds {J d : ℕ} (hj : 0 < J) (hd : d ≤ J) :
    0 ≤ fraction J d ∧ fraction J d ≤ 1 := by
  have hp : (0:ℝ) < J := by exact_mod_cast hj
  exact ⟨by unfold fraction; positivity, (div_le_one hp).mpr (by exact_mod_cast hd)⟩

theorem keep_bound {J : ℕ} (hj : 0 < J) : ‖keep J‖ ≤ 1 := by
  have h1 : (1:ℝ) ≤ J := by exact_mod_cast hj
  have hpos : (0:ℝ) < J := by exact_mod_cast hj
  have hlo : 0 ≤ 1-1/(J:ℝ) := by linarith only [(div_le_one hpos).mpr h1]
  have eq : keep J=Complex.ofReal (1-1/(J:ℝ)) := by unfold keep; push_cast; rfl
  rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlo]
  linarith only [one_div_nonneg.mpr hpos.le]

theorem coeff {J : ℕ} (hj : 0 < J) (t : ℝ) (x : ℂ) (l : ℕ) :
    carry J t x (l+2)-gain J t x (l+2)*keep J = -gain J t x (l+2)*previousFraction J (l+2) := by
  simp only [carry,gain,keep,previousFraction,A,Complex.ofReal_sub,Complex.ofReal_one]
  unfold fraction
  simp only [show l+2-1=l+1 by omega,Complex.ofReal_div,Complex.ofReal_natCast,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  push_cast
  ring

theorem all_bounds {J : ℕ} (hj : 0 < J) (t : ℝ) (x : ℂ) (ht : t ≤ 1/30)
    (hx : 0 < x.re) (hi : 1/2 ≤ (x⁻¹).re) :
    (∀ l, l+1 ≤ J → ‖carry J t x (l+1)‖ ≤ 1) ∧
    (∀ l, l+1 ≤ J → ‖gain J t x (l+1)‖ ≤ 3) ∧
    (∀ l, l+2 ≤ J → ‖previousFraction J (l+2)‖ ≤ 3*(1-‖carry J t x (l+2)‖)) ∧
    (∀ l, l+2 ≤ J → 2*‖1-carry J t x (l+1)‖ ≤ (17/6)*Real.sqrt (1-‖carry J t x (l+2)‖)) := by
  have hraw (d : ℕ) (hd : d ≤ J) := bounds ht (frac_bounds hj hd).1 (frac_bounds hj hd).2 hx hi
  have hJ : 0 ≤ (J:ℝ) := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · intro l hl
    have h := (hraw _ hl).2
    have h0 := (frac_bounds hj hl).1
    unfold carry
    linarith
  · intro l hl
    exact (hraw _ hl).1
  · intro l hl
    unfold previousFraction
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (frac_bounds hj (by omega : l+2-1 ≤ J)).1]
    apply le_trans _ (hraw _ hl).2
    apply div_le_div_of_nonneg_right _ hJ
    exact_mod_cast (show l+2-1 ≤ l+2 by omega)
  · intro l hl
    have hle : fraction J (l+1) ≤ fraction J (l+2) := by
      apply div_le_div_of_nonneg_right _ hJ
      exact_mod_cast (show l+1 ≤ l+2 by omega)
    have hlt : t < 1 := by linarith
    have hmono := complement_mono hlt (frac_bounds hj (by omega : l+1 ≤ J)).1 hle (frac_bounds hj hl).2 hx
    apply (mul_le_mul_of_nonneg_left hmono (by norm_num : (0:ℝ) ≤ 2)).trans
    exact complement_sqrt hlt (frac_bounds hj hl).1 (frac_bounds hj hl).2 hx

end WastlundQueueStageGeometry
end
end

/- Source module: QueuePhysicalGeometry -/
section
noncomputable section
namespace WastlundQueuePhysicalGeometry
open WastlundQueuePhysicalMean WastlundQueueOccupationRow WastlundQueueScaledDeathRow
open WastlundQueueCenteredPivot WastlundQueueStageGeometry

def mark (n k J : ℕ) : ℝ := (n:ℝ)*J/((k:ℝ)*((n:ℝ)-k+J))
def X (m n k J : ℕ) (z : ℂ) : ℂ := pivot m n k J z/(m:ℂ)
def thin (m J : ℕ) : ℝ := (J:ℝ)/m

theorem mark_bounds {n k J : ℕ} (hk : 0 < k) (hn : k ≤ n) (hJ : 0 < J) (hjk : J ≤ k) :
    0 ≤ mark n k J ∧ mark n k J ≤ 1 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hn' : (k:ℝ) ≤ n := by exact_mod_cast hn
  have hj' : (J:ℝ) ≤ k := by exact_mod_cast hjk
  have hden : 0 < (k:ℝ)*((n:ℝ)-k+J) := mul_pos hk' (by linarith)
  unfold mark
  refine ⟨div_nonneg (by positivity) hden.le,(div_le_one hden).mpr ?_⟩
  nlinarith only [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hj')]

theorem shape {m n k i : ℕ} (z : ℂ) (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n) :
    X m n k (i+1) z = 1-(mark n k (i+1):ℂ)*normalized m n k z := by
  have he := pivot_identification (i:=i) z hk hm hn
  have hne : (m:ℂ)≠0 := by exact_mod_cast (hk.trans_le hm).ne'
  apply (div_eq_iff hne).mpr
  rw [he,mul_comm (m:ℂ)]
  simp only [mark,Nat.cast_add,Nat.cast_one]

theorem normalize {m n k i d : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hd : d ≤ i+1) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    gain (i+1) (thin m (i+1)) (X m n k (i+1) z) d *
      (1+(d:ℂ)*gamma m n k (i+1) z)=1 := by
  let x := X m n k (i+1) z
  have hs : x=1-(mark n k (i+1):ℂ)*normalized m n k z := shape z hk hm.le hn
  have hx : 0 < x.re := by
    rw [hs]
    exact (disk_geometry _ _ (mark_bounds hk hn (by omega) hi).1
      (mark_bounds hk hn (by omega) hi).2 (normalized_disk hk hm.le hn hz)).1
  have hnz : x ≠ 0 := by intro h; rw [h,Complex.zero_re] at hx; exact lt_irrefl _ hx
  have ht : thin m (i+1) < 1 := by
    unfold thin
    apply (div_lt_one (by exact_mod_cast (hk.trans hm : 0 < m))).mpr
    exact_mod_cast (hi.trans_lt hm)
  obtain ⟨hy,hy1⟩ := frac_bounds (by omega : 0 < i+1) hd
  apply WastlundQueueCenteredPivot.normalize hnz (den_ne ht hy hy1 hx)
  dsimp only [thin,fraction,x,X,gamma]
  push_cast
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast (hk.trans hm).ne'
  have hj : (i:ℂ)+1 ≠ 0 := by exact_mod_cast (show i+1≠0 by omega)
  have hP := pivot_ne hk hm hn hi hz
  field_simp [hm',hj,hP]
  simp only [pivot,Nat.cast_add,Nat.cast_one]
  ring

theorem row_geometry {m n k i : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hthin : (k:ℝ)/m ≤ 1/30) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    thin m (i+1) ≤ 1/30 ∧ 0 < (X m n k (i+1) z).re ∧
      1/2 ≤ ((X m n k (i+1) z)⁻¹).re := by
  refine ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hi) (Nat.cast_nonneg m)).trans hthin,?_⟩
  rw [shape z hk hm.le hn]
  exact disk_geometry _ _ (mark_bounds hk hn (by omega) hi).1 (mark_bounds hk hn (by omega) hi).2
    (normalized_disk hk hm.le hn hz)

end WastlundQueuePhysicalGeometry
end
end

/- Source module: QueueFactorialTranslation -/
section
noncomputable section
open scoped BigOperators
namespace WastlundQueueFactorialTranslation
open WastlundQueueBinomialTranslation WastlundQueueTerminalTranslation

theorem reverse_sum {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℕ → M) :
    (∑ j ∈ Finset.range (d+1), f j)=∑ h ∈ Finset.range (d+1), f (d-h) := by
  apply Finset.sum_bij (fun j _ => d-j)
  · intro j hj
    exact Finset.mem_range.mpr (by omega)
  · intro j hj i hi eq
    simp only [Finset.mem_range] at hj hi
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    exact ⟨d-i,Finset.mem_range.mpr (by omega),by omega⟩
  · intro j hj
    simp only [Finset.mem_range] at hj
    congr 1
    omega

theorem reverse_translation (s : ℂ) (d : ℕ) (f : Seq) :
    tr s d f=∑ h ∈ Finset.range (d+1), (d.choose (d-h):ℂ)*s^h*f (d-h) := by
  rw [explicit,reverse_sum]
  apply Finset.sum_congr rfl
  intro h hh
  have e : d-(d-h)=h := by simp only [Finset.mem_range] at hh; omega
  rw [e]

theorem geometric (η : ℝ) (hη : 0 ≤ η) (hhalf : η ≤ 1/2) (n : ℕ) :
    (∑ h ∈ Finset.range n, η^h) ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ',←Finset.mul_sum,pow_zero]
    nlinarith [mul_le_mul_of_nonneg_left ih hη]

theorem term (d h : ℕ) (hle : h ≤ d) (s w : ℂ) (b η : ℝ)
    (hb : 0 ≤ b) (hη : 0 ≤ η) (hs : ‖s‖ ≤ η*b)
    (f : Seq) (hf : ∀ j ≤ d, ‖f j‖ ≤ (j.factorial:ℝ)*b^j)
    (hw : ‖w‖ ≤ (h.factorial:ℝ)) :
    ‖(d.choose (d-h):ℂ)*s^h*(w*f (d-h))‖ ≤ ((d.factorial:ℝ)*b^d)*η^h := by
  have hj : d-h ≤ d := Nat.sub_le _ _
  have eh : d-(d-h)=h := by omega
  have hc := Nat.choose_mul_factorial_mul_factorial hj
  rw [eh] at hc
  have hreal : (d.choose (d-h):ℝ)*((d-h).factorial:ℝ)*(h.factorial:ℝ)=d.factorial := by
    exact_mod_cast hc
  have hp : b^h*b^(d-h)=b^d := by rw [←pow_add]; congr 1; omega
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ ((d.choose (d-h):ℝ)*(η*b)^h)*((h.factorial:ℝ)*((d-h).factorial*b^(d-h))) := by
      gcongr
      exact hf _ hj
    _ = ((d.choose (d-h):ℝ)*((d-h).factorial:ℝ)*(h.factorial:ℝ))*(b^h*b^(d-h))*η^h := by
      rw [mul_pow]; ring
    _ = _ := by rw [hreal,hp]

theorem shifted (d : ℕ) (s : ℂ) (b η : ℝ) (hb : 0 ≤ b)
    (hη : 0 ≤ η) (hhalf : η ≤ 1/2) (hs : ‖s‖ ≤ η*b)
    (f : Seq) (hf : ∀ j ≤ d, ‖f j‖ ≤ (j.factorial:ℝ)*b^j) :
    ‖tr s d f‖ ≤ 2*((d.factorial:ℝ)*b^d) := by
  rw [reverse_translation]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ h ∈ Finset.range (d+1), ((d.factorial:ℝ)*b^d)*η^h := by
      apply Finset.sum_le_sum
      intro h hh
      have hp : (1:ℝ) ≤ (h.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos h
      simpa using term d h (by simpa using Finset.mem_range.mp hh) s 1 b η hb hη hs f hf
        (by simpa using hp)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (geometric η hη hhalf (d+1))
        (show 0 ≤ (d.factorial:ℝ)*b^d by positivity)
      linarith

/-- At displacement h the coefficient remaining after removal of the first
variation is (1-h) times the original binomial coefficient. -/
theorem remainder_eq (d : ℕ) (s : ℂ) (f : Seq) :
    tr s (d+2) f - f (d+2) - ((d:ℂ)+2)*s*tr s (d+1) f =
    ∑ h ∈ Finset.range (d+1), ((d+2).choose ((d+2)-(h+2)):ℂ)*s^(h+2)*
      ((1-((h:ℂ)+2))*f ((d+2)-(h+2))) := by
  let D := d+2
  have hi := index_succ s (d+1) f
  have hl := linear s (1-(D:ℂ)) 1 D f (fun j => (j:ℂ)*f j)
  let g : Seq := fun j => (1-(D:ℂ)+(j:ℂ))*f j
  have he : (fun j => (1-(D:ℂ))*f j+1*((j:ℂ)*f j))=g := by funext j; dsimp [g]; ring
  rw [he] at hl
  have htr : tr s (d+2) f - f (d+2) - ((d:ℂ)+2)*s*tr s (d+1) f = tr s D g-f D := by
    dsimp [D] at hl ⊢
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hi hl
    linear_combination -hl-hi
  rw [htr,reverse_translation]
  have hc (h : ℕ) (hh : h ≤ D) : g (D-h)=(1-(h:ℂ))*f (D-h) := by
    simp only [g,Nat.cast_sub hh]; ring
  dsimp only [D]
  rw [Finset.sum_range_succ',Finset.sum_range_succ']
  have h0 := hc 0 (by omega)
  have h1 := hc 1 (by dsimp [D]; omega)
  simp only [Nat.sub_zero,Nat.cast_zero,sub_zero,one_mul] at h0
  simp only [Nat.cast_one,sub_self,zero_mul] at h1
  dsimp only [D] at h0 h1
  simp only [Nat.sub_zero,Nat.choose_self,Nat.cast_one,pow_zero,one_mul,h0,h1,mul_zero,
    add_zero,add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro h hh
  rw [hc (h+2) (by dsimp [D]; simp only [Finset.mem_range] at hh; omega)]
  dsimp only [D]
  push_cast
  ring

theorem remainder (d : ℕ) (s : ℂ) (b η : ℝ) (hb : 0 ≤ b)
    (hη : 0 ≤ η) (hhalf : η ≤ 1/2) (hs : ‖s‖ ≤ η*b)
    (f : Seq) (hf : ∀ j ≤ d+2, ‖f j‖ ≤ (j.factorial:ℝ)*b^j) :
    ‖tr s (d+2) f - f (d+2) - ((d:ℂ)+2)*s*tr s (d+1) f‖ ≤
      2*((d+2).factorial*b^(d+2))*η^2 := by
  rw [remainder_eq]
  refine (norm_sum_le _ _).trans ?_
  have hp (h : ℕ) : ‖1-((h:ℂ)+2)‖ ≤ ((h+2).factorial:ℝ) := by
    have he : (1-((h:ℂ)+2))= -((h+1:ℕ):ℂ) := by push_cast; ring
    rw [he,norm_neg,Complex.norm_natCast]
    exact_mod_cast (show h+1 ≤ (h+2).factorial by
      rw [Nat.factorial_succ]; nlinarith [Nat.factorial_pos (h+1)])
  calc
    _ ≤ ∑ h ∈ Finset.range (d+1), (((d+2).factorial:ℝ)*b^(d+2)*η^2)*η^h := by
      apply Finset.sum_le_sum
      intro h hh
      have e := term (d+2) (h+2) (by simp only [Finset.mem_range] at hh; omega) s
        (1-((h:ℂ)+2)) b η hb hη hs f hf (hp h)
      simpa only [pow_add,mul_assoc,mul_comm,mul_left_comm] using e
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (geometric η hη hhalf (d+1))
        (show 0 ≤ ((d+2).factorial:ℝ)*b^(d+2)*η^2 by positivity)
      linarith

end WastlundQueueFactorialTranslation
end
end

/- Source module: QueueMomentUnits -/
section
noncomputable section
namespace WastlundQueueMomentUnits

def size (b : ℝ) (d : ℕ) : ℝ := (d.factorial:ℝ)*b^d
def coeff (b : ℝ) (d : ℕ) : ℂ := (size b d:ℂ)
def unit (b : ℝ) (d : ℕ) (z : ℂ) := z/coeff b d

theorem positive {b : ℝ} (hb : 0<b) (d : ℕ) : 0 < size b d := by
  unfold size
  positivity

theorem next (b : ℝ) (d : ℕ) :
    coeff b (d+1)=((d:ℂ)+1)*(b:ℂ)*coeff b d := by
  unfold coeff size
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  ring

theorem norm_bound {b : ℝ} (hb : 0<b) (d : ℕ) (z : ℂ) (t : ℝ) :
    ‖unit b d z‖ ≤ t ↔ ‖z‖ ≤ size b d*t := by
  simp only [unit,coeff,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (positive hb d),div_le_iff₀ (positive hb d),mul_comm t]

theorem row {b : ℝ} (hb : 0<b) (l : ℕ) (z s t v A T c p e : ℂ)
    (h : z=A*s-((l:ℂ)+1)*T*c*e*t+((l:ℂ)+1)*T*p*(t-v)) :
    unit b (l+1) z=A*unit b (l+1) s-T*c*(e/(b:ℂ))*unit b l t+
      T*(p/(b:ℂ))*(unit b l t-unit b l v) := by
  have hc : coeff b l ≠ 0 := by
    unfold coeff
    exact_mod_cast (positive hb l).ne'
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hn : (l:ℂ)+1 ≠ 0 := by exact_mod_cast (show l+1≠0 by omega)
  unfold unit
  rw [h,next]
  field_simp [hc,hb',hn] <;> ring

theorem shift {b : ℝ} (hb : 0<b) (l : ℕ) (x old e low : ℂ) :
    unit b (l+1) x = unit b (l+1) old+(e/(b:ℂ))*unit b l low+
      unit b (l+1) (x-old-((l:ℂ)+1)*e*low) := by
  have hc : coeff b l ≠ 0 := by
    unfold coeff
    exact_mod_cast (positive hb l).ne'
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hn : (l:ℂ)+1 ≠ 0 := by exact_mod_cast (show l+1≠0 by omega)
  unfold unit
  rw [next]
  field_simp [hc,hb',hn] <;> ring

theorem old {a b : ℝ} (ha : 0≤a) (hb : 0<b) (d : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ size a d) : ‖unit b d z‖ ≤ (a/b)^d := by
  apply (norm_bound hb d _ _).mpr
  apply hz.trans
  unfold size
  have h : b*(a/b)=a := by field_simp [hb.ne']
  rw [mul_assoc,←mul_pow,h]

end WastlundQueueMomentUnits
end
end

/- Source module: QueueFactorialStep -/
section
noncomputable section
namespace WastlundQueueFactorialStep

/-- Bound on the difference between a true centered moment and the old
moment after changing center, expressed in factorial-radius units. -/
theorem difference (D A S T c e p v lower : ℂ) (η : ℝ) (hη : 0 ≤ η)
    (hD : D=(A-1)*S-T*c*e*v+T*p*lower)
    (hS : ‖S‖ ≤ 2) (hT : ‖T‖ ≤ 3) (hc : ‖c‖ ≤ 1)
    (he : ‖e‖ ≤ η) (hp : ‖p‖ ≤ η) (hv : ‖v‖ ≤ 1) (hl : ‖lower‖ ≤ 3) :
    ‖D‖ ≤ 2*‖1-A‖+12*η := by
  rw [hD]
  have ha := norm_add_le ((A-1)*S-T*c*e*v) (T*p*lower)
  have hb := norm_sub_le ((A-1)*S) (T*c*e*v)
  simp only [norm_mul,norm_sub_rev A 1] at ha hb
  have ha0 := mul_le_mul_of_nonneg_left hS (norm_nonneg (1-A))
  have ha1 : ‖T‖*‖c‖*‖e‖*‖v‖ ≤ 3*η := by
    calc
      _ ≤ 3*1*η*1 := by gcongr
      _ = _ := by ring
  have ha2 : ‖T‖*‖p‖*‖lower‖ ≤ 9*η := by
    calc
      _ ≤ 3*η*3 := by gcongr
      _ = _ := by ring
  linarith

/-- Division-free estimate for the normalized degree-d error after its
linear translation term has canceled. -/
theorem advance (z A old R T y e S p D c : ℂ) (η g v : ℝ)
    (hη : 0 ≤ η) (hη1 : η ≤ 1/50) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hv : 0 ≤ v) (hvs : v^2=g) (hA : ‖A‖=1-g)
    (h : z=A*(old+R)-T*y*e*S+T*(p-c*e)*D)
    (hold : ‖old‖ ≤ 1-2500*η^2)
    (hR : ‖R‖ ≤ 2*η^2) (hT : ‖T‖ ≤ 3) (hy : ‖y‖ ≤ 3*g)
    (he : ‖e‖ ≤ η) (hS : ‖S‖ ≤ 2) (hp : ‖p‖ ≤ η)
    (hc : ‖c‖ ≤ 1) (hD : ‖D‖ ≤ (17/6)*v+12*η) : ‖z‖ ≤ 1 := by
  rw [h]
  have hz := norm_add_le (A*(old+R)-T*y*e*S) (T*(p-c*e)*D)
  have hsub := norm_sub_le (A*(old+R)) (T*y*e*S)
  have hsum := norm_add_le old R
  have hpe := norm_sub_le p (c*e)
  simp only [norm_mul] at hz hsub hpe
  have hce : ‖c‖*‖e‖ ≤ η := by
    calc
      _ ≤ 1*η := by gcongr
      _ = _ := one_mul _
  have h1 : ‖A‖*‖old+R‖ ≤ (1-g)*(1-2500*η^2)+2*η^2 := by
    rw [hA]
    have hs := mul_le_mul_of_nonneg_left (hsum.trans (add_le_add hold hR)) (sub_nonneg.mpr hg1)
    nlinarith [mul_nonneg hg (sq_nonneg η)]
  have h2 : ‖T‖*‖y‖*‖e‖*‖S‖ ≤ 18*g*η := by
    calc
      _ ≤ 3*(3*g)*η*2 := by gcongr
      _ = _ := by ring
  have h3 : ‖T‖*‖p-c*e‖*‖D‖ ≤ 17*η*v+72*η^2 := by
    have hmid : ‖p-c*e‖ ≤ 2*η := by linarith
    calc
      _ ≤ 3*(2*η)*((17/6)*v+12*η) := by gcongr
      _ = _ := by ring
  have hbudget := WastlundQueueTrueCenter.energy_budget g η v hg hg1 hη hη1 hv hvs
  linarith

end WastlundQueueFactorialStep
end
end

/- Source module: QueueFactorialInduction -/
section
noncomputable section
namespace WastlundQueueFactorialInduction

/-- Induction over all degrees in one tilted row. All moments are expressed
in units d!b^d, and e,p are the normalized changes of center. -/
theorem stage (j : ℕ) (U V O R A T y : ℕ → ℂ) (e p c : ℂ) (η : ℝ)
    (hη : 0 ≤ η) (hs : η ≤ 1/50) (he : ‖e‖ ≤ η) (hp : ‖p‖ ≤ η)
    (hc : ‖c‖ ≤ 1) (h₀ : U 0=1) (h₁ : U 1=0)
    (hV : ∀ l ≤ j, ‖V l‖ ≤ 2)
    (hrow : ∀ l, l+1 ≤ j → U (l+1)=A (l+1)*V (l+1)-T (l+1)*c*e*U l+
      T (l+1)*p*(U l-V l))
    (hA : ∀ l, l+1 ≤ j → ‖A (l+1)‖ ≤ 1)
    (hT : ∀ l, l+1 ≤ j → ‖T (l+1)‖ ≤ 3)
    (hExpand : ∀ l, l+2 ≤ j → V (l+2)=O (l+2)+e*V (l+1)+R (l+2))
    (hO : ∀ l, l+2 ≤ j → ‖O (l+2)‖ ≤ 1-2500*η^2)
    (hR : ∀ l, l+2 ≤ j → ‖R (l+2)‖ ≤ 2*η^2)
    (hcoef : ∀ l, l+2 ≤ j → A (l+2)-T (l+2)*c= -T (l+2)*y (l+2))
    (hy : ∀ l, l+2 ≤ j → ‖y (l+2)‖ ≤ 3*(1-‖A (l+2)‖))
    (hgap : ∀ l, l+2 ≤ j → 2*‖1-A (l+1)‖ ≤ (17/6)*Real.sqrt (1-‖A (l+2)‖)) :
    ∀ d ≤ j, ‖U d‖ ≤ 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    obtain _|d := d
    · simp [h₀]
    obtain _|l := d
    · simp [h₁]
    change l+2 ≤ j at hd
    change ‖U (l+2)‖ ≤ 1
    have hl : l+1 ≤ j := by omega
    have hu := ih (l+1) (by omega) hl
    have hu0 := ih l (by omega) (by omega)
    have hD : U (l+1)-V (l+1)=(A (l+1)-1)*V (l+1)-
        T (l+1)*c*e*U l+T (l+1)*p*(U l-V l) := by
      rw [hrow l hl]
      ring
    have hlow : ‖U l-V l‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith [hV l (by omega)])
    have hprev := WastlundQueueFactorialStep.difference _ _ _ _ _ _ _ _ _ η hη
      hD (hV _ hl) (hT _ hl) hc he hp hu0 hlow
    let g := 1-‖A (l+2)‖
    have hg : 0 ≤ g := sub_nonneg.mpr (hA (l+1) hd)
    have hg1 : g ≤ 1 := sub_le_self _ (norm_nonneg _)
    have hsharp : ‖U (l+1)-V (l+1)‖ ≤ (17/6)*Real.sqrt g+12*η :=
      hprev.trans (add_le_add (hgap l hd) le_rfl)
    have hflow : U (l+2)=A (l+2)*(O (l+2)+R (l+2))-T (l+2)*y (l+2)*e*V (l+1)+
        T (l+2)*(p-c*e)*(U (l+1)-V (l+1)) := by
      rw [hrow (l+1) hd,hExpand l hd]
      linear_combination (e*V (l+1))*(hcoef l hd)
    exact WastlundQueueFactorialStep.advance _ _ _ _ _ _ _ _ _ _ _ η g (Real.sqrt g)
      hη hs hg hg1 (Real.sqrt_nonneg _) (Real.sq_sqrt hg) (by dsimp [g]; ring)
      hflow (hO _ hd) (hR _ hd) (hT (l+1) hd) (hy _ hd) he (hV _ hl) hp hc hsharp

end WastlundQueueFactorialInduction
end
end

/- Source module: QueueEnergyRadius -/
section
noncomputable section
open scoped BigOperators
namespace WastlundQueueEnergyRadius

/-- A positive initial radius avoids divisions by zero even for a row whose
mean does not move. Its squared cost is only one extra unit divided by k. -/
def radius (k : ℕ) (e : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (1/(k:ℝ)+2500*∑ i ∈ Finset.range j, (e (i+1))^2)

theorem positive {k : ℕ} (hk : 0 < k) (e : ℕ → ℝ) (j : ℕ) : 0 < radius k e j := by
  unfold radius
  apply Real.sqrt_pos.mpr
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  positivity

theorem squared {k : ℕ} (hk : 0 < k) (e : ℕ → ℝ) (j : ℕ) :
    (radius k e j)^2=1/(k:ℝ)+2500*∑ i ∈ Finset.range j, (e (i+1))^2 := by
  unfold radius
  rw [Real.sq_sqrt (by positivity)]

theorem step {k : ℕ} (hk : 0 < k) (e : ℕ → ℝ) (j : ℕ) :
    (radius k e (j+1))^2=(radius k e j)^2+2500*(e (j+1))^2 := by
  rw [squared hk,squared hk,Finset.sum_range_succ]
  ring

theorem local_bounds (a b e : ℝ) (ha : 0≤a) (hb : 0<b) (he : 0≤e)
    (hsq : b^2=a^2+2500*e^2) (d : ℕ) (hd : 2≤d) :
    a≤b ∧ e/b≤1/50 ∧ (a/b)^d ≤ 1-2500*(e/b)^2 := by
  have hab : a≤b := le_of_sq_le_sq (by nlinarith [sq_nonneg e]) hb.le
  have he50 : 50*e≤b := le_of_sq_le_sq (by nlinarith [sq_nonneg a]) hb.le
  have eta : e/b≤1/50 := (div_le_iff₀ hb).mpr (by linarith)
  refine ⟨hab,eta,?_⟩
  have hratio : a/b ≤ 1 := (div_le_one hb).mpr hab
  have h0 : 0≤a/b := div_nonneg ha hb.le
  have hid : (a/b)^2=1-2500*(e/b)^2 := by
    field_simp [hb.ne']
    linear_combination -hsq
  rw [←hid]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [pow_add]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ h0 hratio)

theorem terminal_size {k : ℕ} (hk : 0 < k) (e : ℕ → ℝ)
    (he : (∑ i ∈ Finset.range k, (e (i+1))^2) ≤ 8000/(k:ℝ)) :
    radius k e k*Real.sqrt (k:ℝ) ≤ 4500 := by
  have hpos : (0:ℝ)<k := by exact_mod_cast hk
  have hs := (le_div_iff₀ hpos).mp he
  have h2 : (radius k e k*Real.sqrt (k:ℝ))^2 ≤ (4500:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt hpos.le,squared hk,add_mul,div_mul_cancel₀ _ hpos.ne']
    linarith
  exact le_of_sq_le_sq h2 (by norm_num)

theorem terminal {k : ℕ} (hk : 0 < k) (e : ℕ → ℝ) (r : ℂ) (w : ℝ)
    (hw : 0≤w) (hsmall : 18000*Real.sqrt (k:ℝ)*w≤1)
    (hm : ‖r‖/(k:ℝ)≤e k)
    (he : (∑ i ∈ Finset.range k, (e (i+1))^2) ≤ 8000/(k:ℝ)) :
    1+(w:ℂ)*r ≠ 0 ∧ (k:ℝ)*‖(w:ℂ)/(1+(w:ℂ)*r)‖*radius k e k ≤ 1/2 := by
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  let K := Real.sqrt (k:ℝ)
  have hK : 0<K := Real.sqrt_pos.mpr hk'
  have hK2 : K*K=k := by dsimp [K]; rw [←sq,Real.sq_sqrt hk'.le]
  have hmem : k-1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have hl := Finset.single_le_sum (f:=fun i : ℕ => (e (i+1))^2)
    (fun i _ => sq_nonneg _) hmem
  rw [show k-1+1=k by omega] at hl
  have h0 : 0≤e k := (div_nonneg (norm_nonneg _) hk'.le).trans hm
  have hnorm : ‖r‖ ≤ e k*(k:ℝ) := (div_le_iff₀ hk').mp hm
  have hES : e k*K≤90 := by
    apply le_of_sq_le_sq _ (by norm_num : (0:ℝ)≤90)
    have es := (le_div_iff₀ hk').mp (hl.trans he)
    rw [mul_pow,sq K,hK2]
    linarith
  have hwr : w*‖r‖≤1/2 := by
    have h1 := mul_le_mul_of_nonneg_left hnorm hw
    have h2 := mul_le_mul_of_nonneg_left hES (mul_nonneg hw hK.le)
    change 18000*K*w≤1 at hsmall
    rw [←hK2] at h1
    nlinarith only [h1,h2,hsmall]
  have hlower : 1/2 ≤ ‖1+(w:ℂ)*r‖ := by
    have h := norm_sub_le (1+(w:ℂ)*r) ((w:ℂ)*r)
    rw [add_sub_cancel_right,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw] at h
    linarith
  have hden : 0 < ‖1+(w:ℂ)*r‖ := by linarith
  refine ⟨norm_pos_iff.mp hden,?_⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
  have hdiv : w/‖1+(w:ℂ)*r‖≤2*w := (div_le_iff₀ hden).mpr (by nlinarith [mul_le_mul_of_nonneg_left hlower hw])
  have hsize := terminal_size hk e he
  change radius k e k*K ≤ 4500 at hsize
  change 18000*K*w ≤ 1 at hsmall
  have h1 := mul_le_mul_of_nonneg_left hdiv hk'.le
  have h2 := mul_le_mul_of_nonneg_right h1 (positive hk e k).le
  have h3 := mul_le_mul_of_nonneg_left hsize (by positivity : 0≤2*K*w)
  rw [←hK2] at h2 ⊢
  nlinarith only [h2,h3,hsmall]

end WastlundQueueEnergyRadius
end
end

/- Source module: QueueMomentStage -/
section
noncomputable section
namespace WastlundQueueMomentStage
open WastlundQueueMomentUnits WastlundQueueBinomialTranslation

/-- One full row of factorial bounds. The previous row is the array f,
extended by zero at its missing upper degree. -/
theorem bound (j : ℕ) (a b E : ℝ) (s p c : ℂ) (f t A T y : ℕ → ℂ)
    (ha : 0 ≤ a) (hb : 0 < b) (hE : 0 ≤ E) (hbs : b^2=a^2+2500*E^2)
    (hs : ‖s‖ ≤ E) (hp : ‖p‖ ≤ E) (hc : ‖c‖ ≤ 1)
    (hf : ∀ l ≤ j, ‖f l‖ ≤ size a l) (h0 : t 0=1) (h1 : t 1=0)
    (hrow : ∀ l, l+1 ≤ j → t (l+1)=A (l+1)*tr s (l+1) f-
      ((l:ℂ)+1)*T (l+1)*c*s*t l+
      ((l:ℂ)+1)*T (l+1)*p*(t l-tr s l f))
    (hA : ∀ l, l+1 ≤ j → ‖A (l+1)‖ ≤ 1)
    (hT : ∀ l, l+1 ≤ j → ‖T (l+1)‖ ≤ 3)
    (hcoef : ∀ l, l+2 ≤ j → A (l+2)-T (l+2)*c= -T (l+2)*y (l+2))
    (hy : ∀ l, l+2 ≤ j → ‖y (l+2)‖ ≤ 3*(1-‖A (l+2)‖))
    (hgap : ∀ l, l+2 ≤ j → 2*‖1-A (l+1)‖ ≤ (17/6)*Real.sqrt (1-‖A (l+2)‖)) :
    ∀ l ≤ j, ‖t l‖ ≤ size b l := by
  let η := E/b
  let U l := unit b l (t l)
  let V l := unit b l (tr s l f)
  let O l := unit b l (f l)
  let R l := unit b l (tr s l f-f l-(l:ℂ)*s*tr s (l-1) f)
  obtain ⟨hab,hsmall,_⟩ := WastlundQueueEnergyRadius.local_bounds a b E ha hb hE hbs 2 le_rfl
  have hη : 0 ≤ η := div_nonneg hE hb.le
  have hηb : η*b=E := div_mul_cancel₀ E hb.ne'
  have he' : ‖s‖ ≤ η*b := hηb.symm ▸ hs
  have hf' (l : ℕ) (hl : l ≤ j) : ‖f l‖ ≤ (l.factorial:ℝ)*b^l :=
    (hf l hl).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab l) (by positivity))
  have hscale (x : ℂ) (hx : ‖x‖ ≤ E) : ‖x/(b:ℂ)‖ ≤ η := by
    simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
    exact div_le_div_of_nonneg_right hx hb.le
  have hV (l : ℕ) (hl : l ≤ j) : ‖V l‖ ≤ 2 := by
    apply (norm_bound hb l _ _).mpr
    rw [mul_comm (size b l)]
    exact WastlundQueueFactorialTranslation.shifted l s b η hb.le hη
      (hsmall.trans (by norm_num)) he' f (fun d h => hf' d (h.trans hl))
  have hS := WastlundQueueFactorialInduction.stage j U V O R A T y (s/(b:ℂ)) (p/(b:ℂ)) c η
    hη hsmall (hscale s hs) (hscale p hp) hc
    (by simp [U,unit,coeff,size,h0]) (by simp [U,unit,h1]) hV
    (fun l hl => WastlundQueueMomentUnits.row hb l _ _ _ _ _ _ _ _ _ (hrow l hl)) hA hT
    (fun l _ => by
      dsimp only [V,O,R]
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,show l+2-1=l+1 by omega,
        show (l:ℂ)+1+1=(l:ℂ)+2 by ring] using
        WastlundQueueMomentUnits.shift hb (l+1) (tr s (l+2) f) (f (l+2)) s (tr s (l+1) f))
    (fun l hl => (WastlundQueueMomentUnits.old ha hb (l+2) _ (hf _ hl)).trans
      (WastlundQueueEnergyRadius.local_bounds a b E ha hb hE hbs (l+2) (by omega)).2.2)
    (fun l hl => by
      apply (norm_bound hb _ _ _).mpr
      have h := WastlundQueueFactorialTranslation.remainder l s b η hb.le hη
        (hsmall.trans (by norm_num)) he' f (fun d h => hf' d (h.trans hl))
      dsimp only [size]
      simp only [Nat.cast_add,Nat.cast_ofNat,show l+2-1=l+1 by omega]
      convert h using 1 <;> ring)
    hcoef hy hgap
  intro l hl
  simpa only [mul_one] using (norm_bound hb l (t l) 1).mp (hS l hl)

end WastlundQueueMomentStage
end
end

/- Source module: QueuePhysicalCenteredBounds -/
section
noncomputable section
namespace WastlundQueuePhysicalCenteredBounds
open WastlundQueueScaledDeathRow WastlundQueueActualCentered WastlundQueueStageGeometry
open WastlundQueuePhysicalGeometry WastlundQueueMomentUnits WastlundQueueEnergyRadius

def energy (m n k : ℕ) (z : ℂ) (j : ℕ) : ℝ :=
  max ‖r m n k z j-r m n k z (j-1)‖ (‖r m n k z j‖/(j:ℝ))

theorem nonnegative (m n k : ℕ) (z : ℂ) (j : ℕ) : 0 ≤ energy m n k z j :=
  (norm_nonneg _).trans (le_max_left _ _)

theorem all_degrees {m n k : ℕ} (z : ℂ) (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hthin : (k:ℝ)/m ≤ 1/30) (hz : ‖z‖ < ((m:ℝ)*n)/k) (i : ℕ) (hi : i ≤ k) :
    ∀ d ≤ i, ‖centered m n k z i d‖ ≤ size (radius k (energy m n k z) i) d := by
  induction i with
  | zero =>
    intro d hd
    have : d=0 := by omega
    subst d
    simp [centered,WastlundQueueBinomialTranslation.tr,base hk hm hn hz 0 (by omega),size]
  | succ i ih =>
    let J := i+1
    let b := radius k (energy m n k z) J
    let a := radius k (energy m n k z) i
    let E := energy m n k z J
    let s := r m n k z i-r m n k z J
    let p := r m n k z J/(J:ℂ)
    let x := X m n k J z
    let t := thin m J
    have hJ : 0 < J := by dsimp [J]; omega
    have hJk : J ≤ k := hi
    have hJ0 : (0:ℝ) ≤ J := by positivity
    have hs : ‖s‖ ≤ E := by
      simp only [E,energy,J,Nat.add_sub_cancel,s,norm_sub_rev (r m n k z i)]
      exact le_max_left _ _
    have hp : ‖p‖ ≤ E := by
      simp only [p,E,energy,norm_div,Complex.norm_natCast]
      exact le_max_right _ _
    have hf (l : ℕ) (hl : l ≤ J) : ‖previous m n k z i l‖ ≤ size a l := by
      by_cases h : l ≤ i
      · simpa only [previous,if_pos h] using ih (by omega) l h
      · simp only [previous,if_neg h,norm_zero]
        exact (WastlundQueueMomentUnits.positive (WastlundQueueEnergyRadius.positive hk _ i) l).le
    obtain ⟨ht,hx,hix⟩ := row_geometry hk hm hn hi hthin hz
    obtain ⟨ha,hT,hy,hgap⟩ := all_bounds hJ t x ht hx hix
    apply WastlundQueueMomentStage.bound J a b E s p (keep J) (previous m n k z i)
      (centered m n k z J) (carry J t x) (gain J t x) (previousFraction J)
      (WastlundQueueEnergyRadius.positive hk _ i).le (WastlundQueueEnergyRadius.positive hk _ J)
      (nonnegative m n k z J) (step hk _ i) hs hp (keep_bound hJ) hf
    · exact base hk hm hn hz J hi
    · exact first_center hk hm hn hz J hi
    · intro l hl
      have hnorm : gain J t x (l+1)*(1+((l:ℂ)+1)*gamma m n k J z)=1 := by
        simpa only [Nat.cast_add,Nat.cast_one] using
          (WastlundQueuePhysicalGeometry.normalize hk hm hn hi hl hz)
      have h := WastlundQueueActualCentered.row hk hm hn hi hl hz hnorm
      dsimp only [carry,WastlundQueueCenteredPivot.A,keep,s,p,gain,fraction,J] at h ⊢
      push_cast at h ⊢
      exact h
    · exact ha
    · exact hT
    · exact fun l _ => WastlundQueueStageGeometry.coeff hJ t x l
    · exact hy
    · exact hgap

end WastlundQueuePhysicalCenteredBounds
end
end

/- Source module: QueueDegreeOneStep -/
section
noncomputable section
namespace WastlundQueueDegreeOne

/-- One first-degree row, with real holding size and real disk mark. -/
def hold (t a : ℝ) (u : ℂ) : ℂ := (t:ℂ)*(1-(a:ℂ)*u)

theorem lower_hold (t a : ℝ) (u : ℂ) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hu : ‖u‖ ≤ 1) : 1+t*(1-a) ≤ ‖1+hold t a u‖ := by
  have h := mul_le_mul_of_nonneg_left ((Complex.re_le_norm u).trans hu) ha
  have he : (1+hold t a u).re = 1+t*(1-a*u.re) := by
    simp [hold,Complex.mul_re]
  apply le_trans _ (Complex.re_le_norm _)
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left h ht]

theorem hold_ne (t a : ℝ) (u : ℂ) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (hu : ‖u‖ ≤ 1) : 1+hold t a u ≠ 0 := by
  have h := lower_hold t a u ht ha hu
  apply norm_pos_iff.mp
  linarith only [h,mul_nonneg ht (sub_nonneg.mpr ha1)]

/-- Sharp comparison to the real mark -1, including vanishing first holding. -/
theorem transfer_sharp (s t a d : ℝ) (u : ℂ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (ha1 : a ≤ 1) (hd1 : d ≤ 1)
    (hsorted : t*d ≤ (1+t)*a) (hu : ‖u‖ ≤ 1) :
    ‖hold s a u/(1+hold t d u)‖ ≤ s*(1+a)/(1+t*(1+d)) := by
  let b := t*d/(1+t)
  have hc : 0 < 1+t := by linarith
  have hb : 0 ≤ b := div_nonneg (mul_nonneg ht hd) hc.le
  have hba : b ≤ a := (div_le_iff₀ hc).mpr (by linarith only [hsorted])
  have hp := WastlundQueuePivotRatio.paired a b u hb hba ha1 hu
  have hbc : (1+t)*b=t*d := by dsimp [b]; field_simp
  have hc1 : 1+t*(1+d)=(1+t)*(1+b) := by linarith only [hbc]
  have hn : 1+hold t d u = ((1+t:ℝ):ℂ)*(1-(b:ℂ)*u) := by
    have e : (((1+t)*b:ℝ):ℂ)=((t*d:ℝ):ℂ) := congrArg Complex.ofReal hbc
    push_cast at e ⊢
    unfold hold
    linear_combination u*e
  have hn0 := norm_pos_iff.mpr (hold_ne t d u ht hd hd1 hu)
  rw [norm_div,div_le_div_iff₀ hn0 (by positivity : 0<1+t*(1+d))]
  rw [hn,norm_mul,show ‖((1+t:ℝ):ℂ)‖=1+t by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]]
  rw [show ‖hold s a u‖=s*‖1-(a:ℂ)*u‖ by simp [hold,norm_mul,abs_of_nonneg hs],hc1]
  nlinarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hs hc.le)]

theorem transfer_bound (s t a d j : ℝ) (u : ℂ) (hs : 0 ≤ s) (hst : s ≤ t)
    (ha : 0 ≤ a) (had : a ≤ d) (hd : d ≤ 1) (hj : 0 < j)
    (hsorted : t*d ≤ (1+t)*a) (hsz : 1+t*(1+d) ≤ 3*j) (hu : ‖u‖ ≤ 1) :
    ‖hold s a u/(1+hold t d u)‖ ≤ 1-1/(3*j) := by
  have ht := hs.trans hst
  have h := transfer_sharp s t a d u hs ht ha (ha.trans had) (had.trans hd) hd hsorted hu
  have hprod : s*(1+a) ≤ t*(1+d) := mul_le_mul hst (by linarith) (by linarith) ht
  have hc : 0 < 1+t*(1+d) := by nlinarith only [mul_nonneg ht (show 0 ≤ 1+d by linarith)]
  have hrec : 1/(3*j) ≤ 1/(1+t*(1+d)) := one_div_le_one_div_of_le hc hsz
  calc
    _ ≤ s*(1+a)/(1+t*(1+d)) := h
    _ ≤ (t*(1+d))/(1+t*(1+d)) := div_le_div_of_nonneg_right hprod hc.le
    _ = 1-1/(1+t*(1+d)) := by field_simp; ring
    _ ≤ _ := by linarith

/-- Consecutive literal first-degree rows imply the divided-increment recurrence. -/
theorem increment {r₂ r₁ r₀ G₂ G₁ h₂ h₁ : ℂ}
    (e₂ : (1+G₂)*r₂=G₂*r₁+h₂) (e₁ : (1+G₁)*r₁=G₁*r₀+h₁)
    (hne : 1+G₂ ≠ 0) :
    r₂-r₁=(G₁/(1+G₂))*(r₁-r₀)+(h₂-h₁)/(1+G₂) := by
  field_simp [hne]
  linear_combination e₂-e₁

end WastlundQueueDegreeOne
end
end

/- Source module: QueueDegreeOneCoefficients -/
section
noncomputable section
namespace WastlundQueueDegreeOne

/-- The second parameter is the excess of the shorter board dimension over rank. -/
def mark (k b x : ℝ) := (k+b)*x/(k*(b+x))
def weight (m x : ℝ) := m*(x-1)/(m-x)
def drive (m k x : ℝ) := m*x/(k*(m-x))
def rowG (m k b x : ℝ) (u : ℂ) := hold (weight m x) (mark k b x) u

theorem mark_bounds {k b x : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hx : 0 < x) (hxk : x ≤ k) :
    0 ≤ mark k b x ∧ mark k b x ≤ 1 := by
  unfold mark
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  nlinarith only [mul_nonneg hb (sub_nonneg.mpr hxk)]

theorem weight_bounds {m x : ℝ} (hx : 1 ≤ x) (hm : 3*x ≤ m) :
    x-1 ≤ weight m x ∧ weight m x ≤ 3*(x-1)/2 := by
  have hp : 0 < m-x := by linarith
  unfold weight
  constructor
  · apply (le_div_iff₀ hp).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x by linarith)]
  · apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hm)]

theorem weight_step {m x : ℝ} (hx : 2 ≤ x) (hm : x < m) :
    weight m x-weight m (x-1)=m*(m-1)/((m-x)*(m-x+1)) := by
  unfold weight
  field_simp [show m-x ≠ 0 by linarith,show m-(x-1) ≠ 0 by linarith,show m-x+1 ≠ 0 by linarith]
  <;> ring

theorem drive_step {m k x : ℝ} (hk : 0 < k) (hxm : x < m) :
    drive m k x-drive m k (x-1)=m^2/(k*(m-x)*(m-x+1)) := by
  unfold drive
  field_simp [hk.ne',show m-x ≠ 0 by linarith,show m-(x-1) ≠ 0 by linarith,show m-x+1 ≠ 0 by linarith]
  <;> ring

theorem drive_step_bounds {m k x : ℝ} (hk : 0 < k) (hx : 1 ≤ x) (hm : 30*x ≤ m) :
    0 ≤ drive m k x-drive m k (x-1) ∧ drive m k x-drive m k (x-1) ≤ 2/k := by
  have hp : 0 < m-x := by linarith
  have hq : 0 < m-x+1 := by linarith
  rw [drive_step hk (by linarith)]
  refine ⟨by positivity, (div_le_div_iff₀ (mul_pos (mul_pos hk hp) hq) hk).mpr ?_⟩
  have h : m^2 ≤ 2*(m-x)*(m-x+1) := by
    nlinarith only [mul_nonneg (show 0 ≤ m-4*x by linarith) (show 0 ≤ m by linarith),
      sq_nonneg x, hp.le]
  nlinarith only [mul_le_mul_of_nonneg_right h hk.le]

/-- Sorting the board is used precisely at m ≥ b+x in the disk comparison. -/
theorem sorted_transfer {m k b x : ℝ} (u : ℂ) (hk : 0 < k) (hb : 0 ≤ b)
    (hx : 2 ≤ x) (hxk : x ≤ k) (hm : 30*k ≤ m) (hsort : b+k ≤ m) (hu : ‖u‖ ≤ 1) :
    ‖rowG m k b (x-1) u/(1+rowG m k b x u)‖ ≤ 1-1/(3*x) := by
  have hx0 : 0 < x := by linarith
  have hxp : 0 < x-1 := by linarith
  have hp : 0 < m-x := by linarith
  have hq : 0 < b+(x-1) := by linarith
  have hr : 0 < b+x := by linarith
  obtain ⟨ha,ha1⟩ := mark_bounds hk hb hxp (by linarith : x-1 ≤ k)
  obtain ⟨hd,hd1⟩ := mark_bounds hk hb hx0 hxk
  obtain ⟨ht,hsize⟩ := weight_bounds (by linarith : 1 ≤ x) (by linarith : 3*x ≤ m)
  have hs : 0 ≤ weight m (x-1) := by
    apply le_trans (by linarith : 0 ≤ x-1-1)
    exact (weight_bounds (by linarith) (by linarith)).1
  have hst : weight m (x-1) ≤ weight m x := by
    apply sub_nonneg.mp
    rw [weight_step hx (by linarith)]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hp.le (by linarith))
  have had : mark k b (x-1) ≤ mark k b x := by
    unfold mark
    apply (div_le_div_iff₀ (mul_pos hk hq) (mul_pos hk hr)).mpr
    nlinarith only [mul_nonneg (mul_nonneg hk.le (show 0 ≤ k+b by linarith)) hb]
  have hgap : (1+weight m x)*mark k b (x-1)-weight m x*mark k b x =
      x*(x-1)*(k+b)*(m-(b+x))/((m-x)*k*(b+(x-1))*(b+x)) := by
    unfold weight mark
    field_simp [hp.ne',hk.ne',hq.ne',hr.ne'] <;> ring
  have hsrt : weight m x*mark k b x ≤ (1+weight m x)*mark k b (x-1) := by
    apply sub_nonneg.mp
    rw [hgap]
    have hn : 0 ≤ m-(b+x) := by linarith
    positivity
  apply transfer_bound _ _ _ _ _ _ hs hst ha had hd1 hx0 hsrt _ hu
  have he := mul_le_mul_of_nonneg_left (by linarith only [hd1] : 1+mark k b x ≤ 2)
    (hs.trans hst)
  linarith only [he,hsize]

theorem high_lower {m k b x : ℝ} (u : ℂ) (hk : 0 < k) (hb : k ≤ b)
    (hx : 1 ≤ x) (hxk : x ≤ k) (hm : 30*k ≤ m) (hu : ‖u‖ ≤ 1) :
    1+(x-1)*((k-x)/(2*k)) ≤ ‖1+rowG m k b x u‖ := by
  have hb0 : 0 < b := hk.trans_le hb
  have hx0 : 0 < x := by linarith
  have hp : 0 < k*(b+x) := by positivity
  have he : (k-x)/(2*k) ≤ 1-mark k b x := by
    have hid : 1-mark k b x=b*(k-x)/(k*(b+x)) := by
      unfold mark
      field_simp [hk.ne',show b+x ≠ 0 by linarith] <;> ring
    rw [hid]
    apply (div_le_div_iff₀ (by positivity) hp).mpr
    nlinarith only [mul_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hxk)) (show 0 ≤ b-x by linarith)]
  have hwt := (weight_bounds hx (by linarith : 3*x ≤ m)).1
  obtain ⟨ha,ha1⟩ := mark_bounds hk (by linarith : 0 ≤ b) (by linarith : 0 < x) hxk
  have ht : 0 ≤ weight m x := by linarith only [hwt,hx]
  have hmul := mul_le_mul hwt he (div_nonneg (sub_nonneg.mpr hxk) (by positivity)) ht
  exact (by linarith only [hmul] : 1+(x-1)*((k-x)/(2*k)) ≤ 
    1+weight m x*(1-mark k b x)).trans (lower_hold _ _ u ht ha hu)

end WastlundQueueDegreeOne
end
end

/- Source module: QueueDegreeOneLowCoefficients -/
section
noncomputable section
namespace WastlundQueueDegreeOne

def window (m x : ℝ) := 1/((m-x)*(m-x+1))
def recoil (b x : ℝ) := b*(b+1)/((b+x)*(b+x-1))
def multiplier (m k b : ℝ) := m*(k+b)/(k*(m+b))
def du (m x : ℝ) := m*(m-1)*window m x
def dv (m k b x : ℝ) := multiplier m k b*(du m x-recoil b x)
def forcing (m x : ℝ) := m^2*window m x

theorem differences {m k b x : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hx : 2 ≤ x) (hm : x < m) :
    weight m x-weight m (x-1)=du m x ∧
    weight m x*mark k b x-weight m (x-1)*mark k b (x-1)=dv m k b x ∧
    k*(drive m k x-drive m k (x-1))=forcing m x := by
  have h0 : m+b ≠ 0 := by linarith
  have h1 : m-x ≠ 0 := by linarith
  have h2 : m-x+1 ≠ 0 := by linarith
  have h3 : m-(x-1) ≠ 0 := by linarith
  have h4 : b+x ≠ 0 := by linarith
  have h5 : b+x-1 ≠ 0 := by linarith
  have h6 : b+(x-1) ≠ 0 := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [weight_step hx hm]
    unfold du window
    ring
  · unfold weight mark dv multiplier du window recoil
    field_simp [hk.ne',h0,h1,h2,h3,h4,h5,h6] <;> ring
  · rw [drive_step hk hm]
    unfold forcing window
    field_simp [hk.ne',h1,h2] <;> ring

theorem window_pos {m x : ℝ} (hm : x < m) : 0 < window m x := by
  unfold window
  exact one_div_pos.mpr (mul_pos (sub_pos.mpr hm) (by linarith))

theorem window_step {m x : ℝ} (hm : x < m) : window m (x-1) ≤ window m x := by
  unfold window
  apply one_div_le_one_div_of_le (mul_pos (sub_pos.mpr hm) (by linarith))
  nlinarith only [sub_pos.mpr hm]

theorem recoil_bounds {b x : ℝ} (hb : 0 ≤ b) (hx : 2 ≤ x) : 0 ≤ recoil b x ∧ recoil b x ≤ 1 := by
  have h0 : 0 ≤ b*(b+1) := by positivity
  have hp : 0 < (b+x)*(b+x-1) := mul_pos (by linarith) (by linarith)
  refine ⟨div_nonneg h0 hp.le,(div_le_one hp).mpr ?_⟩
  nlinarith only [mul_nonneg (show 0 ≤ 2*b+x by linarith) (show 0 ≤ x-1 by linarith)]

theorem recoil_step {b x : ℝ} (hb : 0 ≤ b) (hx : 3 ≤ x) : recoil b x ≤ recoil b (x-1) := by
  unfold recoil
  apply div_le_div_of_nonneg_left (by positivity) (mul_pos (by linarith) (by linarith))
  nlinarith only [hb,hx]

theorem multiplier_bounds {m k b : ℝ} (hk : 0 < k) (hm : 0 < m) (hb : 0 ≤ b) (hb' : b ≤ k) :
    0 ≤ multiplier m k b ∧ multiplier m k b ≤ 2 := by
  unfold multiplier
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith only [mul_nonneg hm.le (sub_nonneg.mpr hb'),mul_nonneg hk.le hb]

theorem low_coeff_bounds {m k b x : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hb' : b ≤ k)
    (hx : 2 ≤ x) (hm : 30*x ≤ m) :
    0 ≤ forcing m x ∧ forcing m x ≤ 2 ∧ 0 ≤ du m x ∧ du m x ≤ 2 ∧
    0 ≤ dv m k b x ∧ dv m k b x ≤ 3 := by
  have hp : 0 < m-x := by linarith
  have hq : 0 < m-x+1 := by linarith
  have hw := (window_pos (by linarith : x < m)).le
  obtain ⟨hr,hr1⟩ := recoil_bounds hb hx
  obtain ⟨hc,hc2⟩ := multiplier_bounds (m:=m) hk (by linarith) hb hb'
  have hf : forcing m x ≤ 3/2 := by
    unfold forcing window
    rw [mul_one_div]
    apply (div_le_iff₀ (mul_pos hp hq)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ m-6*x by linarith) (show 0 ≤ m by linarith),
      sq_nonneg x,hp.le]
  have huf : du m x ≤ forcing m x := by
    unfold du forcing
    exact mul_le_mul_of_nonneg_right (by nlinarith only [show 0 ≤ m by linarith]) hw
  have hu1 : 1 ≤ du m x := by
    unfold du window
    rw [mul_one_div]
    apply (le_div_iff₀ (mul_pos hp hq)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ 2*m-x by linarith)]
  have hd : 0 ≤ du m x-recoil b x := by linarith
  refine ⟨mul_nonneg (sq_nonneg _) hw,by linarith,by linarith,by linarith,mul_nonneg hc hd,?_⟩
  unfold dv
  have hi := mul_le_mul hc2 (by linarith : du m x-recoil b x ≤ 3/2) hd (by norm_num)
  linarith only [hi]

theorem low_coeff_step {m k b x : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hb' : b ≤ k)
    (hx : 3 ≤ x) (hm : x < m) :
    forcing m (x-1) ≤ forcing m x ∧ du m (x-1) ≤ du m x ∧ dv m k b (x-1) ≤ dv m k b x := by
  have hw := window_step hm
  have hf := mul_le_mul_of_nonneg_left hw (sq_nonneg m)
  have hU := mul_le_mul_of_nonneg_left hw (mul_nonneg (by linarith : 0 ≤ m) (by linarith : 0 ≤ m-1))
  have hu : du m (x-1) ≤ du m x := hU
  refine ⟨hf,hu,?_⟩
  exact mul_le_mul_of_nonneg_left (sub_le_sub hu (recoil_step hb hx))
    (multiplier_bounds (m:=m) hk (by linarith) hb hb').1

end WastlundQueueDegreeOne
end
end

/- Source module: QueueDegreeOneGap -/
section
noncomputable section
namespace WastlundQueueDegreeOne

def tilt (m k b x : ℝ) := (b/k)*((x-1)/(b+x))*(m/(m-x))
def denom (m k b x : ℝ) (u : ℂ) :=
  1+(du m x:ℂ)-(dv m k b x:ℂ)*u

theorem tilt_identity {m k b x : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hx : 0 < x) (hm : x < m) :
    weight m x*(1-mark k b x)=(k-x)*tilt m k b x := by
  unfold weight mark tilt
  field_simp [hk.ne',show b+x ≠ 0 by linarith,show m-x ≠ 0 by linarith] <;> ring

theorem tilt_step {m k b x : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hx : 2 ≤ x) (hm : x < m) :
    tilt m k b (x-1) ≤ tilt m k b x := by
  have hL : (x-1-1)/(b+(x-1)) ≤ (x-1)/(b+x) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith only [hb]
  have hR : m/(m-(x-1)) ≤ m/(m-x) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  unfold tilt
  apply mul_le_mul (mul_le_mul_of_nonneg_left hL (div_nonneg hb hk.le)) hR
    (div_nonneg (by linarith) (by linarith))
  exact mul_nonneg (div_nonneg hb hk.le) (div_nonneg (by linarith) (by linarith))

theorem tilt_bound {m k b x : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hb1 : b ≤ k)
    (hx : 1 ≤ x) (hxk : x ≤ k) (hm : 30*k ≤ m) : tilt m k b x ≤ 15/29 := by
  have hx0 : 0 < b+x := by linarith
  have hkb : 0 < k+b := by linarith
  have hp : 0 < m-x := by linarith
  have hleft : (b/k)*((x-1)/(b+x)) ≤ 1/2 := by
    have ha := (mark_bounds hk hb (by linarith : 0 < x) hxk).2
    have hae : (k+b)*x ≤ k*(b+x) := (div_le_one (mul_pos hk hx0)).mp ha
    have hid : (b/k)*((x-1)/(b+x)) = b*(x-1)/(k*(b+x)) := by field_simp [hk.ne',hx0.ne'] <;> ring
    rw [hid]
    apply (div_le_iff₀ (mul_pos hk hx0)).mpr
    nlinarith only [hae,mul_nonneg (sub_nonneg.mpr hb1) (show 0 ≤ x by linarith),hb]
  have hright : m/(m-x) ≤ 30/29 := (div_le_iff₀ hp).mpr (by linarith)
  have hprod := mul_le_mul hleft hright (div_nonneg (by linarith) hp.le) (by norm_num)
  unfold tilt
  linarith only [hprod]

theorem low_denom {m k b x : ℝ} (u : ℂ) (hk : 0 < k) (hb : 0 ≤ b) (hb1 : b ≤ k)
    (hx : 2 ≤ x) (hxk : x ≤ k) (hm : 30*k ≤ m) (hu : ‖u‖ ≤ 1) :
    12/25 ≤ ‖denom m k b x u‖ := by
  have tr := tilt_step (m:=m) hk hb hx (by linarith)
  have tb := tilt_bound (m:=m) hk hb hb1 (by linarith : 1 ≤ x-1) (by linarith) hm
  have te := tilt_identity (m:=m) hk hb (by linarith : 0 < x) (by linarith)
  have tp := tilt_identity (m:=m) hk hb (by linarith : 0 < x-1) (by linarith)
  obtain ⟨hU,hV,hf⟩ := differences (m:=m) hk hb hx (by linarith)
  obtain ⟨_,_,_,_,hV0,_⟩ := low_coeff_bounds (m:=m) hk hb hb1 hx (by linarith)
  have he : 1+du m x-dv m k b x ≥ 1-tilt m k b (x-1) := by
    nlinarith only [te,tp,hU,hV,mul_le_mul_of_nonneg_left tr (sub_nonneg.mpr hxk)]
  have hz := mul_le_mul_of_nonneg_left ((Complex.re_le_norm u).trans hu) hV0
  have hr : (denom m k b x u).re=1+du m x-dv m k b x*u.re := by
    simp [denom,Complex.mul_re]
  have hn := Complex.re_le_norm (denom m k b x u)
  rw [hr] at hn
  linarith only [he,tb,hz,hn]

theorem denom_eq {m k b x : ℝ} (u : ℂ) (hk : 0 < k) (hb : 0 ≤ b) (hx : 2 ≤ x) (hm : x < m) :
    denom m k b x u=1+rowG m k b x u-rowG m k b (x-1) u := by
  obtain ⟨hU,hV,hf⟩ := differences (m:=m) hk hb hx hm
  have eu := congrArg Complex.ofReal hU
  have ev := congrArg Complex.ofReal hV
  push_cast at eu ev
  unfold denom rowG hold
  linear_combination -eu+u*ev

end WastlundQueueDegreeOne
end
end

/- Source module: QueueDegreeOneAbel -/
section
noncomputable section
namespace WastlundQueueDegreeOne

theorem inverse_gap {P : ℂ} (hP : 12/25 ≤ ‖P‖) : ‖P⁻¹‖ ≤ 21/10 := by
  rw [norm_inv,←one_div]
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

theorem divided_variation {P Q : ℂ} {f g L : ℝ} (hg : 0 ≤ g) (hf : g ≤ f) (hg2 : g ≤ 2)
    (hP : 12/25 ≤ ‖P‖) (hQ : 12/25 ≤ ‖Q‖) (hd : ‖Q-P‖ ≤ L) :
    ‖(f:ℂ)/P-(g:ℂ)/Q‖ ≤ 3*(f-g)+9*L := by
  have hp : P ≠ 0 := norm_pos_iff.mp (by linarith)
  have hq : Q ≠ 0 := norm_pos_iff.mp (by linarith)
  have hid : (f:ℂ)/P-(g:ℂ)/Q =
      ((f-g:ℝ):ℂ)*P⁻¹+(g:ℂ)*P⁻¹*(Q-P)*Q⁻¹ := by
    push_cast
    field_simp [hp,hq] <;> ring
  rw [hid]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg,
    abs_of_nonneg (sub_nonneg.mpr hf)]
  have hiP := inverse_gap hP
  have hiQ := inverse_gap hQ
  have e₁ := mul_le_mul_of_nonneg_left hiP (sub_nonneg.mpr hf)
  have hL : 0 ≤ L := (norm_nonneg (Q-P)).trans hd
  have e₂ : g*‖P⁻¹‖*‖Q-P‖*‖Q⁻¹‖ ≤ 2*(21/10)*L*(21/10) := by
    gcongr
  linarith only [e₁,e₂,sub_nonneg.mpr hf,(norm_nonneg (Q-P)).trans hd]

theorem denominator_variation {A B C D : ℝ} {u : ℂ} (hA : C ≤ A) (hB : D ≤ B) (hu : ‖u‖ ≤ 1) :
    ‖(1+(C:ℂ)-(D:ℂ)*u)-(1+(A:ℂ)-(B:ℂ)*u)‖ ≤ A-C+(B-D) := by
  have he : (1+(C:ℂ)-(D:ℂ)*u)-(1+(A:ℂ)-(B:ℂ)*u) =
      ((B-D:ℝ):ℂ)*u-((A-C:ℝ):ℂ) := by push_cast; ring
  rw [he]
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hA),
    abs_of_nonneg (sub_nonneg.mpr hB)]
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hB)]

theorem recenter_step {s q P G Z D : ℂ} (hZ : Z ≠ 0)
    (hs : s=G/Z*q+D/Z) (hP : (Z-G)*P=D) : s-P=G/Z*(q-P) := by
  rw [hs]
  field_simp [hZ]
  linear_combination -hP

end WastlundQueueDegreeOne
end
end

/- Source module: QueueDegreeOneRows -/
section
noncomputable section
namespace WastlundQueueDegreeOne

def Rows (m b : ℝ) (k : ℕ) (u : ℂ) (r : ℕ→ℂ) : Prop :=
  ∀ j < k, (1+rowG m k b ((j:ℝ)+1) u)*r (j+1)=
    rowG m k b ((j:ℝ)+1) u*r j+(drive m k ((j:ℝ)+1):ℂ)

def delta (r : ℕ→ℂ) (j : ℕ) := r (j+1)-r j

theorem first_step {m b : ℝ} {k : ℕ} {u : ℂ} {r : ℕ→ℂ}
    (hk : 0 < k) (hm : 30*(k:ℝ) ≤ m) (h0 : r 0=0) (rows : Rows m b k u r) :
    ‖delta r 0‖ ≤ 2/(k:ℝ) := by
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have he := rows 0 hk
  simp [rowG,hold,weight] at he
  obtain ⟨ha,hb⟩ := drive_step_bounds (m:=m) kr (x:=1) le_rfl (by linarith)
  simp only [sub_self,drive,mul_zero,zero_div,sub_zero] at ha hb
  change 0 ≤ drive m k 1 at ha
  change drive m k 1 ≤ 2/(k:ℝ) at hb
  rw [delta,h0,sub_zero,he]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  exact hb

theorem row_increment {m b : ℝ} {k j : ℕ} {u : ℂ} {r : ℕ→ℂ}
    (hk : 0 < k) (hb : 0 ≤ b) (hm : 30*(k:ℝ) ≤ m) (hu : ‖u‖ ≤ 1) (hj : j+1 < k)
    (rows : Rows m b k u r) :
    let x:ℝ := (j:ℝ)+2
    delta r (j+1) = rowG m k b (x-1) u/(1+rowG m k b x u)*delta r j+
      ((drive m k x-drive m k (x-1):ℝ):ℂ)/(1+rowG m k b x u) := by
  dsimp only
  have kpos : (0:ℝ) < k := by exact_mod_cast hk
  have hxk : (j:ℝ)+2 ≤ k := by exact_mod_cast (show j+2 ≤ k by omega)
  have hx : (1:ℝ) ≤ (j:ℝ)+2 := by linarith only [Nat.cast_nonneg (α:=ℝ) j]
  obtain ⟨ha,ha1⟩ := mark_bounds kpos hb (by positivity : 0 < (j:ℝ)+2) hxk
  have hwt := (weight_bounds (m:=m) hx (by linarith)).1
  have hne := hold_ne _ _ u (show 0 ≤ weight m ((j:ℝ)+2) by linarith) ha ha1 hu
  have he := increment (rows (j+1) hj) (rows j (by omega))
  have hcur : ((j+1:ℕ):ℝ)+1=(j:ℝ)+2 := by push_cast; ring
  have hprev : (j:ℝ)+2-1=(j:ℝ)+1 := by ring
  rw [hcur] at he
  rw [hprev,Complex.ofReal_sub]
  exact he hne

theorem step_norm {m b : ℝ} {k j : ℕ} {u : ℂ} {r : ℕ→ℂ}
    (hk : 0 < k) (hb : 0 ≤ b) (hm : 30*(k:ℝ) ≤ m) (hs : b+k ≤ m)
    (hu : ‖u‖ ≤ 1) (hj : j+1 < k) (rows : Rows m b k u r) :
    let x:ℝ := (j:ℝ)+2
    ‖delta r (j+1)‖ ≤ (1-1/(3*x))*‖delta r j‖+
      (2/(k:ℝ))/‖1+rowG m k b x u‖ := by
  dsimp only
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  have hxk : (j:ℝ)+2 ≤ k := by exact_mod_cast (show j+2 ≤ k by omega)
  have hx : (2:ℝ) ≤ (j:ℝ)+2 := by linarith only [Nat.cast_nonneg (α:=ℝ) j]
  obtain ⟨hv,hv2⟩ := drive_step_bounds (m:=m) kr (show 1 ≤ (j:ℝ)+2 by linarith) (by linarith)
  have ht := sorted_transfer u kr hb hx hxk hm hs hu
  have he := row_increment hk hb hm hu hj rows
  dsimp only at he
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_div ((_:ℝ):ℂ),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv]
  exact add_le_add (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    (div_le_div_of_nonneg_right hv2 (norm_nonneg _))

end WastlundQueueDegreeOne
end
end

/- Source module: QueueHarmonicEnergy -/
section
noncomputable section
open scoped BigOperators

namespace WastlundQueueHarmonicEnergy

/-- tail k r = 1/(r+1) + ... + 1/k for r<k. -/
def tail : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k+1, r => if r < k+1 then tail k r+1/((k:ℝ)+1) else 0

theorem outside {k r : ℕ} (h : k ≤ r) : tail k r=0 := by
  cases k with
  | zero => rfl
  | succ k => simp only [tail,if_neg (by omega : ¬r < k+1)]

theorem nonneg (k r : ℕ) : 0 ≤ tail k r := by
  induction k with
  | zero => simp [tail]
  | succ k ih =>
    simp only [tail]
    split_ifs <;> positivity

theorem sum_tail (k : ℕ) :
    (∑ r ∈ Finset.range k, tail k r)=(k:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hterm (r : ℕ) (hr : r ∈ Finset.range (k+1)) :
        tail (k+1) r=tail k r+1/((k:ℝ)+1) := if_pos (Finset.mem_range.mp hr)
    simp_rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ, outside (le_rfl : k ≤ k),add_zero,ih]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    field_simp

/-- The square sum increases by precisely two minus the new reciprocal. -/
theorem square_step (k : ℕ) :
    (∑ r ∈ Finset.range (k+1), (tail (k+1) r)^2) =
      (∑ r ∈ Finset.range k, (tail k r)^2)+2-1/((k:ℝ)+1) := by
  let a : ℝ := 1/((k:ℝ)+1)
  have ha : ((k:ℝ)+1)*a=1 := by dsimp [a]; field_simp
  have entry (r : ℕ) (hr : r ∈ Finset.range (k+1)) :
      (tail (k+1) r)^2=(tail k r)^2+(2*a)*(tail k r)+a^2 := by
    simp only [tail,if_pos (Finset.mem_range.mp hr)]
    dsimp [a]
    ring
  rw [Finset.sum_congr rfl entry,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.mul_sum,Finset.sum_range_succ (fun r => (tail k r)^2),
    Finset.sum_range_succ (fun r => tail k r),outside (le_rfl : k ≤ k),sum_tail]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    zero_pow (by decide : 2 ≠ 0),add_zero]
  change _ = _ + 2 - a
  linear_combination (a+2)*ha

theorem square_sum_le (k : ℕ) :
    (∑ r ∈ Finset.range k, (tail k r)^2) ≤ 2*(k:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [square_step,Nat.cast_add,Nat.cast_one]
    have h : 0 ≤ 1/((k:ℝ)+1) := by positivity
    linarith

end WastlundQueueHarmonicEnergy
end
end

/- Source module: QueueDegreeOneEnergy -/
section
noncomputable section
open scoped BigOperators
namespace WastlundQueueDegreeOne
open WastlundQueueHarmonicEnergy

theorem tail_first {k r : ℕ} (hr : r<k) :
    tail k r = 1/((r:ℝ)+1)+tail k (r+1) := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge r k with h | h
    · rw [show tail (k+1) r=tail k r+1/((k:ℝ)+1) from if_pos hr,
        show tail (k+1) (r+1)=tail k (r+1)+1/((k:ℝ)+1) from if_pos (by omega), ih h]
      ring
    · have : r=k := by omega
      subst r
      rw [show tail (k+1) k=tail k k+1/((k:ℝ)+1) from if_pos hr,
        outside (le_rfl : k≤k),outside (le_rfl : k+1≤k+1)]
      ring

def layer (k j : ℕ) : ℝ := (60+16*tail k (k-j))/(k:ℝ)

theorem layer_step {k j : ℕ} (hj : j<k) :
    layer k (j+1)=layer k j+16/((k:ℝ)*((k-(j+1):ℕ)+1:ℝ)) := by
  have h : k-(j+1)+1=k-j := by omega
  have he := tail_first (k:=k) (r:=k-(j+1)) (by omega)
  rw [h] at he
  unfold layer
  rw [he]
  have hk : (k:ℝ)≠0 := by exact_mod_cast (show k≠0 by omega)
  have hd : (((k-(j+1):ℕ):ℝ)+1)≠0 := by positivity
  field_simp [hk,hd] <;> ring

theorem layer_nonneg (k j : ℕ) : 0≤layer k j :=
  div_nonneg (by linarith only [nonneg k (k-j)] : 0≤60+16*tail k (k-j)) (Nat.cast_nonneg k)

theorem layer_mono {k j : ℕ} (hj : j<k) : layer k j≤layer k (j+1) := by
  rw [layer_step hj]
  exact le_add_of_nonneg_right (by positivity)

theorem energy_from_steps {k : ℕ} (hk : 0<k) (r : ℕ→ℂ) (h0 : r 0=0)
    (hs : ∀ j<k, ‖r (j+1)-r j‖≤layer k (j+1)) :
    (∑ j ∈ Finset.range k, (max ‖r (j+1)-r j‖ (‖r (j+1)‖/(j+1:ℕ)))^2) ≤ 8000/(k:ℝ) := by
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have hmean (j : ℕ) (hj : j≤k) : ‖r j‖≤(j:ℝ)*layer k j := by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      have h := norm_add_le (r (j+1)-r j) (r j)
      rw [sub_add_cancel] at h
      have hm := mul_le_mul_of_nonneg_left (layer_mono (by omega : j<k)) (Nat.cast_nonneg j)
      push_cast
      nlinarith only [h,hs j (by omega),ih (by omega),hm]
  have hm (j : ℕ) (hj : j ∈ Finset.range k) :
      (max ‖r (j+1)-r j‖ (‖r (j+1)‖/(j+1:ℕ)))^2 ≤ (layer k (j+1))^2 := by
    have hi := Finset.mem_range.mp hj
    apply pow_le_pow_left₀ ((norm_nonneg _).trans (le_max_left _ _)) _ 2
    apply max_le (hs j hi)
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using hmean (j+1) (by omega)
  have er : (∑ j ∈ Finset.range k,(layer k (j+1))^2) =
      ∑ i ∈ Finset.range k, ((60+16*tail k i)/(k:ℝ))^2 := by
    apply Finset.sum_bij (fun j _ => k-(j+1))
    · intro j hj
      exact Finset.mem_range.mpr (by omega)
    · intro j hj i hi e
      simp only [Finset.mem_range] at hj hi
      omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      exact ⟨k-(i+1),Finset.mem_range.mpr (by omega),by omega⟩
    · intro j hj
      rfl
  have ex (i : ℕ) : ((60+16*tail k i)/(k:ℝ))^2 =
      ((3600+1920*tail k i)+256*(tail k i)^2)/(k:ℝ)^2 := by ring
  apply (Finset.sum_le_sum hm).trans
  rw [er]
  simp_rw [ex]
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,sum_tail]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  apply (div_le_div_iff₀ (sq_pos_of_pos kp) kp).mpr
  nlinarith only [mul_le_mul_of_nonneg_right (square_sum_le k) kp.le, sq_nonneg (k:ℝ)]

end WastlundQueueDegreeOne
end
end

/- Source module: QueueDegreeOneLow -/
section
noncomputable section
namespace WastlundQueueDegreeOne
open WastlundQueueHarmonicEnergy

def equilibrium (m k b x : ℝ) (u : ℂ) := (forcing m x:ℂ)/denom m k b x u
def budget (m k b x : ℝ) := 3*forcing m x+9*(du m x+dv m k b x)

theorem equilibrium_bounds {m k b x : ℝ} (u : ℂ) (hk : 0 < k) (hb : 0 ≤ b) (hbk : b ≤ k)
    (hx : 2 ≤ x) (hxk : x ≤ k) (hm : 30*k ≤ m) (hu : ‖u‖ ≤ 1) :
    ‖equilibrium m k b x u‖ ≤ 5 ∧ 0 ≤ budget m k b x ∧ budget m k b x ≤ 51 := by
  obtain ⟨hf0,hf2,hU0,hU2,hV0,hV3⟩ := low_coeff_bounds (m:=m) hk hb hbk hx (by linarith)
  have hd := low_denom u hk hb hbk hx hxk hm hu
  unfold equilibrium budget
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hf0]
  exact ⟨(div_le_iff₀ (by linarith)).mpr (by linarith),by linarith,by linarith⟩

theorem equilibrium_variation {m k b x : ℝ} (u : ℂ) (hk : 0 < k) (hb : 0 ≤ b) (hbk : b ≤ k)
    (hx : 3 ≤ x) (hxk : x ≤ k) (hm : 30*k ≤ m) (hu : ‖u‖ ≤ 1) :
    ‖equilibrium m k b x u-equilibrium m k b (x-1) u‖ ≤ budget m k b x-budget m k b (x-1) := by
  obtain ⟨hg0,hg2,_,_,_,_⟩ := low_coeff_bounds (m:=m) hk hb hbk (by linarith : 2 ≤ x-1) (by linarith)
  obtain ⟨hf,hU,hV⟩ := low_coeff_step (m:=m) hk hb hbk hx (by linarith)
  have hd := denominator_variation hU hV hu
  have v := divided_variation hg0 hf hg2 (low_denom u hk hb hbk (by linarith : 2 ≤ x) hxk hm hu)
    (low_denom u hk hb hbk (by linarith : 2 ≤ x-1) (by linarith) hm hu) hd
  unfold equilibrium budget
  linarith only [v]

theorem scaled_increment {m b : ℝ} {k j : ℕ} {u : ℂ} {r : ℕ→ℂ}
    (hk : 0 < k) (hb : 0 ≤ b) (hb1 : b ≤ k) (hm : 30*(k:ℝ) ≤ m)
    (hu : ‖u‖ ≤ 1) (hj : j+1 < k) (rows : Rows m b k u r) :
    let x:ℝ := (j:ℝ)+2
    (k:ℂ)*delta r (j+1)-equilibrium m k b x u =
      rowG m k b (x-1) u/(1+rowG m k b x u)*((k:ℂ)*delta r j-equilibrium m k b x u) := by
  let x:ℝ := (j:ℝ)+2
  change (k:ℂ)*delta r (j+1)-equilibrium m k b x u =
    rowG m k b (x-1) u/(1+rowG m k b x u)*((k:ℂ)*delta r j-equilibrium m k b x u)
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  have hx : 2 ≤ x := by dsimp [x]; linarith only [Nat.cast_nonneg (α:=ℝ) j]
  have hxk : x ≤ k := by dsimp [x]; exact_mod_cast (show j+2 ≤ k by omega)
  have hp := low_denom u kr hb hb1 hx hxk hm hu
  have hD : denom m k b x u ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨ha,ha1⟩ := mark_bounds kr hb (by linarith : 0 < x) hxk
  have ht := (weight_bounds (m:=m) (by linarith : 1 ≤ x) (by linarith)).1
  have hZ := hold_ne _ _ u (by linarith : 0 ≤ weight m x) ha ha1 hu
  have eq := row_increment hk hb hm hu hj rows
  change delta r (j+1)=rowG m k b (x-1) u/(1+rowG m k b x u)*delta r j+
    ((drive m k x-drive m k (x-1):ℝ):ℂ)/(1+rowG m k b x u) at eq
  have he := (differences (m:=m) kr hb hx (by linarith)).2.2
  have hcast := congrArg Complex.ofReal he
  push_cast at hcast
  apply recenter_step (G:=rowG m k b (x-1) u) (Z:=1+rowG m k b x u)
    (D:=(forcing m x:ℂ)) hZ
  · rw [eq,←hcast]
    push_cast
    ring
  · rw [←denom_eq u kr hb hx (by linarith)]
    unfold equilibrium
    field_simp [hD]

theorem low_tracker {m b : ℝ} {k : ℕ} {u : ℂ} {r : ℕ→ℂ}
    (hk : 0 < k) (hb : 0 ≤ b) (hb1 : b ≤ k) (hm : 30*(k:ℝ) ≤ m) (hs : b+k ≤ m)
    (hu : ‖u‖ ≤ 1) (rows : Rows m b k u r) (j : ℕ) (hj : j+1 < k) :
    ‖(k:ℂ)*delta r (j+1)-equilibrium m k b ((j:ℝ)+2) u‖ ≤ budget m k b ((j:ℝ)+2) := by
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  induction j with
  | zero =>
    have h := scaled_increment hk hb hb1 hm hu hj rows
    have hzero : rowG m k b (2-1) u=0 := by norm_num [rowG,hold,weight]
    simp only [Nat.cast_zero,zero_add] at h
    rw [hzero,zero_div,zero_mul] at h
    have hz := (equilibrium_bounds (m:=m) u kr hb hb1 (x:=2) le_rfl (by exact_mod_cast (show 2 ≤ k by omega)) hm hu).2.1
    simpa only [Nat.cast_zero,zero_add,h,norm_zero] using hz
  | succ j ih =>
    let x : ℝ := (j:ℝ)+3
    have hx : 3 ≤ x := by dsimp [x]; linarith only [Nat.cast_nonneg (α:=ℝ) j]
    have hxk : x ≤ k := by dsimp [x]; exact_mod_cast (show j+3 ≤ k by omega)
    have h₁ : (((j+1:ℕ):ℝ)+2)=x := by dsimp [x]; push_cast; ring
    have h₂ : (j:ℝ)+2=x-1 := by dsimp [x]; ring
    have he := scaled_increment hk hb hb1 hm hu hj rows
    dsimp only at he
    rw [h₁] at he ⊢
    rw [he,norm_mul]
    have ht := sorted_transfer u kr hb (by linarith : 2 ≤ x) hxk hm hs hu
    have ht1 : ‖rowG m k b (x-1) u/(1+rowG m k b x u)‖ ≤ 1 :=
      ht.trans (sub_le_self _ (div_nonneg (by norm_num) (by linarith)))
    apply (mul_le_of_le_one_left (norm_nonneg _) ht1).trans
    have hprev := ih (by omega)
    rw [h₂] at hprev
    have hv := equilibrium_variation u kr hb hb1 hx hxk hm hu
    rw [norm_sub_rev] at hv
    have ht' := norm_add_le ((k:ℂ)*delta r (j+1)-equilibrium m k b (x-1) u)
      (equilibrium m k b (x-1) u-equilibrium m k b x u)
    rw [sub_add_sub_cancel] at ht'
    linarith only [ht',hprev,hv]

theorem low_steps {m b : ℝ} {k : ℕ} {u : ℂ} {r : ℕ→ℂ}
    (hk : 0 < k) (hb : 0 ≤ b) (hb1 : b ≤ k) (hm : 30*(k:ℝ) ≤ m) (hs : b+k ≤ m)
    (hu : ‖u‖ ≤ 1) (h0 : r 0=0) (rows : Rows m b k u r) (j : ℕ) (hj : j < k) :
    ‖delta r j‖ ≤ layer k (j+1) := by
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  apply (le_div_iff₀ kr).mpr
  have non := nonneg k (k-(j+1))
  cases j with
  | zero =>
    have h := (le_div_iff₀ kr).mp (first_step hk hm h0 rows)
    linarith
  | succ j =>
    have hx : (2:ℝ) ≤ (j:ℝ)+2 := by linarith only [Nat.cast_nonneg (α:=ℝ) j]
    have hxk : (j:ℝ)+2 ≤ k := by exact_mod_cast (show j+2 ≤ k by omega)
    obtain ⟨hp,_,hbudget⟩ := equilibrium_bounds (m:=m) u kr hb hb1 hx hxk hm hu
    have ht := low_tracker hk hb hb1 hm hs hu rows j hj
    have hz := norm_add_le ((k:ℂ)*delta r (j+1)-equilibrium m k b ((j:ℝ)+2) u)
      (equilibrium m k b ((j:ℝ)+2) u)
    rw [sub_add_cancel,norm_mul,Complex.norm_natCast] at hz
    nlinarith only [hz,hp,hbudget,ht,non]

end WastlundQueueDegreeOne
end
end

/- Source module: QueueDegreeOneHigh -/
section
noncomputable section
namespace WastlundQueueDegreeOne
open WastlundQueueHarmonicEnergy

theorem early_force {x k H : ℝ} (hx : 1 ≤ x) (hk : 0 < k) (hxk : 2*x ≤ k)
    (hH : 1+(x-1)*((k-x)/(2*k)) ≤ H) : (2/k)/H ≤ 8/(x*k) := by
  have he : 1/4 ≤ (k-x)/(2*k) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hh : x/4 ≤ H := by nlinarith only [hH,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hx),hx]
  have hp : 0 < H := by linarith
  rw [div_div]
  apply (div_le_div_iff₀ (mul_pos hk hp) (mul_pos (by linarith) hk)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hh hk.le]

theorem late_force {x k H : ℝ} (hx : 2 ≤ x) (hxk : x ≤ k) (hkx : k ≤ 2*x)
    (hH : 1+(x-1)*((k-x)/(2*k)) ≤ H) : (2/k)/H ≤ 16/(k*(k-x+1)) := by
  have kp : 0 < k := by linarith
  have he : k/4 ≤ x-1 := by linarith
  have hh : (k-x+1)/8 ≤ H := by
    have hmul := mul_le_mul_of_nonneg_right he (div_nonneg (sub_nonneg.mpr hxk) (by positivity : 0 ≤ 2*k))
    have hid : (k/4)*((k-x)/(2*k))=(k-x)/8 := by field_simp [kp.ne']; ring
    rw [hid] at hmul
    linarith
  have hp : 0 < H := by linarith
  rw [div_div]
  apply (div_le_div_iff₀ (mul_pos kp hp) (mul_pos kp (by linarith))).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hh kp.le]

theorem early_steps {m b : ℝ} {k : ℕ} {u : ℂ} {r : ℕ→ℂ}
    (hk : 0 < k) (hb : (k:ℝ) ≤ b) (hm : 30*(k:ℝ) ≤ m) (hs : b+k ≤ m)
    (hu : ‖u‖ ≤ 1) (h0 : r 0=0) (rows : Rows m b k u r)
    (j : ℕ) (hj : 2*(j+1) ≤ k) : ‖delta r j‖ ≤ 24/(k:ℝ) := by
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  induction j with
  | zero =>
    exact (first_step hk hm h0 rows).trans (div_le_div_of_nonneg_right (by norm_num) kr.le)
  | succ j ih =>
    let x : ℝ := (j:ℝ)+2
    have hx : 2 ≤ x := by dsimp [x]; linarith only [Nat.cast_nonneg (α:=ℝ) j]
    have hsmall : 2*x ≤ k := by dsimp [x]; exact_mod_cast (show 2*(j+2) ≤ k by omega)
    have hkx : x ≤ k := by linarith
    have hp : 0 < x := by linarith
    have hi := step_norm hk (kr.le.trans hb) hm hs hu (by omega : j+1 < k) rows
    change ‖delta r (j+1)‖ ≤ (1-1/(3*x))*‖delta r j‖+
      (2/(k:ℝ))/‖1+rowG m k b x u‖ at hi
    have force := early_force (by linarith : 1 ≤ x) kr hsmall
      (high_lower u kr hb (by linarith) hkx hm hu)
    have hcoef : 0 ≤ 1-1/(3*x) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    have hprev := mul_le_mul_of_nonneg_left (ih (by omega)) hcoef
    have hid : (1-1/(3*x))*(24/(k:ℝ))+8/(x*k)=24/(k:ℝ) := by field_simp [hp.ne',kr.ne']; ring
    linarith only [hi,force,hprev,hid]

theorem high_steps {m b : ℝ} {k : ℕ} {u : ℂ} {r : ℕ→ℂ}
    (hk : 0 < k) (hb : (k:ℝ) ≤ b) (hm : 30*(k:ℝ) ≤ m) (hs : b+k ≤ m)
    (hu : ‖u‖ ≤ 1) (h0 : r 0=0) (rows : Rows m b k u r)
    (j : ℕ) (hj : j < k) : ‖delta r j‖ ≤ layer k (j+1) := by
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  have base (i : ℕ) : 24/(k:ℝ) ≤ layer k i := by
    apply div_le_div_of_nonneg_right _ kr.le
    linarith only [nonneg k (k-i)]
  induction j with
  | zero =>
    exact (first_step hk hm h0 rows).trans ((div_le_div_of_nonneg_right (by norm_num) kr.le).trans (base 1))
  | succ j ih =>
    by_cases he : 2*(j+2) ≤ k
    · exact (early_steps hk hb hm hs hu h0 rows (j+1) he).trans (base _)
    let x : ℝ := (j:ℝ)+2
    have hx : 2 ≤ x := by dsimp [x]; linarith only [Nat.cast_nonneg (α:=ℝ) j]
    have hkx : x ≤ k := by dsimp [x]; exact_mod_cast (show j+2 ≤ k by omega)
    have hlarge : (k:ℝ) ≤ 2*x := by dsimp [x]; exact_mod_cast (show k ≤ 2*(j+2) by omega)
    have ht := step_norm hk (kr.le.trans hb) hm hs hu hj rows
    change ‖delta r (j+1)‖ ≤ (1-1/(3*x))*‖delta r j‖+
      (2/(k:ℝ))/‖1+rowG m k b x u‖ at ht
    have hf := late_force hx hkx hlarge (high_lower u kr hb (by linarith) hkx hm hu)
    have heq : ((k-(j+1+1):ℕ):ℝ)+1=(k:ℝ)-x+1 := by
      rw [Nat.cast_sub (by omega : j+1+1 ≤ k)]
      dsimp [x]
      push_cast
      ring
    have hprev := ih (by omega)
    have hcoef : (1-1/(3*x))*‖delta r j‖ ≤ ‖delta r j‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (div_nonneg (by norm_num) (by linarith)))
    rw [layer_step hj,heq]
    linarith only [ht,hcoef,hf,hprev]

end WastlundQueueDegreeOne
end
end

/- Source module: QueueDegreeOneRectangle -/
section
noncomputable section
open scoped BigOperators
namespace WastlundQueueDegreeOne

/-- Disk-normalized coefficient in the sorted queue's literal first-moment row. -/
def literalG (m n k x : ℝ) (u : ℂ) : ℂ :=
  (((x-1)/(1-x/m):ℝ):ℂ)*(1-((n*x/(k*(n-k+x)):ℝ):ℂ)*u)

def literalH (m k x : ℝ) : ℝ := (x/k)/(1-x/m)

theorem row_identification {m n k x : ℝ} (u : ℂ) (hm : 0 < m) (hk : 0 < k)
    (hxm : x < m) :
    rowG m k (n-k) x u=literalG m n k x u ∧ drive m k x=literalH m k x := by
  have h : 1-x/m=(m-x)/m := by field_simp [hm.ne']
  have hw : weight m x=(x-1)/(1-x/m) := by
    rw [h]
    unfold weight
    field_simp [hm.ne',show m-x ≠ 0 by linarith] <;> ring
  constructor
  · unfold rowG hold literalG mark
    rw [hw,show k+(n-k)=n by ring]
  · unfold drive literalH
    rw [h]
    field_simp [hm.ne',hk.ne',show m-x ≠ 0 by linarith] <;> ring

/-- All sorted shapes are covered, including rank one and the shorter saturated side. -/
theorem rectangle_energy {m n k : ℕ} (u : ℂ) (r : ℕ→ℂ)
    (hk : 0 < k) (hkn : k ≤ n) (hnm : n ≤ m)
    (hthin : (k:ℝ)/m ≤ 1/30) (hu : ‖u‖ < 1) (h0 : r 0=0)
    (flow : ∀ j < k, (1+literalG m n k ((j:ℝ)+1) u)*r (j+1)=
      literalG m n k ((j:ℝ)+1) u*r j+(literalH m k ((j:ℝ)+1):ℂ)) :
    (∑ j ∈ Finset.range k, (max ‖r (j+1)-r j‖ (‖r (j+1)‖/(j+1:ℕ)))^2) ≤ 8000/(k:ℝ) := by
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  have mr : (0:ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hk (hkn.trans hnm))
  have ks : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have ns : (n:ℝ) ≤ m := by exact_mod_cast hnm
  let b : ℝ := (n:ℝ)-k
  have hb : 0 ≤ b := sub_nonneg.mpr ks
  have hs : b+k ≤ m := by dsimp [b]; linarith
  have hm : 30*(k:ℝ) ≤ m := by linarith only [(div_le_iff₀ mr).mp hthin]
  have rows : Rows m b k u r := by
    intro j hj
    have hjk : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
    obtain ⟨hG,hH⟩ := row_identification (n:=(n:ℝ)) u mr kr (by linarith : (j:ℝ)+1 < m)
    change (1+rowG m k ((n:ℝ)-k) ((j:ℝ)+1) u)*r (j+1) =
      rowG m k ((n:ℝ)-k) ((j:ℝ)+1) u*r j+(drive m k ((j:ℝ)+1):ℂ)
    rw [hG,hH]
    exact flow j hj
  apply energy_from_steps hk r h0
  intro j hj
  rcases le_total b (k:ℝ) with hl | hh
  · exact low_steps hk hb hl hm hs hu.le h0 rows j hj
  · exact high_steps hk hh hm hs hu.le h0 rows j hj

end WastlundQueueDegreeOne
end
end

/- Source module: QueuePhysicalEnergy -/
section
noncomputable section
open scoped BigOperators
namespace WastlundQueuePhysicalEnergy
open WastlundQueueScaledDeathRow WastlundQueuePhysicalMean WastlundQueueDegreeOne

theorem identify {m n k i : ℕ} (z : ℂ) (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hi : i+1 ≤ k) :
    G m n k (i+1) z=literalG m n k ((i:ℝ)+1) (normalized m n k z) ∧
    H m k (i+1)=Complex.ofReal (literalH m k ((i:ℝ)+1)) := by
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast (hk.trans hm).ne'
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hsub : (m:ℂ)-((i:ℂ)+1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m≠i+1 by omega))
  have hden : 1-((i:ℂ)+1)/m = ((m:ℂ)-((i:ℂ)+1))/m := by
    field_simp [hm']
  constructor
  · unfold G literalG
    rw [pivot_identification z hk hm.le hn]
    push_cast
    rw [hden]
    field_simp [hm',hsub] <;> ring
  · unfold H literalH
    push_cast
    rw [hden]
    field_simp [hk',hm',hsub] <;> ring

theorem actual {m n k : ℕ} (z : ℂ) (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hsort : n ≤ m) (hthin : (k:ℝ)/m ≤ 1/30) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    (∑ i ∈ Finset.range k, (max ‖r m n k z (i+1)-r m n k z i‖
      (‖r m n k z (i+1)‖/(i+1:ℕ)))^2) ≤ 8000/(k:ℝ) := by
  apply rectangle_energy (normalized m n k z) (r m n k z) hk hn hsort hthin
    (normalized_disk hk hm.le hn hz) (zero m n k z)
  intro i hi
  have full := WastlundQueuePhysicalMean.row hk hm hn (by omega : i+1 ≤ k) hz
  obtain ⟨hG,hH⟩ := identify z hk hm hn (by omega : i+1 ≤ k)
  rw [hG,hH] at full
  exact full

end WastlundQueuePhysicalEnergy
end
end

/- Source module: QueueDimensionTerminal -/
section
noncomputable section
open scoped BigOperators
namespace WastlundQueueDimensionTerminal
open WastlundQueueScaledDeathRow WastlundQueueEnergyRadius

theorem thickness {m k : ℕ} (hk : 2 ≤ k) (hsize : 18000*(k:ℝ)*Real.sqrt (k:ℝ) ≤ m) :
    k < m ∧ (k:ℝ)/m ≤ 1/30 ∧ 18000*Real.sqrt (k:ℝ)*((k:ℝ)/m) ≤ 1 := by
  have hk0 : 0 < k := by omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hroot : (1:ℝ) ≤ Real.sqrt (k:ℝ) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hk'.le]
    linarith
  have hlarge : 18000*(k:ℝ) ≤ m := by
    apply le_trans _ hsize
    nlinarith only [mul_le_mul_of_nonneg_left hroot (show 0 ≤ 18000*(k:ℝ) by positivity)]
  have hm : k < m := by exact_mod_cast (show (k:ℝ) < m by linarith)
  have hm' : (0:ℝ) < m := by exact_mod_cast hk0.trans hm
  let w : ℝ := (k:ℝ)/m
  have hw : 0 < w := div_pos hk' hm'
  have thin : w ≤ 1/30 := (div_le_iff₀ hm').mpr (by linarith)
  have small : 18000*Real.sqrt (k:ℝ)*w ≤ 1 := by
    dsimp only [w]
    rw [←mul_div_assoc,div_le_one hm']
    linarith
  exact ⟨hm,thin,small⟩

theorem from_bounds {m n k : ℕ} (hk : 2 ≤ k) (hm : k < m) (hn : k ≤ n) (z : ℂ)
    (hz : ‖z‖ < ((m:ℝ)*n)/k) (e : ℕ → ℝ)
    (hen : (∑ i ∈ Finset.range k, (e (i+1))^2) ≤ 8000/(k:ℝ))
    (hmean : ‖r m n k z k‖/(k:ℝ) ≤ e k)
    (degrees : ∀ j ≤ k, ‖WastlundQueueBinomialTranslation.tr (-r m n k z k) j (v m n k z k)‖ ≤
      (j.factorial:ℝ)*(radius k e k)^j)
    (small : 18000*Real.sqrt (k:ℝ)*((k:ℝ)/m) ≤ 1) :
    WastlundQueueDeathPolynomial.polynomial m n k z 1 k ≠ 0 := by
  let w : ℝ := (k:ℝ)/m
  have hk0 : 0 < k := by omega
  have hw : 0 < w := div_pos (by exact_mod_cast hk0) (by exact_mod_cast (hk0.trans hm))
  obtain ⟨hne,hsmall⟩ := terminal hk0 e (r m n k z k) w hw.le small hmean hen
  have hw' : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [polynomial_eq (hk0.trans hm) hk0]
  have hwc : (k:ℂ)/m=(w:ℂ) := by unfold w; push_cast; rfl
  rw [hwc]
  apply WastlundQueueTerminalTranslation.nonzero_of_center k (by omega) (w:ℂ) (r m n k z k) hw' hne
    (radius k e k) (WastlundQueueEnergyRadius.positive hk0 e k).le (v m n k z k)
  · exact base hk0 hm hn hz k le_rfl
  · exact first_center hk0 hm hn hz k le_rfl
  · exact degrees
  · exact hsmall

end WastlundQueueDimensionTerminal
end
end

/- Source module: QueueLongDimensionPolynomial -/
section
noncomputable section
open scoped BigOperators
namespace WastlundQueueLongDimensionPolynomial
open WastlundQueueScaledDeathRow WastlundQueueActualCentered WastlundQueuePhysicalCenteredBounds
open WastlundQueueEnergyRadius WastlundQueueMomentUnits

/-- Whole-disk theorem on a sorted board with an explicit, all-rank height. -/
theorem sorted {m n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (hsort : n ≤ m)
    (hsize : 18000*(k:ℝ)*Real.sqrt (k:ℝ) ≤ m) (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    WastlundQueueDeathPolynomial.polynomial m n k z 1 k ≠ 0 := by
  have hk0 : 0 < k := by omega
  obtain ⟨hm,thin,small⟩ := WastlundQueueDimensionTerminal.thickness hk hsize
  let e := energy m n k z
  have hen : (∑ i ∈ Finset.range k, (e (i+1))^2) ≤ 8000/(k:ℝ) := by
    simpa only [e,energy,Nat.add_sub_cancel] using WastlundQueuePhysicalEnergy.actual z hk0 hm hn hsort thin hz
  have hmean : ‖r m n k z k‖/(k:ℝ) ≤ e k := le_max_right _ _
  exact WastlundQueueDimensionTerminal.from_bounds hk hm hn z hz e hen hmean
    (all_degrees z hk0 hm hn thin hz k le_rfl) small

end WastlundQueueLongDimensionPolynomial
end
end

/- Source module: QueueOccupationNormalization -/
section
noncomputable section
open scoped BigOperators
namespace WastlundQueueOccupationNormalization
open WastlundQueueOccupationMoments WastlundQueueOccupationRow

/-- Positive normalization (nu+1)...(nu+d). It never divides by the horizon rate. -/
def rising (nu : ℕ) : ℕ → ℂ
  | 0 => 1
  | d+1 => ((nu:ℂ)+(d:ℂ)+1)*rising nu d

theorem rising_ne (nu d : ℕ) : rising nu d ≠ 0 := by
  induction d with
  | zero => simp [rising]
  | succ d ih =>
    rw [rising]
    apply mul_ne_zero _ ih
    exact_mod_cast (show nu+d+1 ≠ 0 by omega)

theorem rising_shift (nu d : ℕ) : ((nu:ℂ)+1)*rising (nu+1) d = rising nu (d+1) := by
  induction d with
  | zero => simp [rising]
  | succ d ih =>
    change ((nu:ℂ)+1)*((((nu+1:ℕ):ℂ)+(d:ℂ)+1)*rising (nu+1) d) =
      ((nu:ℂ)+((d+1:ℕ):ℂ)+1)*rising nu (d+1)
    push_cast
    linear_combination ((nu:ℂ)+(d:ℂ)+2)*ih

private theorem shiftSum (n : ℕ) (f : ℕ → ℂ) :
    (∑ r ∈ Finset.range (n+1), f r) = (∑ r ∈ Finset.range n, f (r+1)) + f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n+1), ih, Finset.sum_range_succ _ n]
    ring

theorem endpointMoment (n nu l : ℕ) (u : ℕ → ℂ) :
    incoming (n+1) l (endpoint nu u) = c 0 l*u 0 + (nu:ℂ)*occupation n l u := by
  unfold incoming occupation
  rw [shiftSum, Finset.mul_sum, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  simp only [endpoint]
  ring

/-- Zero ghosts is the total endpoint transform; positive indices are the
normalized occupations. These formulas include zero horizon rate. -/
def F (m n k : ℕ) (z : ℂ) (i : ℕ) : ℕ → ℂ
  | 0 => incoming (i+1) 0 (stages m n k z i)
  | d+1 => occupation i (d+1) (unscaled m n k z i) / rising (m-i) d

theorem occ_F (m n k : ℕ) (z : ℂ) (i d : ℕ) :
    occupation i (d+1) (unscaled m n k z i) =
      rising (m-i) d * F m n k z i (d+1) := by
  simp only [F]
  field_simp [rising_ne]

theorem previous (m n k : ℕ) (z : ℂ) (i d : ℕ) (hi : i+1 ≤ m) :
    incoming (i+1) d (stages m n k z i) = rising (m-(i+1)) d * F m n k z i d := by
  cases d with
  | zero => simp [rising,F]
  | succ d =>
    cases i with
    | zero => simp [stages, incoming, c, F, occupation]
    | succ i =>
      change incoming (i+1+1) (d+1) (endpoint (m-(i+1)) (unscaled m n k z (i+1))) = _
      rw [endpointMoment]
      have hc : c 0 (d+1) = 0 := by simp [c]
      rw [hc, zero_mul, zero_add, occ_F, ← mul_assoc]
      have hnu : m-(i+1) = (m-(i+1+1))+1 := by omega
      rw [hnu, Nat.cast_add, Nat.cast_one, rising_shift]

theorem positive (m n k : ℕ) (z : ℂ) (i d : ℕ)
    (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n) (hi : i+1 ≤ k)
    (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    let nu := ((m-(i+1):ℕ):ℂ)
    let t := price n k (i+1) z
    (nu+(d:ℂ)+1-((d:ℂ)+1)*t)*F m n k z (i+1) (d+1) =
      F m n k z i d + (nu+(d:ℂ)+1)*F m n k z i (d+1) +
      ((d:ℂ)+1+1)*t*(nu+(d:ℂ)+1)*F m n k z (i+1) (d+1+1) := by
  dsimp only
  let nu := m-(i+1)
  let t := price n k (i+1) z
  let u := unscaled m n k z (i+1)
  let e := stages m n k z i
  have hf (r : ℕ) (hr : r < i+1) :
      ((nu:ℂ)+((r:ℂ)+1)-((r:ℂ)+1)*t)*u r = e r+((r:ℂ)+1+1)*u (r+1) :=
    stageFlow hk hm hn hi hr hz
  have ht : u (i+1)=0 := outside le_rfl _ _ _
  have h := positiveBalance (i+1) d (nu:ℂ) t e u hf ht
  change (_:ℂ)*occupation (i+1) (d+1) (unscaled m n k z (i+1)) =
      incoming (i+1) d (stages m n k z i)+incoming (i+1) (d+1) (stages m n k z i)+
        _*occupation (i+1) (d+1+1) (unscaled m n k z (i+1)) at h
  rw [occ_F,occ_F,previous _ _ _ _ i d (hi.trans hm),previous _ _ _ _ i (d+1) (hi.trans hm)] at h
  simp only [rising] at h
  apply mul_left_cancel₀ (rising_ne (m-(i+1)) d)
  dsimp [nu,t] at h
  linear_combination h

end WastlundQueueOccupationNormalization
end
end

/- Source module: QueueOccupationTriangle -/
section
noncomputable section
open scoped BigOperators
namespace WastlundQueueOccupationTriangle
open WastlundQueueOccupationMoments WastlundQueueOccupationRow WastlundQueueOccupationNormalization

def mixed (m n k : ℕ) (z : ℂ) (i d : ℕ) : ℂ :=
  F m n k z (i-1) d + ((d:ℂ)+1)*price n k i z*F m n k z i (d+1)

theorem beyond (m n k : ℕ) (z : ℂ) (i d : ℕ) (hd : i < d) : F m n k z i d=0 := by
  cases d with
  | zero => omega
  | succ l =>
    have hb : occupation i (l+1) (unscaled m n k z i) = 0 := by
      unfold occupation
      apply Finset.sum_eq_zero
      intro r hr
      have h := Finset.mem_range.mp hr
      simp [c, Nat.choose_eq_zero_of_lt (show r+1 < l+1 by omega)]
    simp only [F,hb,zero_div]

theorem base (m n k : ℕ) (z : ℂ) : F m n k z 0 0=1 := by
  simp [F,incoming,c,stages]

theorem emptyLevel (m n k : ℕ) (z : ℂ) (i : ℕ) (hk : 0 < k) (hm : k ≤ m)
    (hn : k ≤ n) (hi : i+1 ≤ k) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    F m n k z (i+1) 0 = mixed m n k z (i+1) 0 := by
  let nu := m-(i+1)
  let t := price n k (i+1) z
  let u := unscaled m n k z (i+1)
  let e := stages m n k z i
  have h := totalBalance (i+1) (nu:ℂ) t e u
    (fun r hr => stageFlow hk hm hn hi hr hz) (outside le_rfl _ _ _)
  change incoming (i+1+1) 0 (endpoint nu u) = _
  rw [endpointMoment]
  simp only [mixed,Nat.add_sub_cancel,Nat.cast_zero,zero_add,one_mul,F,rising,div_one]
  change (c 0 0)*u 0+(nu:ℂ)*occupation (i+1) 0 u =
    incoming (i+1) 0 e+t*occupation (i+1) 1 u
  simp only [c,Nat.choose_zero_right,Nat.cast_one,one_mul]
  linear_combination h

theorem top (m n k : ℕ) (z : ℂ) (i : ℕ) :
    mixed m n k z (i+1) (i+1)=0 := by
  unfold mixed
  rw [show i+1-1=i by omega, beyond _ _ _ _ i (i+1) (by omega),
    beyond _ _ _ _ (i+1) (i+1+1) (by omega)]
  ring

theorem rateBalance (m n k : ℕ) (z : ℂ) (i d : ℕ) (hk : 0 < k) (hm : k ≤ m)
    (hn : k ≤ n) (hi : i+1 ≤ k) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    ((m-(i+1)+(d+1):ℕ):ℂ)*F m n k z (i+1) (d+1) =
      mixed m n k z (i+1) d + ((m-(i+1)+(d+1):ℕ):ℂ)*mixed m n k z (i+1) (d+1) := by
  have hp := positive m n k z i d hk hm hn hi hz
  dsimp only at hp
  simp only [mixed,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  linear_combination hp

theorem column (m n k : ℕ) (z : ℂ) (i d : ℕ) (hi : 0 < i) :
    ((n-k+i:ℕ):ℂ)*mixed m n k z i d =
      ((n-k+i:ℕ):ℂ)*F m n k z (i-1) d+
      ((d+1:ℕ):ℂ)*z*F m n k z i (d+1) := by
  have hh : ((n-k+i:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show n-k+i ≠ 0 by omega)
  unfold mixed price
  simp only [Nat.cast_add d, Nat.cast_one]
  field_simp [hh]

theorem evaluate_eq_total {m n k : ℕ} {z : ℂ}
    (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    WastlundTriangleEvaluator.evaluate m n k z k k = incoming (k+1) 0 (stages m n k z k) := by
  have hr (i : ℕ) (h₁ : 1 ≤ i) (hi : i ≤ k) (d : ℕ) (hd : 0 < d) (_ : d ≤ i) :
      ((m-i+d:ℕ):ℂ)*F m n k z i d =
        mixed m n k z i (d-1) + ((m-i+d:ℕ):ℂ)*mixed m n k z i d := by
    cases i with
    | zero => omega
    | succ r =>
      cases d with
      | zero => omega
      | succ l => simpa only [Nat.add_sub_cancel] using rateBalance m n k z r l hk hm hn hi hz
  obtain ⟨L,h₀,hoff,hdiag,hend⟩ := WastlundGhostTriangle.assemble k m n hm z
    (F m n k z) (mixed m n k z) (base m n k z)
    (fun i h₁ hi => by cases i with
      | zero => omega
      | succ r => exact emptyLevel m n k z r hk hm hn hi hz)
    (fun i h₁ _ => by cases i with
      | zero => omega
      | succ r => exact top m n k z r)
    hr (fun i h₁ _ d _ => column m n k z i d h₁)
  exact (WastlundTriangleEvaluator.agrees hk hm hn z hz L h₀ hoff hdiag k le_rfl k le_rfl).trans hend

end WastlundQueueOccupationTriangle
end
end

/- Source module: GhostPhysicalEvaluation -/
section
noncomputable section
namespace WastlundGhostPhysicalEvaluation
open WastlundTriangleEvaluator WastlundGhostPhysicalTriangle

/-- The original physical integral equals an explicit deterministic table
entry; every division in the table on the relevant triangle is legal. -/
theorem endpoint {k m n : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    evaluate m n k z k k = registeredIntegralValue k m n z := by
  obtain ⟨L,h0,ho,hd,hv⟩ := WastlundGhostH1Result.result k m n hk hm hn z hz
  exact (agrees (by omega) hm hn z hz L h0 ho hd k le_rfl k le_rfl).trans hv

end WastlundGhostPhysicalEvaluation
end
end

/- Source module: QueuePhysicalIntegral -/
section
noncomputable section
namespace WastlundQueuePhysicalIntegral

/-- The registered integral equals the total positive-population queue endpoint.
The recursively constructed denominator never divides by the terminal horizon. -/
theorem integral_eq_queue {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    WastlundGhostPhysicalTriangle.registeredIntegralValue k m n z =
      WastlundQueueOccupationMoments.incoming (k+1) 0
        (WastlundQueueOccupationRow.stages m n k z k) :=
  (WastlundGhostPhysicalEvaluation.endpoint hk hm hn z hz).symm.trans
    (WastlundQueueOccupationTriangle.evaluate_eq_total (by omega) hm hn hz)

end WastlundQueuePhysicalIntegral
end
end

/- Source module: QueuePhysicalDeathPolynomial -/
section
noncomputable section
namespace WastlundQueuePhysicalDeathPolynomial

/-- The full physical MGF equals the death polynomial at unit mark times
its nonzero actual no-death reference. -/
theorem integral_eq {m n k : ℕ} (hk : 2 ≤ k) (hm : k < m) (hn : k ≤ n)
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    WastlundGhostPhysicalTriangle.registeredIntegralValue k m n z =
      WastlundQueueDeathPolynomial.polynomial m n k z 1 k *
        WastlundQueueDeathFlux.mass m n k z k 0 := by
  rw [WastlundQueuePhysicalIntegral.integral_eq_queue hk hm.le hn z hz]
  exact (WastlundQueueDeathPolynomial.recover_at_one (by omega) hm hn hz k le_rfl).symm

theorem nonzero_iff {m n k : ℕ} (hk : 2 ≤ k) (hm : k < m) (hn : k ≤ n)
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    WastlundGhostPhysicalTriangle.registeredIntegralValue k m n z ≠ 0 ↔
      WastlundQueueDeathPolynomial.polynomial m n k z 1 k ≠ 0 := by
  rw [integral_eq hk hm hn z hz]
  simp [WastlundQueueDeathReference.reference_ne (by omega : 0 < k) hm hn hz k le_rfl]

end WastlundQueuePhysicalDeathPolynomial
end
end

/- Source module: QueueDimensionTranspose -/
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundQueueDimensionTranspose
open WastlundExponentialBoard WastlundGhostColumnMeasure WastlundGhostZeroEndpoint
open WastlundGhostPhysicalTriangle

abbrev Board (m n : ℕ) := Fin m → Fin n → ℝ
abbrev Flat (m n : ℕ) := (Fin m × Fin n) → ℝ
abbrev cellLaw (m n : ℕ) : Measure (Flat m n) := Measure.pi fun _ => expMeasure (1:ℝ)

def flat (m n : ℕ) : Board m n ≃ᵐ Flat m n where
  toFun a e := a e.1 e.2
  invFun v r c := v (r,c)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun a : Board m n => fun e : Fin m × Fin n => a e.1 e.2)
    fun_prop
  measurable_invFun := by
    change Measurable (fun v : Flat m n => fun r c => v (r,c))
    fun_prop

theorem flatLaw (m n : ℕ) : MeasurePreserving (flat m n) (boardLaw m n) (cellLaw m n) := by
  classical
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  refine ⟨(flat m n).measurable,(Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (flat m n).measurable (MeasurableSet.univ_pi hs)]
  have he : (flat m n) ⁻¹' (univ.pi s) =
      univ.pi (fun r : Fin m => univ.pi (fun c : Fin n => s (r,c))) := by
    ext a
    change (∀ e ∈ (univ : Set (Fin m × Fin n)), a e.1 e.2 ∈ s e) ↔
      (∀ r ∈ (univ : Set (Fin m)), ∀ c ∈ (univ : Set (Fin n)), a r c ∈ s (r,c))
    simp only [Set.mem_univ,forall_true_left,Prod.forall]
  rw [he]
  simp only [boardLaw,rowLaw,Measure.pi_pi,Fintype.prod_prod_type]

def flip (m n : ℕ) : Board m n ≃ᵐ Board n m :=
  (flat m n).trans ((coord (Equiv.prodComm (Fin m) (Fin n))).trans (flat n m).symm)

theorem flip_apply (m n : ℕ) (a : Board m n) (c : Fin n) (r : Fin m) :
    flip m n a c r = a r c := by
  exact evalCoord (Equiv.prodComm (Fin m) (Fin n)) (flat m n a) (r,c)

theorem flipLaw (m n : ℕ) : MeasurePreserving (flip m n) (boardLaw m n) (boardLaw n m) := by
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have h : MeasurePreserving (coord (Equiv.prodComm (Fin m) (Fin n))) (cellLaw m n) (cellLaw n m) :=
    measurePreserving_piCongrLeft (fun _ : Fin n × Fin m => expMeasure (1:ℝ)) _
  exact (MeasurePreserving.symm (flat n m) (flatLaw n m)).comp (h.comp (flatLaw m n))

theorem flipMinCost (k m n : ℕ) (a : Board m n) :
    minCost k n m (flip m n a) = minCost k m n a := by
  unfold minCost
  congr 1
  ext x
  constructor
  · rintro ⟨c,r,h⟩
    exact ⟨r,c,by simpa only [flip_apply] using h⟩
  · rintro ⟨r,c,h⟩
    exact ⟨c,r,by simpa only [flip_apply] using h⟩

/-- Row/column symmetry of the actual catalog integral, including every complex
argument and even degenerate dimensions, under the Bochner integral convention. -/
theorem integral_transpose (k m n : ℕ) (z : ℂ) :
    registeredIntegralValue k m n z = registeredIntegralValue k n m z := by
  unfold registeredIntegralValue
  rw [registeredIntegral,registeredIntegral]
  calc
    (∫ a, Complex.exp (z*(minCost k m n a:ℂ)) ∂boardLaw m n) =
      ∫ a, Complex.exp (z*(minCost k n m (flip m n a):ℂ)) ∂boardLaw m n := by
        simp only [flipMinCost]
    _ = _ := (flipLaw m n).integral_comp' (fun b => Complex.exp (z*(minCost k n m b:ℂ)))

end WastlundQueueDimensionTranspose
end
end

/- Source module: QueueLongDimension -/
section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace WastlundQueueLongDimension
open WastlundQueueScaledDeathRow WastlundQueueActualCentered WastlundQueuePhysicalCenteredBounds
open WastlundQueueEnergyRadius WastlundQueueMomentUnits
open WastlundGhostPhysicalTriangle

/-- Whole-disk theorem on a sorted board with an explicit, all-rank height. -/
theorem sorted {m n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (hsort : n ≤ m)
    (hsize : 18000*(k:ℝ)*Real.sqrt (k:ℝ) ≤ m) (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    registeredIntegralValue k m n z ≠ 0 := by
  have hm := (WastlundQueueDimensionTerminal.thickness hk hsize).1
  exact (WastlundQueuePhysicalDeathPolynomial.nonzero_iff hk hm hn z hz).mpr
    (WastlundQueueLongDimensionPolynomial.sorted hk hn hsort hsize z hz)

/-- The matching integral throughout its conjectured disk, for either
dimension at least 18000 times k times the square root of k. -/
theorem integral {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (hsize : 18000*(k:ℝ)*Real.sqrt (k:ℝ) ≤ (max m n:ℕ))
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) : registeredIntegralValue k m n z ≠ 0 := by
  rcases le_total n m with h | h
  · rw [max_eq_left h] at hsize
    exact sorted hk hn h hsize z hz
  · rw [max_eq_right h] at hsize
    rw [WastlundQueueDimensionTranspose.integral_transpose k m n z]
    exact sorted hk hm h hsize z (by simpa only [mul_comm (n:ℝ)] using hz)


theorem integral_nat {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (hd : 324000000*k^3 ≤ (max m n)^2) (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    registeredIntegralValue k m n z ≠ 0 := by
  apply integral hk hm hn _ z hz
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  have hcast : (324000000:ℝ)*(k:ℝ)^3 ≤ ((max m n:ℕ):ℝ)^2 := by exact_mod_cast hd
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg k)]
  nlinarith only [hcast]

/-- For each fixed matching rank the unrestricted conjecture is equivalent
to an explicitly finite collection of sorted natural board dimensions. -/
theorem finite_remainder {k : ℕ} (hk : 2 ≤ k) :
    (∀ m n : ℕ, k ≤ m → k ≤ n → ∀ z : ℂ, ‖z‖ < ((m:ℝ)*n)/k →
      registeredIntegralValue k m n z ≠ 0) ↔
    (∀ m n : ℕ, k ≤ n → n ≤ m → m^2 < 324000000*k^3 →
      ∀ z : ℂ, ‖z‖ < ((m:ℝ)*n)/k → registeredIntegralValue k m n z ≠ 0) := by
  constructor
  · exact fun H m n hn hnm _ => H m n (hn.trans hnm) hn
  · intro H m n hm hn z hz
    by_cases h : 324000000*k^3 ≤ (max m n)^2
    · exact integral_nat hk hm hn h z hz
    · rcases le_total n m with hnm | hmn
      · rw [max_eq_left hnm] at h
        exact H m n hn hnm (lt_of_not_ge h) z hz
      · rw [max_eq_right hmn] at h
        rw [WastlundQueueDimensionTranspose.integral_transpose k m n z]
        exact H n m hm hmn (lt_of_not_ge h) z (by simpa only [mul_comm (m:ℝ) (n:ℝ)] using hz)

/-- The conclusion expressed directly as the catalog's Lebesgue integral. -/
theorem literal_integral {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (hd : 324000000*k^3 ≤ (max m n)^2) (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    (∫ a : Fin m → Fin n → ℝ in {a | ∀ i j, 0 ≤ a i j},
      Complex.exp (z * Complex.ofReal (sInf {v : ℝ | ∃ (row : Fin k ↪ Fin m) (col : Fin k ↪ Fin n),
        v = ∑ i, a (row i) (col i)}) - ((∑ i, ∑ j, a i j : ℝ) : ℂ))) ≠ 0 :=
  integral_nat hk hm hn hd z hz

end WastlundQueueLongDimension
end
end

/- Source module: QueueLongDimensionArray -/
section
noncomputable section
namespace WastlundQueueLongDimensionArray

/-- The division-free H3 array conclusion on every long rectangle.
The input uses the literal two recurrence equations from the H3 proposal. -/
theorem nonzero (k m n : ℕ) (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (hlong : 324000000*k^3 ≤ (max m n)^2) (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k)
    (L : ℕ → ℕ → ℂ) (h0 : L 0 0 = 1)
    (ho : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
      (((m-j:ℕ):ℂ)*((n-k+i:ℕ):ℂ)-((i-j:ℕ):ℂ)*z)*L i j =
        ((n-k+i:ℕ):ℂ)*L (i-1) j +
          if j=0 then 0 else ((i-j+1:ℕ):ℂ)*((m-j:ℕ):ℂ)*z*L i (j-1)+
            ((m-j:ℕ):ℂ)*((n-k+i:ℕ):ℂ)*L (i-1) (j-1))
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ((n-k+i:ℕ):ℂ)*L i i=z*L i (i-1)+((n-k+i:ℕ):ℂ)*L (i-1) (i-1)) :
    L k k ≠ 0 := by
  rw [←WastlundTriangleEvaluator.agrees (by omega) hm hn z hz L h0 ho hd k le_rfl k le_rfl,
    WastlundGhostPhysicalEvaluation.endpoint hk hm hn z hz]
  exact WastlundQueueLongDimension.integral_nat hk hm hn hlong z hz

end WastlundQueueLongDimensionArray
end
end
