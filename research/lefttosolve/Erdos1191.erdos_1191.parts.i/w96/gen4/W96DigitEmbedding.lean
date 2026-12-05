import FormalConjecturesUtil

/-! Digit-block embeddings of Sidon sets with control of gaps and real dilation. -/

namespace W96DigitEmbedding

/-- Keep the low digit in base `m`, spread the blocks out to width `K`,
and translate by `r`. -/
def phi (m K r x : ℕ) : ℕ := K * (x / m) + r + x % m

/-- The position within the stretched block stays in its translated digit interval. -/
theorem phi_mod {m K r : ℕ} (hm : 0 < m) (room : r + m ≤ K) (x : ℕ) :
    phi m K r x % K = r + x % m := by
  have low := Nat.mod_lt x hm
  rw [phi, Nat.add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem phi_eq_add {m K r : ℕ} (hK : m ≤ K) (x : ℕ) :
    phi m K r x = x + (K - m) * (x / m) + r := by
  have hm := Nat.mod_add_div x m
  have h := congrArg (fun n : ℕ => n * (x / m)) (Nat.sub_add_cancel hK)
  change (K - m + m) * (x / m) = K * (x / m) at h
  rw [Nat.add_mul] at h
  unfold phi
  omega

/-- Stretching the blocks preserves each positive lower bound on a gap. -/
theorem gap_le {m K r u v : ℕ} (hK : m ≤ K) (huv : u ≤ v) :
    v - u ≤ phi m K r v - phi m K r u := by
  have h := Nat.mul_le_mul_left (K - m) (Nat.div_le_div_right (c := m) huv)
  rw [phi_eq_add hK, phi_eq_add hK]
  omega

theorem strictMono_phi {m K r : ℕ} (hK : m ≤ K) : StrictMono (phi m K r) := by
  intro u v huv
  have h := gap_le (r := r) hK huv.le
  omega

/-- A cap on the ratio of block widths gives a real affine bound for every mark. -/
theorem real_upper {m K r x : ℕ} {d : ℝ} (hm : 0 < m) (hK : m ≤ K)
    (hd : (K : ℝ) ≤ d * m) : (phi m K r x : ℝ) ≤ d * x + r := by
  have mpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have widths : (m : ℝ) ≤ K := by exact_mod_cast hK
  have one_le : 1 ≤ d := by
    by_contra! h
    have hlt := mul_lt_mul_of_pos_right h mpos
    linarith
  have digits : x % m + m * (x / m) = x := Nat.mod_add_div x m
  have real_digits : (↑(x % m) : ℝ) + (m : ℝ) * ↑(x / m) = x := by
    exact_mod_cast digits
  have high := mul_le_mul_of_nonneg_right hd (show (0 : ℝ) ≤ ↑(x / m) by positivity)
  have low := mul_le_mul_of_nonneg_right one_le (show (0 : ℝ) ≤ ↑(x % m) by positivity)
  rw [← real_digits]
  simp only [phi, Nat.cast_add, Nat.cast_mul]
  linarith only [high, low]

private theorem high_digit_unique {K q v s t : ℕ} (hs : s < K) (ht : t < K)
    (eqn : K * q + s = K * v + t) : q = v := by
  have strict (i j lo hi : ℕ) (hij : i < j) (hlo : lo < K) :
      K * i + lo < K * j + hi := by
    have h := Nat.mul_le_mul_left K (Nat.succ_le_of_lt hij)
    rw [Nat.mul_succ] at h
    omega
  rcases lt_trichotomy q v with h | h | h
  · have := strict q v s t h hs
    omega
  · exact h
  · have := strict v q t s h ht
    omega

/-- Equality of two pair sums in the stretched blocks implies the original
pair-sum equality whenever the sum of two low digits cannot carry. -/
theorem sum_reflect {m K r a b c d : ℕ} (hm : 0 < m) (hK : 2 * m ≤ K)
    (he : phi m K r a + phi m K r b = phi m K r c + phi m K r d) :
    a + b = c + d := by
  have pack : K * (a / m + b / m) + (a % m + b % m) =
      K * (c / m + d / m) + (c % m + d % m) := by
    simp only [phi] at he
    simp only [Nat.mul_add]
    omega
  have low (x y : ℕ) : x % m + y % m < K := by
    have hx := Nat.mod_lt x hm
    have hy := Nat.mod_lt y hm
    omega
  have high := high_digit_unique (low a b) (low c d) pack
  rw [high] at pack
  have scaled := congrArg (fun q : ℕ => m * q) high
  change m * (a / m + b / m) = m * (c / m + d / m) at scaled
  simp only [Nat.mul_add] at scaled
  have ha := Nat.mod_add_div a m
  have hb := Nat.mod_add_div b m
  have hc := Nat.mod_add_div c m
  have hd := Nat.mod_add_div d m
  omega

/-- The no-carry embedding sends any natural-number Sidon set to a Sidon set. -/
theorem sidon_image {m K r : ℕ} {S : Set ℕ} (hm : 0 < m) (hK : 2 * m ≤ K)
    (hS : IsSidon S) : IsSidon (phi m K r '' S) := by
  intro a ha b hb c hc d hd he
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨c', hc', rfl⟩ := hc
  obtain ⟨d', hd', rfl⟩ := hd
  rcases hS a' ha' b' hb' c' hc' d' hd' (sum_reflect hm hK he) with
    ⟨hab, hcd⟩ | ⟨had, hcb⟩
  · exact Or.inl ⟨congrArg _ hab, congrArg _ hcd⟩
  · exact Or.inr ⟨congrArg _ had, congrArg _ hcb⟩

end W96DigitEmbedding
