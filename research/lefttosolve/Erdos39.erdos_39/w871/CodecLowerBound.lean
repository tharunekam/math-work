import Mathlib

/-!
# A size obstruction for encodings of dyadic labels

For positive inputs below `N = 2^L`, each smaller dyadic label `k < L`
occurs with exactly `N - 1` distinct ordinary sums. An encoder that recovers
both quantities from each encoded sum must distinguish all `L * (N - 1)`
classes. No monotonicity of the encoder is required.
-/

namespace Erdos39.CodecLowerBound

/-- Equal encoded sums recover the ordinary sum and the smaller dyadic label. -/
def Decodes (E : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ a b c d : ℕ, 0 < a → a < N → 0 < b → b < N →
    0 < c → c < N → 0 < d → d < N → E a + E b = E c + E d →
    a + b = c + d ∧ min (Nat.log 2 a) (Nat.log 2 b) =
      min (Nat.log 2 c) (Nat.log 2 d)

/-- An ordered representative `(larger, smaller)` of one decoded class. -/
structure Valid (N k s : ℕ) (p : ℕ × ℕ) : Prop where
  small_pos : 0 < p.2
  ordered : p.2 ≤ p.1
  large_lt : p.1 < N
  dyadic_lo : 2 ^ k ≤ p.2
  dyadic_hi : p.2 < 2 ^ (k + 1)
  total : p.1 + p.2 = s

/-- For the whole `k`th dyadic interval below `N`, the attainable ordinary
sums form the closed interval from `2^(k+1)` through `N + 2^(k+1) - 2`. -/
theorem attainable_iff {N k s : ℕ} (hscale : 2 ^ (k + 1) ≤ N) :
    (∃ p : ℕ × ℕ, Valid N k s p) ↔
      2 ^ (k + 1) ≤ s ∧ s ≤ N + 2 ^ (k + 1) - 2 := by
  have hd : (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
  have hb : 0 < (2 : ℕ) ^ k := by positivity
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hpos, horder, hcut, hlo, hhi, hs⟩ := hp
    constructor <;> omega
  · rintro ⟨hlo, hhi⟩
    by_cases hfit : s < N + 2 ^ k
    · refine ⟨(s - 2 ^ k, 2 ^ k), ?_⟩
      constructor <;> (try dsimp only) <;> omega
    · refine ⟨(N - 1, s - (N - 1)), ?_⟩
      constructor <;> (try dsimp only) <;> omega

private theorem label_eq {N k s : ℕ} {p : ℕ × ℕ} (hp : Valid N k s p) :
    min (Nat.log 2 p.1) (Nat.log 2 p.2) = k := by
  have hab := hp.ordered
  have hlo := hp.dyadic_lo
  have hhi := hp.dyadic_hi
  have htwo : 1 < (2 : ℕ) := by decide
  have hlog : Nat.log 2 p.2 ≤ Nat.log 2 p.1 := by
    first | exact Nat.log_mono_right hab | exact Nat.log_monotone 2 hab | exact?
  rw [min_eq_right hlog]
  first | exact Nat.log_eq_of_pow_le_of_lt_pow hlo hhi
        | exact Nat.log_eq_of_pow_le_of_lt_pow htwo hlo hhi
        | exact (Nat.log_eq_iff htwo hp.small_pos).2 ⟨hlo, hhi⟩
        | exact (Nat.log_eq_iff htwo hp.small_pos.ne').2 ⟨hlo, hhi⟩
        | exact?

/-- All `L * (2^L - 1)` decoded classes have different encoded sums. -/
theorem lower_bound {E : ℕ → ℕ} {M L : ℕ} (hdec : Decodes E (2 ^ L))
    (hbound : ∀ a, 0 < a → a < 2 ^ L → E a ≤ M) :
    L * (2 ^ L - 1) ≤ 2 * M + 1 := by
  classical
  let Cell := Fin L × Fin (2 ^ L - 1)
  let total : Cell → ℕ := fun x => 2 ^ (x.1.val + 1) + x.2.val
  have hex (x : Cell) : ∃ p : ℕ × ℕ, Valid (2 ^ L) x.1.val (total x) p := by
    have hexp : x.1.val + 1 ≤ L := x.1.isLt
    have hscale : (2 : ℕ) ^ (x.1.val + 1) ≤ 2 ^ L := by
      first | exact Nat.pow_le_pow_right (by decide) hexp
            | exact pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hexp
    have ht := x.2.isLt
    apply (attainable_iff hscale).2
    dsimp only [total]
    constructor <;> omega
  let pair (x : Cell) : ℕ × ℕ := Classical.choose (hex x)
  have hp (x : Cell) : Valid (2 ^ L) x.1.val (total x) (pair x) :=
    Classical.choose_spec (hex x)
  let f : Cell → Fin (2 * M + 1) := fun x =>
    ⟨E (pair x).1 + E (pair x).2, by
      have hv := hp x
      have ha := hbound (pair x).1 (lt_of_lt_of_le hv.small_pos hv.ordered) hv.large_lt
      have hb := hbound (pair x).2 hv.small_pos (lt_of_le_of_lt hv.ordered hv.large_lt)
      omega⟩
  have hinj : Function.Injective f := by
    intro x y he
    have hx := hp x
    have hy := hp y
    have he' : E (pair x).1 + E (pair x).2 = E (pair y).1 + E (pair y).2 :=
      congrArg Fin.val he
    obtain ⟨hs, hk⟩ := hdec (pair x).1 (pair x).2 (pair y).1 (pair y).2
      (lt_of_lt_of_le hx.small_pos hx.ordered) hx.large_lt hx.small_pos
      (lt_of_le_of_lt hx.ordered hx.large_lt)
      (lt_of_lt_of_le hy.small_pos hy.ordered) hy.large_lt hy.small_pos
      (lt_of_le_of_lt hy.ordered hy.large_lt) he'
    rw [label_eq hx, label_eq hy] at hk
    rw [hx.total, hy.total] at hs
    change 2 ^ (x.1.val + 1) + x.2.val = 2 ^ (y.1.val + 1) + y.2.val at hs
    rw [hk] at hs
    exact Prod.ext (Fin.ext hk) (Fin.ext (Nat.add_left_cancel hs))
  have hc := Fintype.card_le_of_injective f hinj
  change Fintype.card (Fin L × Fin (2 ^ L - 1)) ≤ Fintype.card (Fin (2 * M + 1)) at hc
  simpa only [Fintype.card_prod, Fintype.card_fin] using hc

/-- Rounding yields the integer lower bound on every uniform codeword bound. -/
theorem max_codeword_lower_bound {E : ℕ → ℕ} {M L : ℕ} (hdec : Decodes E (2 ^ L))
    (hbound : ∀ a, 0 < a → a < 2 ^ L → E a ≤ M) :
    L * (2 ^ L - 1) / 2 ≤ M := by
  have hc := lower_bound hdec hbound
  omega

private theorem dyadic_gt_linear (n : ℕ) : n + 3 < (2 : ℕ) ^ (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change n + 1 + 3 < (2 : ℕ) ^ ((n + 2) + 1)
    rw [pow_succ (2 : ℕ) (n + 2)]
    omega

/-- At depth `n + 2`, an integer multiple of the top dyadic scale bounding
every codeword requires a multiplier at least `n + 2`. -/
theorem integer_envelope_lower_bound {E : ℕ → ℕ} {n G : ℕ}
    (hdec : Decodes E (2 ^ (n + 2)))
    (hbound : ∀ a, 0 < a → a < 2 ^ (n + 2) → E a ≤ 2 ^ (n + 1) * G) :
    n + 2 ≤ G := by
  by_contra! hsmall
  have hg : G ≤ n + 1 := by omega
  have hcap := Nat.mul_le_mul_left (2 ^ (n + 1)) hg
  have hc := lower_bound hdec hbound
  have hpos : 0 < (2 : ℕ) ^ (n + 2) := by positivity
  have hnext : 2 ^ (n + 2) - 1 + 1 = (2 : ℕ) ^ (n + 2) := by omega
  have hprod := congrArg (fun z : ℕ => (n + 2) * z) hnext
  have hgap := dyadic_gt_linear n
  have hd : (2 : ℕ) ^ (n + 2) = 2 ^ (n + 1) * 2 := pow_succ _ _
  rw [hd] at hc hprod hgap
  nlinarith only [hc, hprod, hgap, hcap]

end Erdos39.CodecLowerBound
