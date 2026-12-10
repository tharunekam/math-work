import lemmas.AssignedHorizonWeightCCA8

/-!
# Natural proxy weights at assigned horizons

This finite bridge follows equations (41)-(43) of polarized-9c42's weighted
mixed-gap argument, using the assigned-horizon certificate of this session.
The endpoint code is due to session 3727; the critical-profile framework is
from 6b31 and the mixed-incidence framework is from e7c4 and c022. Preserve W96
and those contributors' original mathematical credit.

Natural reciprocal-square-root proxies allow the natural-weight incidence
results to feed the original endpoint summands. This does not prove the
analytic lower mass estimate or resolve the offset-scale obstruction.
Formalization: sess-20261210-0036-cca8.
-/

namespace AssignedProxyWeightCCA8

/-- An integer proxy with one common scale for all positive lower marks. -/
def proxyWeight (D a : Nat) : Nat := Nat.sqrt (D ^ 2 / a)

/-- The upper normalization holds even at zero, with natural division. -/
theorem proxy_weight_upper (D a : Nat) :
    a * (proxyWeight D a) ^ 2 ≤ D ^ 2 := by
  have hs : (proxyWeight D a) ^ 2 ≤ D ^ 2 / a := by
    rw [Nat.pow_two (proxyWeight D a)]
    exact Nat.sqrt_le (D ^ 2 / a)
  calc
    a * (proxyWeight D a) ^ 2 ≤ a * (D ^ 2 / a) :=
      Nat.mul_le_mul_left a hs
    _ = (D ^ 2 / a) * a := Nat.mul_comm _ _
    _ ≤ D ^ 2 := Nat.div_mul_le_self _ _

/-- When the scale reaches the mark, the proxy loses less than a factor two
at the square-root level. No real square root is needed in the certificate. -/
theorem proxy_weight_lower (D a : Nat) (ha : 0 < a) (haD : a ≤ D ^ 2) :
    D ^ 2 < 4 * a * (proxyWeight D a) ^ 2 := by
  let s := proxyWeight D a
  have hquot : 0 < D ^ 2 / a := Nat.div_pos haD ha
  have hsupper : D ^ 2 / a < (s + 1) * (s + 1) := by
    simpa only [s, proxyWeight, Nat.succ_eq_add_one] using
      Nat.lt_succ_sqrt (D ^ 2 / a)
  have hspos : 0 < s := by
    by_cases hz : s = 0
    · simp only [hz, Nat.zero_add, Nat.one_mul] at hsupper
      omega
    · omega
  have hsadd : s + 1 ≤ s + s := by omega
  have hssquare : (s + 1) * (s + 1) ≤ 4 * (s * s) := by
    calc
      (s + 1) * (s + 1) ≤ (s + s) * (s + s) := Nat.mul_le_mul hsadd hsadd
      _ = 4 * (s * s) := by
        simp only [Nat.add_mul, Nat.mul_add]
        omega
  calc
    D ^ 2 < ((s + 1) * (s + 1)) * a := (Nat.div_lt_iff_lt_mul ha).mp hsupper
    _ ≤ (4 * (s * s)) * a := Nat.mul_le_mul_right a hssquare
    _ = 4 * a * (proxyWeight D a) ^ 2 := by
      simp only [s, Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- A normalized natural pair weight contributes to the actual endpoint
weight at every horizon between the upper mark and four times that mark. -/
theorem assigned_proxy_weight (a y N u v D : Nat) (ha : 0 < a) (hay : a ≤ y)
    (hyN : y ≤ N) (hNy : N < 4 * y)
    (hu : a * u ^ 2 ≤ D ^ 2) (hv : y * v ^ 2 ≤ D ^ 2) :
    N * u * v ≤ 4 * D ^ 2 * Nat.sqrt (N / a) := by
  let s := Nat.sqrt (N / a)
  have base : N ^ 2 ≤ 16 * a * y * s ^ 2 :=
    AssignedHorizonWeightCCA8.assigned_horizon_weight a y N ha hay hyN hNy
  have square : (N * u * v) ^ 2 ≤ (4 * D ^ 2 * s) ^ 2 := by
    calc
      (N * u * v) ^ 2 = N ^ 2 * (u ^ 2 * v ^ 2) := by
        simp only [Nat.pow_two, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (16 * a * y * s ^ 2) * (u ^ 2 * v ^ 2) :=
        Nat.mul_le_mul_right (u ^ 2 * v ^ 2) base
      _ = (16 * s ^ 2) * ((a * u ^ 2) * (y * v ^ 2)) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (16 * s ^ 2) * (D ^ 2 * D ^ 2) :=
        Nat.mul_le_mul_left (16 * s ^ 2) (Nat.mul_le_mul hu hv)
      _ = (4 * D ^ 2 * s) ^ 2 := by
        simp only [Nat.pow_two]
        change ((4 * 4) * (s * s)) * ((D * D) * (D * D)) =
          (4 * (D * D) * s) * (4 * (D * D) * s)
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp square

/-- The pair bridge uses the registered code's genuine gap label. All range
and positivity facts follow from marked endpoints and consistency. -/
theorem consistent_gap_proxy_weight {b : Nat → Nat}
    (code : EndpointGapInvolution.Consistent b) {a y N u v D : Nat}
    (ha : EndpointGapInvolution.Mark b a) (hy : EndpointGapInvolution.Mark b y)
    (hay : a < y) (hyN : y ≤ N) (hNy : N < 4 * y)
    (hu : a * u ^ 2 ≤ D ^ 2) (hv : y * v ^ 2 ≤ D ^ 2) :
    0 < y - a ∧ y - a ≤ N ∧ 0 < b (y - a) ∧
      N * u * v ≤ 4 * D ^ 2 * Nat.sqrt (N / b (y - a)) := by
  have haPos : 0 < a := by
    obtain ⟨i, hi, hbi, hm⟩ := ha
    rcases hm with rfl | rfl <;> omega
  have hgap := EndpointGapInvolution.difference code ha hy hay
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [hgap]
  exact assigned_proxy_weight a y N u v D haPos (Nat.le_of_lt hay) hyN hNy hu hv

/-- Constructive proxies supply both normalization premises automatically. -/
theorem consistent_gap_sqrt_proxy {b : Nat → Nat}
    (code : EndpointGapInvolution.Consistent b) {a y N D : Nat}
    (ha : EndpointGapInvolution.Mark b a) (hy : EndpointGapInvolution.Mark b y)
    (hay : a < y) (hyN : y ≤ N) (hNy : N < 4 * y) :
    N * proxyWeight D a * proxyWeight D y ≤
      4 * D ^ 2 * Nat.sqrt (N / b (y - a)) :=
  (consistent_gap_proxy_weight code ha hy hay hyN hNy
    (proxy_weight_upper D a) (proxy_weight_upper D y)).2.2.2

/-- The index of the first power of four at or above the positive input.
The value at zero is a harmless convention; the horizon bounds require y>0. -/
def horizonIndex : Nat → Nat
  | 0 => 0
  | n + 1 => if n + 1 ≤ 4 ^ horizonIndex n then horizonIndex n else horizonIndex n + 1

/-- A positive upper endpoint is assigned to a power of four in its
half-open interval [y,4y). -/
theorem horizon_index_bounds (y : Nat) (hy : 0 < y) :
    y ≤ 4 ^ horizonIndex y ∧ 4 ^ horizonIndex y < 4 * y := by
  induction y with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      decide
    · obtain ⟨hlo, hhi⟩ := ih (by omega)
      by_cases hnext : n + 1 ≤ 4 ^ horizonIndex n
      · simp only [horizonIndex, if_pos hnext]
        omega
      · simp only [horizonIndex, if_neg hnext, Nat.pow_succ]
        omega

/-- Any power of four reaching y has index at least the assigned index.
Its value can therefore clear this horizon's denominator exactly. -/
theorem horizon_index_le_and_dvd {y J : Nat} (hy : 0 < y) (hJ : y ≤ 4 ^ J) :
    horizonIndex y ≤ J ∧ 4 ^ horizonIndex y ∣ 4 ^ J := by
  have hupper := (horizon_index_bounds y hy).2
  have hle : horizonIndex y ≤ J := by
    apply Nat.le_of_not_gt
    intro hlt
    have hpow : 4 ^ (J + 1) ≤ 4 ^ horizonIndex y :=
      Nat.pow_le_pow_right (by decide : 0 < 4) hlt
    rw [Nat.pow_succ] at hpow
    omega
  exact ⟨hle, Nat.pow_dvd_pow 4 hle⟩

/-- The half-open bounds select a unique index. Thus assigning original
pairs by their upper endpoint partitions them without overlap. -/
theorem horizon_index_unique {y j : Nat} (hy : 0 < y)
    (hlo : y ≤ 4 ^ j) (hhi : 4 ^ j < 4 * y) : horizonIndex y = j := by
  have hle := (horizon_index_le_and_dvd hy hlo).1
  have hmin := (horizon_index_bounds y hy).1
  apply Nat.le_antisymm hle
  apply Nat.le_of_not_gt
  intro hlt
  have hpow : 4 ^ (horizonIndex y + 1) ≤ 4 ^ j :=
    Nat.pow_le_pow_right (by decide : 0 < 4) hlt
  rw [Nat.pow_succ] at hpow
  omega

end AssignedProxyWeightCCA8
