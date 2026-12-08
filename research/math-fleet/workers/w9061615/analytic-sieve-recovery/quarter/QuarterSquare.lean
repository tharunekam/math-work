import AcceptedGap
import Mathlib.Data.Nat.Sqrt

/-!
# Prime squares near one quarter of a primorial period

Write `primorial x = 2*h`. An odd prime square has residue one modulo four.
It therefore gives an odd unit at one of the two signed offsets from `h/2`.
The accepted prime-gap theorem can locate such a square in a specified block.
-/

open Filter Nat

namespace Fleet687.QuarterSquare

private lemma odd_square_mod_four {q : ℕ} (hq : Odd q) : q ^ 2 % 4 = 1 := by
  obtain ⟨k, hk⟩ := hq
  have hform : q = 2 * k + 1 := by omega
  have hsquare : q ^ 2 = 4 * (k * k + k) + 1 := by rw [hform]; ring
  rw [hsquare]
  omega

private lemma half_unit {n h s : ℕ} (hs : s.Coprime h) (hn : Odd n)
    (identity : h + s = 2 * n ∨ 2 * n + s = h) : n.Coprime (2 * h) := by
  apply Nat.coprime_mul_iff_right.mpr
  refine ⟨Nat.coprime_two_right.mpr hn, ?_⟩
  by_contra bad
  obtain ⟨p, hp, hpn, hph⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have hpn' : p ∣ 2 * n := dvd_mul_of_dvd_right hpn 2
  have hps : p ∣ s := by
    rcases identity with eqn | eqn
    · apply (Nat.dvd_add_iff_right hph).mpr
      rwa [eqn]
    · apply (Nat.dvd_add_iff_right hpn').mpr
      rwa [eqn]
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hs hps hph)

/-- Quarter-period sites from a prime beyond the sieve. The signed identities
specify exactly which half-integer centers contribute a primorial unit. -/
theorem square_site {x h q : ℕ} (hx : 2 ≤ x) (factor : primorial x = 2 * h)
    (hq : q.Prime) (hxq : x < q) :
    (h % 4 = 1 →
      let n := (h + q ^ 2) / 2
      2 * n = h + q ^ 2 ∧ n.Coprime (primorial x)) ∧
    (h % 4 = 3 → q ^ 2 ≤ h →
      let n := (h - q ^ 2) / 2
      2 * n + q ^ 2 = h ∧ n.Coprime (primorial x)) := by
  have hsquare := odd_square_mod_four (hq.odd_of_ne_two (by omega))
  have hqP : q.Coprime (primorial x) :=
    hq.coprime_iff_not_dvd.mpr fun divides => (not_le.mpr hxq) (hq.dvd_primorial_iff.mp divides)
  have hdiv : h ∣ primorial x := ⟨2, by omega⟩
  have hs : (q ^ 2).Coprime h := (hqP.of_dvd_right hdiv).pow_left 2
  constructor
  · intro hr
    dsimp only
    refine ⟨by omega, ?_⟩
    rw [factor]
    exact half_unit hs ⟨(h + q ^ 2) / 4, by omega⟩ (Or.inl (by omega))
  · intro hr hbound
    dsimp only
    refine ⟨by omega, ?_⟩
    rw [factor]
    exact half_unit hs ⟨(h - q ^ 2) / 4, by omega⟩ (Or.inr (by omega))

/-- In the direction determined by the odd half-period modulo four, take the
integer square roots of the doubled block endpoints. The prime-gap budget at
these indices forces an explicit coprime site in the original block. -/
theorem square_corridors :
    ∀ᶠ x : ℕ in atTop, ∀ h b y : ℕ, primorial x = 2 * h →
      ((h % 4 = 1 ∧ h ≤ 2 * b ∧
        let t := (2 * b - h).sqrt
        let u := (2 * (b + y) - h).sqrt
        x ≤ t ∧ t ^ 2 ≤ (u - t) ^ 3) ∨
       (h % 4 = 3 ∧ 2 * (b + y) < h ∧
        let t := (h - 2 * (b + y) - 1).sqrt
        let u := (h - 2 * b - 1).sqrt
        x ≤ t ∧ t ^ 2 ≤ (u - t) ^ 3)) →
      ∃ m ∈ Finset.Icc 1 y, (b + m).Coprime (primorial x) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp OMA_E687_III_H1.sol
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with x hx hx2
  intro h b y factor corridor
  have gap (t u : ℕ) (hxt : x ≤ t) (hroom : t ^ 2 ≤ (u - t) ^ 3) :
      ∃ q : ℕ, q.Prime ∧ x < q ∧ t < q ∧ q ≤ u := by
    obtain ⟨q, hq, hlow, hsize⟩ := hN t (hx.trans hxt)
    have step : q - t ≤ u - t :=
      (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp (hsize.trans hroom)
    exact ⟨q, hq, hxt.trans_lt hlow, hlow, by omega⟩
  rcases corridor with ⟨hr, hside, hxt, hroom⟩ | ⟨hr, hside, hxt, hroom⟩
  · obtain ⟨q, hq, hxq, hlo, hhi⟩ :=
      gap (2 * b - h).sqrt (2 * (b + y) - h).sqrt hxt hroom
    have low := Nat.sqrt_lt'.mp hlo
    have high := Nat.le_sqrt'.mp hhi
    obtain ⟨identity, unit⟩ := (square_site hx2 factor hq hxq).1 hr
    let n := (h + q ^ 2) / 2
    have ident : 2 * n = h + q ^ 2 := identity
    have hn : b < n ∧ n ≤ b + y := by omega
    refine ⟨n - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rwa [show b + (n - b) = n by omega]
  · obtain ⟨q, hq, hxq, hlo, hhi⟩ :=
      gap (h - 2 * (b + y) - 1).sqrt (h - 2 * b - 1).sqrt hxt hroom
    have low := Nat.sqrt_lt'.mp hlo
    have high := Nat.le_sqrt'.mp hhi
    obtain ⟨identity, unit⟩ := (square_site hx2 factor hq hxq).2 hr (by omega)
    let n := (h - q ^ 2) / 2
    have ident : 2 * n + q ^ 2 = h := identity
    have hn : b < n ∧ n ≤ b + y := by omega
    refine ⟨n - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rwa [show b + (n - b) = n by omega]

/-- Every integral reduced-denominator center is separated from the fractional
quarter-period by at least `P/(4*d)`, expressed without division. -/
theorem reduced_center_separation (x c : ℕ) :
    let P := primorial x
    let d := P / P.gcd c
    P + 4 * (d * c) ≤ d * P ∨ d * P + P ≤ 4 * (d * c) := by
  let P := primorial x
  let g := P.gcd c
  let d := P / g
  change P + 4 * (d * c) ≤ d * P ∨ d * P + P ≤ 4 * (d * c)
  have hg : g ∣ P := Nat.gcd_dvd_left P c
  have hdg : d * g = P := Nat.div_mul_cancel hg
  have hdP : d ∣ P := ⟨g, hdg.symm⟩
  have noFour : ¬ 4 ∣ d := fun h4 =>
    (Nat.squarefree_iff_prime_squarefree.mp (squarefree_primorial x) 2 Nat.prime_two) (h4.trans hdP)
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_right P c
  change c = g * a at ha
  have hfactor : d * c = a * P := by
    calc
      d * c = d * (g * a) := congrArg (d * ·) ha
      _ = (d * g) * a := (Nat.mul_assoc _ _ _).symm
      _ = a * P := by rw [hdg, Nat.mul_comm]
  have different : 4 * a ≠ d := fun same => noFour ⟨a, same.symm⟩
  rcases lt_or_gt_of_ne different with low | high
  · left
    calc
      P + 4 * (d * c) = (4 * a + 1) * P := by rw [hfactor]; ring
      _ ≤ d * P := Nat.mul_le_mul_right P (by omega)
  · right
    calc
      d * P + P = (d + 1) * P := by ring
      _ ≤ (4 * a) * P := Nat.mul_le_mul_right P (by omega)
      _ = 4 * (d * c) := by rw [hfactor]; ring

end Fleet687.QuarterSquare

#print axioms Fleet687.QuarterSquare.square_site
#print axioms Fleet687.QuarterSquare.square_corridors
#print axioms Fleet687.QuarterSquare.reduced_center_separation
