import OMAStatements.S_oeis_a392775
import Mathlib.Tactic

namespace MathFleet.W865

private theorem progression_residue (t : ℕ) :
    ∃ k : ℕ, 2 ^ (201 + 360 * t) = 44316195 * k + 4703987 := by
  induction t with
  | zero => exact ⟨72521480883410242036436661240486129394556684922195727, by decide⟩
  | succ t ih =>
    obtain ⟨k, hk⟩ := ih
    have he : 201 + 360 * (t + 1) = (201 + 360 * t) + 360 := by omega
    have hp : (2 : ℕ)^360 = 44316195 * 52995131526382922267795793316401307182976393819648096383439304108401206942848059122939119623983257205 + 1 := by decide
    rw [he, pow_add, hk, hp]
    exact ⟨44316195 * k * 52995131526382922267795793316401307182976393819648096383439304108401206942848059122939119623983257205 + k + 4703987 * 52995131526382922267795793316401307182976393819648096383439304108401206942848059122939119623983257205, by ring⟩

theorem dyadic_cover_divisors :
    ∀ t : ℕ, let x := 2 ^ (201 + 360 * t)
    3 ∣ 4 * x + 1 ∧
    17 ∣ 8 * x + 1 ∧
    3 ∣ 16 * x + 1 ∧
    7 ∣ 6 * x + 1 ∧
    5 ∣ 12 * x + 1 ∧
    61 ∣ 24 * x + 1 ∧
    11 ∣ 5 * x + 1 ∧
    3 ∣ 10 * x + 1 ∧
    7 ∣ 20 * x + 1 ∧
    3 ∣ 7 * x + 1 ∧
    37 ∣ 14 * x + 1 ∧
    3 ∣ 28 * x + 1 ∧
    3 ∣ 8 * x - 1 ∧
    7 ∣ 32 * x - 11 ∧
    3 ∣ 32 * x - 19 ∧
    3 ∣ 8 * x - 7 := by
  intro t
  dsimp only
  obtain ⟨k, hk⟩ := progression_residue t
  rw [hk]
  refine ⟨
    ⟨59088260 * k + 6271983, by omega⟩,
    ⟨20854680 * k + 2213641, by omega⟩,
    ⟨236353040 * k + 25087931, by omega⟩,
    ⟨37985310 * k + 4031989, by omega⟩,
    ⟨106358868 * k + 11289569, by omega⟩,
    ⟨17435880 * k + 1850749, by omega⟩,
    ⟨20143725 * k + 2138176, by omega⟩,
    ⟨147720650 * k + 15679957, by omega⟩,
    ⟨126617700 * k + 13439963, by omega⟩,
    ⟨103404455 * k + 10975970, by omega⟩,
    ⟨16768290 * k + 1779887, by omega⟩,
    ⟨413617820 * k + 43903879, by omega⟩,
    ⟨118176520 * k + 12543965, by omega⟩,
    ⟨202588320 * k + 21503939, by omega⟩,
    ⟨472706080 * k + 50175855, by omega⟩,
    ⟨118176520 * k + 12543963, by omega⟩⟩

end MathFleet.W865
