import DiagonalCover
import PeriodicDiagonal
import SeventhPower

namespace Erdos203Work.FourthCover

def A : ℕ := 21446403769481187309058488331222107520450901987919438510
def residue : ℕ := 6624304891442473520361023103181260045804081973340170543
def seed : ℕ := 15223847401008165887326403512493323163750329601234739307

private def divisor (t : Fin 60) : ℕ :=
  let u := t.val / 2
  if t.val % 2 = 0 then 7
  else if u % 5 = 0 then 311
  else if u % 5 = 1 then 11
  else if u % 5 = 2 then 101
  else if u % 10 = 3 then 241
  else if u % 10 = 8 then 6781
  else if u % 15 = 4 then 1171
  else if u % 15 = 9 then 1201
  else if u % 30 = 14 then 61
  else 181

private theorem rows : ∀ t : Fin 60, 1 < divisor t ∧ divisor t ≤ residue ∧
    divisor t ∣ A ∧ 6 ^ 60 ≡ 1 [MOD divisor t] ∧
    divisor t ∣ 6 ^ t.val * (9 * residue) + 1 := by decide

theorem next_diagonal_protected (t : ℕ) : Protected A residue (6 ^ t * 9) := by
  let i : Fin 60 := ⟨t % 60, Nat.mod_lt _ (by decide)⟩
  obtain ⟨h1, h2, hA, hp, hrow⟩ := rows i
  have he := ((power_mod_period hp t).mul_right (9 * residue)).add_right 1
  refine ⟨divisor i, h1, h2, hA, ?_⟩
  simpa [Nat.mul_assoc] using (Nat.ModEq.dvd_iff he (dvd_refl _)).2 hrow

/-- All modular fibers can be recognized together using a single gcd.
The input modulus may be composite. -/
theorem nonprime_of_shared_gcd {M r v c : ℕ} (hM : 0 < M) (hc : 0 < c)
    (hle : M ≤ v) (hv : v ≡ r [MOD M]) (hg : 1 < Nat.gcd (c * r + 1) M) :
    ¬ (c * v + 1).Prime := by
  let d := Nat.gcd (c * r + 1) M
  have hdM : d ∣ M := Nat.gcd_dvd_right _ _
  have he := ((Nat.ModEq.of_dvd hdM hv).mul_left c).add_right 1
  have hdv : d ∣ c * v + 1 :=
    (Nat.ModEq.dvd_iff he (dvd_refl _)).2 (Nat.gcd_dvd_left _ _)
  exact (show Protected M v c from
    ⟨d, hg, (Nat.le_of_dvd hM hdM).trans hle, hdM, hdv⟩).nonprime hc

def Covered (k l : ℕ) : Prop :=
  1 < Nat.gcd (2 ^ k * 3 ^ l * residue + 1) A ∨
  PeriodicDiagonal.Covered k l ∨ l = k + 2 ∨ (7 ∣ k ∧ 7 ∣ l)

/-- One multiplier for every pair in the indicated infinite set, together with
any prescribed finite set of positive coefficients. -/
theorem finite_plus_four_diagonals_and_power_grid
    (cs : List ℕ) (hc : ∀ c ∈ cs, 0 < c) :
    ∃ y : ℕ, 2 ≤ y ∧ (y ^ 7).Coprime 6 ∧
      (∀ c ∈ cs, ¬ (c * y ^ 7 + 1).Prime) ∧
      (∀ k l : ℕ, Covered k l → ¬ (2 ^ k * 3 ^ l * y ^ 7 + 1).Prime) := by
  obtain ⟨y, B, hy0, hy, hAB, _, hf⟩ :=
    finite_extension 7 (by decide) cs A seed (by decide) (by decide) hc
  have hy2 : 2 ≤ y := (show 2 ≤ seed by decide).trans hy0
  have hres : y ^ 7 ≡ residue [MOD A] :=
    (hy.pow 7).trans (by decide : seed ^ 7 ≡ residue [MOD A])
  have hsize : A ≤ y ^ 7 :=
    (show A ≤ seed ^ 7 by decide).trans (Nat.pow_le_pow_left hy0 7)
  have hbase : enlargedModulus ∣ A := by decide
  have hprev : y ^ 7 ≡ middleResidue [MOD enlargedModulus] :=
    (Nat.ModEq.of_dvd hbase hres).trans (by decide : residue ≡ middleResidue [MOD enlargedModulus])
  have hg : y ^ 7 % 6 = 1 :=
    (Nat.ModEq.of_dvd (by decide : 6 ∣ A) hres).trans (by decide : residue ≡ 1 [MOD 6])
  have hcop : (y ^ 7).Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hg]
    decide
  refine ⟨y, hy2, hcop, fun c h => (hf c h).nonprime (hc c h), ?_⟩
  intro k l h
  rcases h with h | h | rfl | ⟨h1,h2⟩
  · exact nonprime_of_shared_gcd (by decide : 0 < A) (by positivity) hsize hres h
  · exact ((PeriodicDiagonal.covered_protected k l h).transfer (dvd_trans hbase hAB)
      ((show middleResidue ≤ A by decide).trans hsize) hprev).nonprime (by positivity)
  · have he : (2 : ℕ) ^ k * 3 ^ (k + 2) = 6 ^ k * 9 := by
      rw [pow_add, show (6 : ℕ) = 2 * 3 by decide, mul_pow]; ring
    rw [he]
    exact ((next_diagonal_protected k).transfer hAB
      ((show residue ≤ A by decide).trans hsize) hres).nonprime (by positivity)
  · exact seventh_grid y hy2 k l h1 h2

end Erdos203Work.FourthCover
