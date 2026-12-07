import JointLattice

/-! An 18-prime certificate for an entire rank-two exponent sublattice. -/

namespace Erdos203Work.PencilLattice
set_option exponentiation.threshold 620000
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def step : ℕ := 617760
def modulus : ℕ := JointLattice.modulus * 1115473355483814662267506527325718808820476350044456113264048343116180582106767277
def seed : ℕ := JointLattice.seed + JointLattice.modulus * 158653872595282055937759425519770276860147349511747703479208882734549737272263859
def multiplier : ℕ := seed ^ 7

private structure Row where
  p : ℕ
  a : ℕ
  b : ℕ
  m : ℕ

private def rows : List Row := [
  ⟨201961,1,4175,33260⟩,
  ⟨16831,13459,13459,16232⟩,
  ⟨1327,895,378,798⟩,
  ⟨1909441,597686,1717685,1351684⟩,
  ⟨323137,168005,120500,192843⟩,
  ⟨161569,52700,5349,39241⟩,
  ⟨23869,15024,21935,9628⟩,
  ⟨3673,2116,2910,1013⟩,
  ⟨291721,152454,73852,167425⟩,
  ⟨10099,1719,6053,1206⟩,
  ⟨443,13,428,414⟩,
  ⟨15913,15100,4465,7030⟩,
  ⟨29173,18302,21452,14462⟩,
  ⟨388961,103880,54652,139228⟩,
  ⟨9181,8546,1013,4799⟩,
  ⟨59671,50310,497,20386⟩,
  ⟨47737,20646,21265,11987⟩,
  ⟨4591,305,1,945⟩]

private abbrev Valid (r : Row) : Prop :=
  1 < r.p ∧ r.p ≤ multiplier ∧ r.p ∣ modulus ∧
  2 ^ step ≡ r.a [MOD r.p] ∧ 3 ^ step ≡ r.b [MOD r.p] ∧
  r.a ^ 17 ≡ 1 [MOD r.p] ∧ r.b ^ 17 ≡ 1 [MOD r.p] ∧
  multiplier ≡ r.m [MOD r.p]

private abbrev Hits (r : Row) (i j : ℕ) : Prop :=
  r.p ∣ (2 * 3^8) * (r.a^i * r.b^j) * r.m + 1

private theorem checked (r : Row) (hr : r ∈ rows) : Valid r := by
  have all : rows.all (fun x => decide (Valid x)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp all) r hr)

private theorem covered (i j : Fin 17) : ∃ r ∈ rows, Hits r i.val j.val := by
  have all : ∀ x y : Fin 17, rows.any (fun r => decide (Hits r x.val y.val)) = true := by decide
  obtain ⟨r, hr, ok⟩ := List.any_eq_true.mp (all i j)
  exact ⟨r, hr, of_decide_eq_true ok⟩

theorem lattice (u v : ℕ) : Protected modulus multiplier
    (2 ^ (1+step*u) * 3 ^ (8+step*v)) := by
  obtain ⟨r, hr, hit⟩ := covered ⟨u%17, Nat.mod_lt _ (by decide)⟩ ⟨v%17, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hp, hle, hdiv, ha, hb, hpa, hpb, hm⟩ := checked r hr
  have hau := (ha.pow u).trans (power_mod_period hpa u)
  have hbv := (hb.pow v).trans (power_mod_period hpb v)
  have h := ((((hau.mul hbv).mul_left (2*3^8)).mul hm).add_right 1)
  have eq : 2 ^ (1+step*u) * 3 ^ (8+step*v) =
      (2 * 3^8) * ((2^step)^u * (3^step)^v) := by
    rw [pow_add, pow_add, pow_mul, pow_mul]
    ring
  rw [eq]
  exact ⟨r.p,hp,hle,hdiv,(Nat.ModEq.dvd_iff h (dvd_refl _)).2 hit⟩

theorem finite_band_and_two_lattices (cs : List ℕ) (hc : ∀ c ∈ cs, 0 < c) :
    ∃ y : ℕ, 2 ≤ y ∧ (y ^ 7).Coprime 6 ∧
      (∀ c ∈ cs, ¬ (c * y ^ 7 + 1).Prime) ∧
      (∀ k l : ℕ,
        ((k ≤ l + 4 ∧ l ≤ k + 3) ∨ (∃ u, k = 1+37*u ∧ l ≡ 7+444*u [MOD 2220]) ∨ (∃ u v, k = 1+step*u ∧ l = 8+step*v) ∨ (7 ∣ k ∧ 7 ∣ l) ∨
          1 < Nat.gcd (2 ^ k * 3 ^ l * multiplier + 1) modulus) →
        ¬ (2 ^ k * 3 ^ l * y ^ 7 + 1).Prime) := by
  obtain ⟨y, B, hy0, hyc, hB, _, hf⟩ :=
    finite_extension 7 (by decide) cs modulus seed (by decide) (by decide) hc
  have h2 : 2 ≤ y := (show 2 ≤ seed by decide).trans hy0
  have hcon : y ^ 7 ≡ multiplier [MOD modulus] := hyc.pow 7
  have hle : multiplier ≤ y ^ 7 := Nat.pow_le_pow_left hy0 7
  have hr : y ^ 7 % 6 = 1 :=
    (Nat.ModEq.of_dvd (by decide : 6 ∣ modulus) hcon).trans (by decide : multiplier ≡ 1 [MOD 6])
  have hcop : (y ^ 7).Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hr]
    decide
  refine ⟨y, h2, hcop, fun c h => (hf c h).nonprime (hc c h), ?_⟩
  intro k l h
  rcases h with ⟨hk,hl⟩ | ⟨u,rfl,hl⟩ | ⟨u,v,rfl,rfl⟩ | ⟨hk,hl⟩ | h
  · exact (((JointLattice.band k l hk hl).transfer (by decide : JointLattice.modulus ∣ modulus) (by decide : JointLattice.multiplier ≤ multiplier) (by decide : multiplier ≡ JointLattice.multiplier [MOD JointLattice.modulus])).transfer hB hle hcon).nonprime (by positivity)
  · exact (((JointLattice.lattice u l hl).transfer (by decide : JointLattice.modulus ∣ modulus) (by decide : JointLattice.multiplier ≤ multiplier) (by decide : multiplier ≡ JointLattice.multiplier [MOD JointLattice.modulus])).transfer hB hle hcon).nonprime (by positivity)
  · exact ((lattice u v).transfer hB hle hcon).nonprime (by positivity)
  · exact seventh_grid y h2 k l hk hl
  · exact FourthCover.nonprime_of_shared_gcd (by decide : 0 < modulus) (by positivity)
      ((show modulus ≤ multiplier by decide).trans hle) hcon h

end Erdos203Work.PencilLattice
