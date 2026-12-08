import SeedProgressionBlocks

namespace SeedProgressionBound

set_option exponentiation.threshold 800000
set_option maxRecDepth 4096
set_option maxHeartbeats 0

certify_segment segment08 at 8
certify_segment segment09 at 9
certify_segment segment10 at 10
certify_segment segment11 at 11
certify_segment segment12 at 12
certify_segment segment13 at 13
certify_segment segment14 at 14
certify_segment segment15 at 15

private theorem clean : ∀ segment : Nat, segment < 16 → Clean segment
  | 0, _ => segment00
  | 1, _ => segment01
  | 2, _ => segment02
  | 3, _ => segment03
  | 4, _ => segment04
  | 5, _ => segment05
  | 6, _ => segment06
  | 7, _ => segment07
  | 8, _ => segment08
  | 9, _ => segment09
  | 10, _ => segment10
  | 11, _ => segment11
  | 12, _ => segment12
  | 13, _ => segment13
  | 14, _ => segment14
  | 15, _ => segment15
  | i+16, h => by omega

/-- Every tested term is coprime to the whole cubic seed sum, including composite terms. -/
theorem index_coprime {k : Nat} (positive : 1 ≤ k) (bounded : k ≤ 65536) :
    Nat.gcd (1+524288*k) (53^786432+1) = 1 := by
  let b := (k-1)/4096
  let j := (k-1)%4096
  have hb : b < 16 := by dsimp [b]; omega
  have hj : j < 2^12 := Nat.mod_lt _ (by decide)
  have same : 1+4096*b+j = k := by dsimp [b,j]; omega
  have divides := term_dvd (first := 1+4096*b) hj
  rw [same] at divides
  have g := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left (candidate k) (53^786432+1)) divides)
    (Nat.gcd_dvd_right (candidate k) (53^786432+1))
  rw [(clean b hb).coprime] at g
  exact Nat.eq_one_of_dvd_one g

theorem index_exclusion {k : Nat} (positive : 1 ≤ k) (bounded : k ≤ 65536) :
    ¬ (1+524288*k) ∣ 53^786432+1 := by
  intro div
  have d := Nat.dvd_gcd (Nat.dvd_refl _) div
  rw [index_coprime positive bounded] at d
  have := Nat.eq_one_of_dvd_one d
  omega

private def squareMod (a q : Nat) : Nat → Nat
  | 0 => a % q
  | n+1 => let x := squareMod a q n; x*x % q

private theorem squareMod_eq (a q n : Nat) : squareMod a q n = a^(2^n) % q := by
  induction n with
  | zero => simp [squareMod]
  | succ n ih =>
    simp only [squareMod, ih, Nat.pow_succ 2 n, Nat.pow_mul, Nat.pow_two]
    exact (Nat.mul_mod _ _ _).symm

/-- Compute the seed residue using exactly eighteen modular squarings from 53³. -/
def residueTest (k : Nat) : Bool :=
  let q := candidate k
  (squareMod 148877 q 18 + 1) % q != 0

theorem all_residue_checks : (List.range 65536).all (fun i => residueTest (i+1)) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  have hi := List.mem_range.mp mem
  apply bne_iff_ne.mpr
  have pow : (148877 : Nat)^(2^18) = 53^786432 :=
    (congrArg (fun a : Nat => a^(2^18)) (show 148877 = (53 : Nat)^3 by decide)).trans
      ((Nat.pow_mul 53 3 (2^18)).symm.trans
        (congrArg (fun e : Nat => (53 : Nat)^e) (show 3*2^18 = 786432 by decide)))
  change (squareMod 148877 (candidate (i+1)) 18 + 1) % candidate (i+1) ≠ 0
  rw [squareMod_eq, Nat.mod_add_mod, pow]
  exact fun eq => index_exclusion (k := i+1) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero eq)

theorem divisor_lower_bound {q : Nat} (nontrivial : 1 < q) (residue : q % 524288 = 1)
    (divides : q ∣ 53^786432+1) : 34359738369 < q := by
  let k := q/524288
  have form : q = 1+524288*k := by dsimp [k]; omega
  by_cases large : 34359738369 < q
  · exact large
  · have positive : 1 ≤ k := by omega
    have bounded : k ≤ 65536 := by omega
    exact False.elim (index_exclusion positive bounded (form ▸ divides))

end SeedProgressionBound
