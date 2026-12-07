import Mathlib

namespace Erdos1052.FixedSecondGeneration

/-- A chain starts at a divisor of N; each subsequent term divides its
predecessor plus one with quotient at least two. -/
inductive SuccessorPath (N : ℕ) : ℕ → Prop
  | root (q p : ℕ) (positive : 0 < p) (eqn : N = p * q) : SuccessorPath N q
  | next {q : ℕ} (before : SuccessorPath N q) (t d : ℕ)
      (hd : 2 ≤ d) (eqn : q + 1 = d * t) : SuccessorPath N t

theorem SuccessorPath.interval {N t : ℕ} (path : SuccessorPath N t) :
    ∃ h k : ℕ, k < h ∧ N + k = h * t := by
  induction path with
  | root q p hp eqn =>
    exact ⟨p, 0, hp, by simpa using eqn⟩
  | next before t d hd eqn ih =>
    obtain ⟨h, k, hkh, hlin⟩ := ih
    refine ⟨h * d, k + h, ?_, ?_⟩
    · have htwo := Nat.mul_le_mul_left h hd
      omega
    · have hh := congrArg (fun x : ℕ => h * x) eqn
      simp only [Nat.mul_add, Nat.mul_one] at hh
      calc
        N + (k + h) = (N + k) + h := by omega
        _ = (h * d) * t := by rw [hlin]; simpa [Nat.mul_assoc] using hh

/-- The same numerical cut is valid at arbitrary depth. -/
theorem all_depth_cut (N t M : ℕ) (path : SuccessorPath N t)
    (ht : 0 < t) (hM : 2 < M) (hn : 0 < N % M)
    (cut : 2 * N < (M - N % M) * (M - 2)) :
    ¬ M ∣ t + 1 := by
  intro hdiv
  obtain ⟨h, k, hkh, hcount⟩ := path.interval
  let z := h + k
  have hid : N + z = h * (t + 1) := by
    dsimp [z]
    calc
      N + (h + k) = (N + k) + h := by omega
      _ = h * (t + 1) := by rw [hcount]; ring
  have hzdiv : M ∣ N + z := by rw [hid]; exact dvd_mul_of_dvd_right hdiv _
  have hlo : M - N % M ≤ z := by
    by_contra! neg
    have hnlt : N % M < M := Nat.mod_lt _ (by omega)
    have hlt : N % M + z < M := by omega
    have hz : (N + z) % M = 0 := Nat.mod_eq_zero_of_dvd hzdiv
    have he : (N % M + z) % M = (N + z) % M := Nat.mod_add_mod _ _ _
    rw [Nat.mod_eq_of_lt hlt, hz] at he
    omega
  have hup : z * (t - 1) ≤ 2 * N := by
    obtain ⟨l,hl⟩ : ∃ l, h = k+l := ⟨h-k, by omega⟩
    obtain ⟨v,hv⟩ : ∃ v, t = v+1 := ⟨t-1,by omega⟩
    dsimp [z]
    rw [hl, hv, Nat.add_sub_cancel]
    rw [hl, hv] at hcount
    nlinarith [Nat.zero_le (l * (v+2))]
  have hMt : M ≤ t+1 := Nat.le_of_dvd (by omega) hdiv
  have hprod := Nat.mul_le_mul hlo (show M-2 ≤ t-1 by omega)
  omega

private def A : ℕ := (13313^64 + 1) / 2
private def B : ℕ := (39937^64 + 1) / 2
private def C : ℕ := (2^3328 + 1) / ((2^256 + 1) * 13313 * 39937)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem all_depth_A {t : ℕ} (chain : SuccessorPath A t) (ht : 0 < t) :
    ¬ 2^439 ∣ t+1 :=
  all_depth_cut A t (2^439) chain ht (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem all_depth_B {t : ℕ} (chain : SuccessorPath B t) (ht : 0 < t) :
    ¬ 2^491 ∣ t+1 :=
  all_depth_cut B t (2^491) chain ht (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem all_depth_C {t : ℕ} (chain : SuccessorPath C t) (ht : 0 < t) :
    ¬ 2^1524 ∣ t+1 :=
  all_depth_cut C t (2^1524) chain ht (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

#print axioms SuccessorPath.interval
#print axioms all_depth_cut
#print axioms all_depth_A
#print axioms all_depth_B
#print axioms all_depth_C

end Erdos1052.FixedSecondGeneration
