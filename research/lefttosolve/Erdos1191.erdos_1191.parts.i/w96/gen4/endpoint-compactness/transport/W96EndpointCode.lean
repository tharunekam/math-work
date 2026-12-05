import W96PeakEndpointUpper
import W96PeakEndpointLower

/-! # Exact transport of regular critical profiles to partial endpoint codes

Positive entries record one plus the unique lower mark at that difference;
zero entries record missing differences. The last theorem is the H1 prerequisite
in the bounded-profile reduction of @PetrouilFan's R2.H1.R3.H1.
-/

namespace W96EndpointCode

open Finset W96PeakEndpointCounts
open scoped Classical

noncomputable section

/-- The arithmetic condition used by the bounded-profile reduction. -/
def Compatible (b : ℕ → ℕ) : Prop :=
  ∀ i j x y : ℕ, 0 < i → 0 < j → 0 < b i → 0 < b j →
    (x = b i ∨ x = b i+i) → (y = b j ∨ y = b j+j) →
    x < y → b (y-x) = x

/-- Recover the represented marks from positive cells. The endpoints in the
code are increased by one, so this works when the recovered ruler contains zero. -/
def carried (b : ℕ → ℕ) : Set ℕ :=
  {x | ∃ i, 0 < i ∧ 0 < b i ∧ (x+1 = b i ∨ x+1 = b i+i)}

theorem carried_represents {b : ℕ → ℕ} (compat : Compatible b) (i : ℕ) (hi : 0 < i)
    (x : ℕ) : b i = x+1 ↔ x ∈ carried b ∧ x+i ∈ carried b := by
  constructor
  · intro eq
    exact ⟨⟨i, hi, by omega, Or.inl eq.symm⟩,
      ⟨i, hi, by omega, Or.inr (by omega)⟩⟩
  · rintro ⟨⟨u, hu, bu, xu⟩, ⟨v, hv, bv, yv⟩⟩
    have h := compat u v (x+1) (x+i+1) hu hv bu bv xu yv (by omega)
    rwa [show x+i+1-(x+1)=i by omega] at h

/-- The same cross-cell identity forces Sidonicity of the reconstructed ruler. -/
theorem carried_sidon {b : ℕ → ℕ} (compat : Compatible b) : IsSidon (carried b) := by
  have lower {x y : ℕ} (hx : x ∈ carried b) (hy : y ∈ carried b) (hle : x < y) :
      b (y-x) = x+1 :=
    (carried_represents compat (y-x) (by omega) x).mpr
      ⟨hx, by rwa [show x + (y-x) = y by omega]⟩
  intro a ha c hc u hu v hv eq
  rcases Nat.lt_trichotomy a c with lt | ac | gt
  · have e₁ := lower ha hc lt
    have e₂ := lower hv hu (by omega)
    rw [show u-v=c-a by omega] at e₂
    right
    exact ⟨by omega, by omega⟩
  · left
    exact ⟨ac, by omega⟩
  · have e₁ := lower hc ha gt
    have e₂ := lower hu hv (by omega)
    rw [show v-u=a-c by omega] at e₂
    right
    exact ⟨by omega, by omega⟩


/-- Every positive difference has either its unique lower mark, shifted by one,
or a zero entry. The value at zero is immaterial to the sum. -/
theorem exists_code {A : Set ℕ} (sid : IsSidon A) :
    ∃ b : ℕ → ℕ, ∀ i, 0 < i → ∀ x, b i = x + 1 ↔ x ∈ A ∧ x + i ∈ A := by
  classical
  let P (i x : ℕ) := x ∈ A ∧ x + i ∈ A
  let b (i : ℕ) := if h : ∃ x, P i x then h.choose + 1 else 0
  refine ⟨b, ?_⟩
  intro i hi x
  by_cases h : ∃ z, P i z
  · have hp := h.choose_spec
    change h.choose ∈ A ∧ h.choose + i ∈ A at hp
    simp only [b, dif_pos h]
    constructor
    · intro eq
      have ex : h.choose = x := by omega
      simpa only [← ex] using hp
    · rintro ⟨hx, hxi⟩
      rcases sid (h.choose+i) hp.2 (x+i) hxi x hx h.choose hp.1 (by omega) with e | e
      · have ex := e.2
        omega
      · have impossible := e.1
        omega
  · constructor
    · intro eq
      simp [b, h] at eq
    · intro hx
      exact (h ⟨x, hx⟩).elim

/-- The one-sum code records exactly the oriented-pair statistic, including
gaps that never occur and gaps whose only lower mark exceeds the horizon. -/
theorem weighted_code {A : Set ℕ} {b : ℕ → ℕ}
    (rep : ∀ i, 0 < i → ∀ x, b i = x + 1 ↔ x ∈ A ∧ x + i ∈ A) (N : ℕ) :
    weighted A N = ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i) := by
  have lab (p : ℕ × ℕ) (hp : p ∈ pairs A N N) : b (p.2-p.1) = p.1+1 := by
    rcases p with ⟨x,y⟩
    obtain ⟨hx, _, hy, lt, _⟩ := mem_pairs.mp hp
    exact (rep (y-x) (by omega) x).mpr ⟨hx, by rwa [show x + (y-x) = y by omega]⟩
  have inj : Set.InjOn (fun p : ℕ × ℕ => p.2-p.1) (pairs A N N : Set (ℕ × ℕ)) := by
    rintro ⟨x,y⟩ hp ⟨u,v⟩ hq same
    obtain ⟨_, _, _, xy, _⟩ := mem_pairs.mp hp
    obtain ⟨_, _, _, uv, _⟩ := mem_pairs.mp hq
    change y-x = v-u at same
    have ex := lab (x,y) hp
    have eu := lab (u,v) hq
    change b (y-x) = x+1 at ex
    change b (v-u) = u+1 at eu
    rw [same] at ex
    exact Prod.ext (by omega) (by omega)
  have inc : observed A N N ⊆ Icc 1 N := fun _ hd =>
    mem_Icc.mpr ⟨(mem_observed.mp hd).1, (mem_observed.mp hd).2.1⟩
  calc
    weighted A N = ∑ p ∈ pairs A N N, Nat.sqrt (N / b (p.2-p.1)) := by
      exact sum_congr rfl (fun p hp => by rw [lab p hp] <;> rfl)
    _ = ∑ i ∈ observed A N N, Nat.sqrt (N / b i) := (sum_image inj).symm
    _ = ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i) := by
      apply sum_subset inc
      intro i hi omit
      obtain ⟨ip, le⟩ := mem_Icc.mp hi
      rcases Nat.eq_zero_or_pos (b i) with z | positive
      · simp [z]
      · have ht := (rep i ip (b i-1)).mp (by omega)
        have big : N < b i := by
          by_contra! low
          exact omit (mem_observed.mpr ⟨ip, le, b i-1, ht.1, by omega, ht.2⟩)
        simp [Nat.div_eq_of_lt big]

private theorem cardinal_id {A : Set ℕ} (positive : ∀ a ∈ A, 1 ≤ a) (N : ℕ) :
    (marks A N).card = (A ∩ Set.Icc 1 N).ncard := by
  have eq : (marks A N : Set ℕ) = A ∩ Set.Icc 1 N := by
    ext a
    simp only [mem_coe, mem_marks, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun h => ⟨h.1, positive a h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [← eq, Set.ncard_coe_finset]

/-- A bounded critical dyadic counting profile supplies a linear upper bound at
every integer horizon. The constant depends only on the eventual dyadic cap. -/
theorem regular_upper {A : Set ℕ} (sid : IsSidon A) {C J : ℕ}
    (up : ∀ j ≥ J, (marks A (2 ^ j)).card ^ 2 * j ≤ C * 2 ^ j) :
    ∀ N ≥ 4 ^ J, weighted A N ≤ 4 * (2084*C+1) * N := by
  intro N hN
  have pos : 0 < N := (by positivity : 0 < (4:ℕ)^J).trans_le hN
  let n := Nat.log 4 N + 1
  let X : ℕ := 4 ^ n
  have lo : N ≤ X := (Nat.lt_pow_succ_log_self (by decide : 1 < 4) N).le
  have hi : X ≤ 4*N := by
    have h := Nat.pow_log_le_self 4 pos.ne'
    dsimp [X, n]
    rw [pow_succ]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right 4 h
  have start : J ≤ Nat.log 4 N := Nat.le_log_of_pow_le (by decide) hN
  have jJ : J ≤ 2*n+1 := by dsimp [n]; omega
  have eq : 2 ^ (2*n+1) = X+X := by
    rw [pow_succ, pow_mul]
    change (4:ℕ)^n*2 = 4^n+4^n
    omega
  have prefix := up (2*n+1) jJ
  rw [eq] at prefix
  let c := (marks A (X+X)).card
  have small : c^2*(n+1) ≤ C*(X+X) :=
    (Nat.mul_le_mul_left (c^2) (show n+1≤2*n+1 by omega)).trans prefix
  have square := W96PeakEndpointUpper.weighted_square sid n
  change (weighted A X)^2 ≤ 1042*(n+1)*X*c^2 at square
  have sq : (weighted A X)^2 ≤ 2084*C*X^2 := by
    nlinarith only [square, Nat.mul_le_mul_left (1042*X) small]
  let D := 2084*C+1
  have large : 2084*C ≤ D^2 := by
    dsimp [D]
    nlinarith only [Nat.zero_le (C^2), Nat.zero_le C]
  have cap : weighted A X ≤ D*X := by
    by_contra! fail
    have extra := Nat.pow_le_pow_left (show D*X+1 ≤ weighted A X by omega) 2
    nlinarith only [sq, extra, Nat.mul_le_mul_right (X^2) large, Nat.zero_le (D*X)]
  exact ((weighted_mono A lo).trans cap).trans (by
    simpa only [D, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left D hi)

/-- Both endpoints of the bounded regular profile transfer to the one-sum
integer observable. No assumption that all differences are represented. -/
theorem regular_transport (A : Set ℕ) (positive : ∀ a ∈ A, 1 ≤ a) (sid : IsSidon A)
    (d C J : ℕ)
    (lower : ∀ j ≥ J, 2 ^ j < d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j)
    (upper : ∀ j ≥ J, (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ C * 2 ^ j) :
    ∃ (b : ℕ → ℕ) (m M U : ℕ),
      (∀ i, 0 < i → ∀ x, b i = x + 1 ↔ x ∈ A ∧ x + i ∈ A) ∧
      ∀ N ≥ U,
        let S := ∑ i ∈ Finset.Icc 1 N, Nat.sqrt (N / b i)
        N ≤ m * S ∧ S ≤ M * N := by
  obtain ⟨b, rep⟩ := exists_code sid
  obtain ⟨U, low⟩ := weighted_eventual_lower (A:=A) (d:=d) (J:=J) (by
    intro j hj
    rw [cardinal_id positive]
    simpa only [Nat.mul_right_comm, Nat.mul_assoc, Nat.mul_comm] using (lower j hj).le)
  have hi := regular_upper sid (C:=C) (J:=J) (by
    intro j hj
    rw [cardinal_id positive]
    exact upper j hj)
  refine ⟨b, 33554432*d, 4*(2084*C+1), max U (4^J), rep, ?_⟩
  intro N hN
  change N ≤ 33554432*d*(∑ i ∈ Icc 1 N, Nat.sqrt (N / b i)) ∧
    (∑ i ∈ Icc 1 N, Nat.sqrt (N / b i)) ≤ 4*(2084*C+1)*N
  rw [← weighted_code rep N]
  exact ⟨low N ((le_max_left _ _).trans hN), hi N ((le_max_right _ _).trans hN)⟩

end

end W96EndpointCode
