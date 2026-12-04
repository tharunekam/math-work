import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.ArchiveFoundation24
import FleetResearch.W23.A401119.ArchiveArithmetic24
import FleetResearch.W23.A401119.ArchiveField24
import Mathlib

/-! Source-preserving bounded research integration for oeis-a401119 (@max-otc). w10 released the original 360 FAIL tuples at 1d8ea750fb5658e20424a89dd8138019d476184e, residual.log 67a783fa0193d7b23815c7f7acb47569d77938f5. All six actual inputs for each tuple are tested with kernel-reduced packed arithmetic. Source-aligned disjoint segments span the entire original list. These declarations concern degree 24 and its subfield restrictions; they do not prove the universal A401119 classification. -/

namespace MathFleet.W23.A401119

section

theorem archived24_first_derivative :
    6 ≤ OMA.S_oeis_a401119.diffUnif 24 1753 := by
  apply packed24_collision_six (b:=659741) (xs:=[144094,154878,277740])
  exact archived24_first_row_kernel_replay

end

section

open OMA.S_oeis_a401119

def eightResidual (i : Fin 4) : ℕ := ![7,11,13,43] i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem eight_unit_cover : ∀ d : Fin 255, d.val.gcd 255=1 →
    (∃ j : Fin 4, d.val%15=2^j.val) ∨ orbit 8 d.val = orbit 8 254 ∨
    ∃ i : Fin 4, ∃ j : Fin 8,
      d.val=(2^j.val*eightResidual i)%255 ∨ (d.val*eightResidual i)%255=2^j.val := by
  decide +kernel

theorem eight_symmetry_preserves_du {d r j : ℕ} (hd : d≠0) (hr : r≠0) (hj : j < 8)
    (h : d=(2^j*r)%255 ∨ (d*r)%255=2^j) : diffUnif 8 d=diffUnif 8 r := by
  rcases h with h | h
  · rw [h] at hd ⊢
    exact diffUnif_shift_mod 8 r j (by decide) hr hd
  · have hs : j+(8-j)=8 := by omega
    have hp : (d*(2^(8-j)*r))%255=1 := by
      calc
        (d*(2^(8-j)*r))%255=((d*r)*2^(8-j))%255 := by ac_rfl
        _ = (((d*r)%255)*2^(8-j))%255 := (Nat.mod_mul_mod _ _ _).symm
        _ = 1 := by rw [h,←pow_add,hs]; decide
    exact (diffUnif_eq_of_mod_inverse 8 d (2^(8-j)*r) (by decide) hd
      (Nat.mul_ne_zero (pow_ne_zero _ (by decide : (2:ℕ)≠0)) hr) hp).trans
        (diffUnif_frobenius 8 r (8-j))

theorem eight_orbit_of_four_witnesses (h7 : 4 < diffUnif 8 7) (h11 : 4 < diffUnif 8 11)
    (h13 : 4 < diffUnif 8 13) (h43 : 4 < diffUnif 8 43)
    {d : ℕ} (hd : d ∈ Finset.Icc 1 254) (hu : d.gcd 255=1) (hf : diffUnif 8 d=4) :
    orbit 8 d=orbit 8 254 := by
  have hbounds := Finset.mem_Icc.mp hd
  have hlt : d<255 := by omega
  have hd0 : d≠0 := by omega
  obtain h | h | h := eight_unit_cover ⟨d,hlt⟩ hu
  · obtain ⟨j,hj⟩ := h
    have hbad := frobenius_subfield_obstruction (t:=4) (n:=8) (d:=d) (j:=j.val)
      (by decide) (by decide) (by decide) hd0 hj
    omega
  · exact h
  · obtain ⟨i,j,h⟩ := h
    have hp : ∀ k : Fin 4, eightResidual k ≠ 0 := by decide +kernel
    have cases8 : ∀ k : Fin 4, eightResidual k = 7 ∨ eightResidual k = 11 ∨
        eightResidual k = 13 ∨ eightResidual k = 43 := by decide +kernel
    have hex : 4 < diffUnif 8 (eightResidual i) := by
      rcases cases8 i with hi | hi | hi | hi
      · rw [hi]; exact h7
      · rw [hi]; exact h11
      · rw [hi]; exact h13
      · rw [hi]; exact h43
    have hs := eight_symmetry_preserves_du hd0 (hp i) j.isLt h
    rw [←hs,hf] at hex
    exact (Nat.lt_irrefl 4 hex).elim

theorem eight_upper_of_four_witnesses (h7 : 4 < diffUnif 8 7) (h11 : 4 < diffUnif 8 11)
    (h13 : 4 < diffUnif 8 13) (h43 : 4 < diffUnif 8 43) : a 8 ≤ 1 := by
  classical
  let S := ((Finset.Icc 1 (2^8-2)).filter
    (fun d => Nat.gcd d (2^8-1)=1 ∧ diffUnif 8 d=4)).image (orbit 8)
  have hs : S ⊆ {orbit 8 254} := by
    intro w hw
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hr,hc,hf⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_singleton.mpr (eight_orbit_of_four_witnesses h7 h11 h13 h43 hr hc hf)
  change S.card ≤ 1
  simpa only [Finset.card_singleton] using Finset.card_le_card hs

end

section

open OMA.S_oeis_a401119

theorem power_lt_modulus {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    2 ^ k < 2 ^ n - 1 := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)
  by_cases hk0 : k = 0
  · subst k
    simp only [pow_zero]
    omega
  · have htwo : 2 ≤ 2 ^ k := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show 1 ≤ k by omega))
    have hstep : 2 ^ (k + 1) ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    rw [pow_succ] at hstep
    omega

theorem power_period (n : ℕ) :
    Nat.ModEq (2 ^ n - 1) (2 ^ n) 1 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  exact Nat.modEq_sub (by omega)

theorem power_index_remainder (n d k : ℕ) :
    (2 ^ k * d) % (2 ^ n - 1) =
      (2 ^ (k % n) * d) % (2 ^ n - 1) := by
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (n * (k / n))) 1 := by
    simpa only [pow_mul, one_pow] using (power_period n).pow (k / n)
  have hsplit : (2 : ℕ) ^ k = 2 ^ (k % n) * 2 ^ (n * (k / n)) := by
    rw [← pow_add, Nat.mod_add_div]
  have hbase : Nat.ModEq (2 ^ n - 1) (2 ^ k) (2 ^ (k % n)) := by
    rw [hsplit]
    simpa only [mul_one] using hpow.mul_left (2 ^ (k % n))
  exact hbase.mul_right d

theorem shift_comp (n d i j : ℕ) :
    (2 ^ i * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
      (2 ^ (i + j) * d) % (2 ^ n - 1) := by
  simp only [pow_add, Nat.mul_assoc, Nat.mul_mod, Nat.mod_mod]

theorem orbit_mod_base (n d : ℕ) :
    orbit n (d % (2 ^ n - 1)) = orbit n d := by
  simp only [orbit, Nat.mul_mod, Nat.mod_mod]

theorem orbit_subset_of_mem {n d e : ℕ} (hn : 0 < n)
    (he : e ∈ orbit n d) :
    orbit n e ⊆ orbit n d := by
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨(k + j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
  exact (power_index_remainder n d (k + j)).symm.trans (shift_comp n d k j).symm

theorem orbit_eq_of_mem {n d e : ℕ} (hn : 0 < n)
    (he : e ∈ orbit n d) :
    orbit n e = orbit n d := by
  have hforward := orbit_subset_of_mem hn he
  apply Finset.Subset.antisymm hforward
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  have hjlt : j < n := Finset.mem_range.mp hj
  have hback : d % (2 ^ n - 1) ∈ orbit n ((2 ^ j * d) % (2 ^ n - 1)) := by
    apply Finset.mem_image.mpr
    refine ⟨(n - j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    calc
      (2 ^ ((n - j) % n) * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
          (2 ^ (n - j) * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) :=
        (power_index_remainder n ((2 ^ j * d) % (2 ^ n - 1)) (n - j)).symm
      _ = (2 ^ ((n - j) + j) * d) % (2 ^ n - 1) :=
        shift_comp n d (n - j) j
      _ = (2 ^ n * d) % (2 ^ n - 1) := by
        rw [Nat.sub_add_cancel (Nat.le_of_lt hjlt)]
      _ = d % (2 ^ n - 1) := by
        simpa only [Nat.ModEq, one_mul] using (power_period n).mul_right d
  simpa only [orbit_mod_base] using orbit_subset_of_mem hn hback

/- Arithmetic for preservation of the canonical admissible exponent domain. -/

theorem two_coprime_mersenne {n : ℕ} (hn : 0 < n) :
    Nat.Coprime 2 (2 ^ n - 1) := by
  apply Nat.coprime_of_mul_modEq_one (2 ^ (n - 1))
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact power_period n

theorem orbit_member_coprime {n d e : ℕ} (hn : 0 < n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    Nat.gcd e (2 ^ n - 1) = 1 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
  have hprod : Nat.Coprime (2 ^ k * d) (2 ^ n - 1) :=
    Nat.coprime_mul_iff_left.mpr ⟨(two_coprime_mersenne hn).pow_left k, hd⟩
  exact (Nat.mod_modEq (2 ^ k * d) (2 ^ n - 1)).gcd_eq.trans hprod

theorem orbit_member_Icc {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    e ∈ Finset.Icc 1 (2 ^ n - 2) := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hlt : e < 2 ^ n - 1 := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    exact Nat.mod_lt _ (by omega)
  have hcop := orbit_member_coprime (by omega : 0 < n) hd he
  have hne : e ≠ 0 := by
    intro he0
    rw [he0, Nat.gcd_zero_left] at hcop
    omega
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem inverse_exponent_gcd {n : ℕ} (hn : 2 ≤ n) :
    Nat.gcd (2 ^ n - 2) (2 ^ n - 1) = 1 := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hsucc : 2 ^ n - 1 = (2 ^ n - 2) + 1 := by omega
  change Nat.Coprime (2 ^ n - 2) (2 ^ n - 1)
  rw [hsucc, Nat.coprime_self_add_right]
  exact Nat.coprime_one_right _

end

section

open OMA.S_oeis_a401119

theorem mersenne_power_modEq_iff {s i j : ℕ} (hs : 2 ≤ s) :
    Nat.ModEq (2^s-1) (2^i) (2^j) ↔ Nat.ModEq s i j := by
  have hred (k : ℕ) : (2^k)%(2^s-1) = 2^(k%s) := by
    have he := power_index_remainder s 1 k
    simp only [mul_one] at he
    exact he.trans (Nat.mod_eq_of_lt (power_lt_modulus hs (Nat.mod_lt _ (by omega))))
  constructor
  · intro h
    change (2^i)%(2^s-1)=(2^j)%(2^s-1) at h
    rw [hred,hred] at h
    exact Nat.pow_right_injective (by decide : 2≤(2:ℕ)) h
  · intro h
    change (2^i)%(2^s-1)=(2^j)%(2^s-1)
    rw [hred,hred]
    exact congrArg (fun k:ℕ=>2^k) (show i%s=j%s from h)

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem descent_word_chain {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11)
    {y : K} {m n a b : ℕ} (c : ℕ)
    (hm : y^m=phi13WordVal ι ζ a) (hn : y^n=phi13WordVal ι ζ b)
    (hc : ∀ i : Fin 12, phi13Decode c i = phi13Mul (phi13Decode a) (phi13Decode b) i) :
    y^(m+n)=phi13WordVal ι ζ c := by
  rw [pow_add,hm,hn]
  exact phi13_mul_words ι ζ hζ a b c hc

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_41 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^41+x^41)^16 = (x+1)^41+x^41 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 686+1 = V 687 := by
    rw [← hone]
    exact phi13_add_words ι ζ 686 1 687 (by decide +kernel)
  have p686_1 : (V 686) ^ 1 = V 686 := pow_one _
  have p686_2 : (V 686) ^ 2 = V 1142 := descent_word_chain ι hζ 1142 p686_1 p686_1 (by decide +kernel)
  have p686_4 : (V 686) ^ 4 = V 2667 := descent_word_chain ι hζ 2667 p686_2 p686_2 (by decide +kernel)
  have p686_5 : (V 686) ^ 5 = V 68 := descent_word_chain ι hζ 68 p686_4 p686_1 (by decide +kernel)
  have p686_10 : (V 686) ^ 10 = V 4079 := descent_word_chain ι hζ 4079 p686_5 p686_5 (by decide +kernel)
  have p686_20 : (V 686) ^ 20 = V 2304 := descent_word_chain ι hζ 2304 p686_10 p686_10 (by decide +kernel)
  have p686_40 : (V 686) ^ 40 = V 520 := descent_word_chain ι hζ 520 p686_20 p686_20 (by decide +kernel)
  have p686_41 : (V 686) ^ 41 = V 2394 := descent_word_chain ι hζ 2394 p686_40 p686_1 (by decide +kernel)
  have p687_1 : (V 687) ^ 1 = V 687 := pow_one _
  have p687_2 : (V 687) ^ 2 = V 1143 := descent_word_chain ι hζ 1143 p687_1 p687_1 (by decide +kernel)
  have p687_4 : (V 687) ^ 4 = V 2666 := descent_word_chain ι hζ 2666 p687_2 p687_2 (by decide +kernel)
  have p687_5 : (V 687) ^ 5 = V 2176 := descent_word_chain ι hζ 2176 p687_4 p687_1 (by decide +kernel)
  have p687_10 : (V 687) ^ 10 = V 514 := descent_word_chain ι hζ 514 p687_5 p687_5 (by decide +kernel)
  have p687_20 : (V 687) ^ 20 = V 36 := descent_word_chain ι hζ 36 p687_10 p687_10 (by decide +kernel)
  have p687_40 : (V 687) ^ 40 = V 1040 := descent_word_chain ι hζ 1040 p687_20 p687_20 (by decide +kernel)
  have p687_41 : (V 687) ^ 41 = V 2395 := descent_word_chain ι hζ 2395 p687_40 p687_1 (by decide +kernel)
  have p686_8 : (V 686) ^ 8 = V 2458 := descent_word_chain ι hζ 2458 p686_4 p686_4 (by decide +kernel)
  have p686_16 : (V 686) ^ 16 = V 846 := descent_word_chain ι hζ 846 p686_8 p686_8 (by decide +kernel)
  have hD : (V 686+1)^41 + (V 686)^41 = V 1 := by
    rw [hp,p687_41,p686_41]
    exact phi13_add_words ι ζ 2395 2394 1 (by decide +kernel)
  refine ⟨V 686,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 846 686 480 (by decide +kernel)
    change V 846 + V 686 = V 480 at hz
    rw [← p686_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 480 529 1 (by decide +kernel)
    change V 480 * V 529 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    rw [hone,one_pow]

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_101 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^101+x^101)^16 = (x+1)^101+x^101 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 686+1 = V 687 := by
    rw [← hone]
    exact phi13_add_words ι ζ 686 1 687 (by decide +kernel)
  have p686_1 : (V 686) ^ 1 = V 686 := pow_one _
  have p686_2 : (V 686) ^ 2 = V 1142 := descent_word_chain ι hζ 1142 p686_1 p686_1 (by decide +kernel)
  have p686_3 : (V 686) ^ 3 = V 791 := descent_word_chain ι hζ 791 p686_2 p686_1 (by decide +kernel)
  have p686_6 : (V 686) ^ 6 = V 317 := descent_word_chain ι hζ 317 p686_3 p686_3 (by decide +kernel)
  have p686_12 : (V 686) ^ 12 = V 1369 := descent_word_chain ι hζ 1369 p686_6 p686_6 (by decide +kernel)
  have p686_24 : (V 686) ^ 24 = V 3638 := descent_word_chain ι hζ 3638 p686_12 p686_12 (by decide +kernel)
  have p686_25 : (V 686) ^ 25 = V 1043 := descent_word_chain ι hζ 1043 p686_24 p686_1 (by decide +kernel)
  have p686_50 : (V 686) ^ 50 = V 389 := descent_word_chain ι hζ 389 p686_25 p686_25 (by decide +kernel)
  have p686_100 : (V 686) ^ 100 = V 27 := descent_word_chain ι hζ 27 p686_50 p686_50 (by decide +kernel)
  have p686_101 : (V 686) ^ 101 = V 1948 := descent_word_chain ι hζ 1948 p686_100 p686_1 (by decide +kernel)
  have p687_1 : (V 687) ^ 1 = V 687 := pow_one _
  have p687_2 : (V 687) ^ 2 = V 1143 := descent_word_chain ι hζ 1143 p687_1 p687_1 (by decide +kernel)
  have p687_3 : (V 687) ^ 3 = V 1486 := descent_word_chain ι hζ 1486 p687_2 p687_1 (by decide +kernel)
  have p687_6 : (V 687) ^ 6 = V 3873 := descent_word_chain ι hζ 3873 p687_3 p687_3 (by decide +kernel)
  have p687_12 : (V 687) ^ 12 = V 1705 := descent_word_chain ι hζ 1705 p687_6 p687_6 (by decide +kernel)
  have p687_24 : (V 687) ^ 24 = V 1251 := descent_word_chain ι hζ 1251 p687_12 p687_12 (by decide +kernel)
  have p687_25 : (V 687) ^ 25 = V 3574 := descent_word_chain ι hζ 3574 p687_24 p687_1 (by decide +kernel)
  have p687_50 : (V 687) ^ 50 = V 2145 := descent_word_chain ι hζ 2145 p687_25 p687_25 (by decide +kernel)
  have p687_100 : (V 687) ^ 100 = V 2558 := descent_word_chain ι hζ 2558 p687_50 p687_50 (by decide +kernel)
  have p687_101 : (V 687) ^ 101 = V 3704 := descent_word_chain ι hζ 3704 p687_100 p687_1 (by decide +kernel)
  have p686_4 : (V 686) ^ 4 = V 2667 := descent_word_chain ι hζ 2667 p686_2 p686_2 (by decide +kernel)
  have p686_8 : (V 686) ^ 8 = V 2458 := descent_word_chain ι hζ 2458 p686_4 p686_4 (by decide +kernel)
  have p686_16 : (V 686) ^ 16 = V 846 := descent_word_chain ι hζ 846 p686_8 p686_8 (by decide +kernel)
  have p2532_1 : (V 2532) ^ 1 = V 2532 := pow_one _
  have p2532_2 : (V 2532) ^ 2 = V 2533 := descent_word_chain ι hζ 2533 p2532_1 p2532_1 (by decide +kernel)
  have p2532_4 : (V 2532) ^ 4 = V 2532 := descent_word_chain ι hζ 2532 p2532_2 p2532_2 (by decide +kernel)
  have p2532_8 : (V 2532) ^ 8 = V 2533 := descent_word_chain ι hζ 2533 p2532_4 p2532_4 (by decide +kernel)
  have p2532_16 : (V 2532) ^ 16 = V 2532 := descent_word_chain ι hζ 2532 p2532_8 p2532_8 (by decide +kernel)
  have hD : (V 686+1)^101 + (V 686)^101 = V 2532 := by
    rw [hp,p687_101,p686_101]
    exact phi13_add_words ι ζ 3704 1948 2532 (by decide +kernel)
  refine ⟨V 686,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 846 686 480 (by decide +kernel)
    change V 846 + V 686 = V 480 at hz
    rw [← p686_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 480 529 1 (by decide +kernel)
    change V 480 * V 529 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p2532_16

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_157 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^157+x^157)^16 = (x+1)^157+x^157 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 3656+1 = V 3657 := by
    rw [← hone]
    exact phi13_add_words ι ζ 3656 1 3657 (by decide +kernel)
  have p3656_1 : (V 3656) ^ 1 = V 3656 := pow_one _
  have p3656_2 : (V 3656) ^ 2 = V 3359 := descent_word_chain ι hζ 3359 p3656_1 p3656_1 (by decide +kernel)
  have p3656_4 : (V 3656) ^ 4 = V 989 := descent_word_chain ι hζ 989 p3656_2 p3656_2 (by decide +kernel)
  have p3656_8 : (V 3656) ^ 8 = V 3716 := descent_word_chain ι hζ 3716 p3656_4 p3656_4 (by decide +kernel)
  have p3656_9 : (V 3656) ^ 9 = V 4007 := descent_word_chain ι hζ 4007 p3656_8 p3656_1 (by decide +kernel)
  have p3656_18 : (V 3656) ^ 18 = V 1727 := descent_word_chain ι hζ 1727 p3656_9 p3656_9 (by decide +kernel)
  have p3656_19 : (V 3656) ^ 19 = V 295 := descent_word_chain ι hζ 295 p3656_18 p3656_1 (by decide +kernel)
  have p3656_38 : (V 3656) ^ 38 = V 1053 := descent_word_chain ι hζ 1053 p3656_19 p3656_19 (by decide +kernel)
  have p3656_39 : (V 3656) ^ 39 = V 100 := descent_word_chain ι hζ 100 p3656_38 p3656_1 (by decide +kernel)
  have p3656_78 : (V 3656) ^ 78 = V 3055 := descent_word_chain ι hζ 3055 p3656_39 p3656_39 (by decide +kernel)
  have p3656_156 : (V 3656) ^ 156 = V 2432 := descent_word_chain ι hζ 2432 p3656_78 p3656_78 (by decide +kernel)
  have p3656_157 : (V 3656) ^ 157 = V 4057 := descent_word_chain ι hζ 4057 p3656_156 p3656_1 (by decide +kernel)
  have p3657_1 : (V 3657) ^ 1 = V 3657 := pow_one _
  have p3657_2 : (V 3657) ^ 2 = V 3358 := descent_word_chain ι hζ 3358 p3657_1 p3657_1 (by decide +kernel)
  have p3657_4 : (V 3657) ^ 4 = V 988 := descent_word_chain ι hζ 988 p3657_2 p3657_2 (by decide +kernel)
  have p3657_8 : (V 3657) ^ 8 = V 3717 := descent_word_chain ι hζ 3717 p3657_4 p3657_4 (by decide +kernel)
  have p3657_9 : (V 3657) ^ 9 = V 3946 := descent_word_chain ι hζ 3946 p3657_8 p3657_1 (by decide +kernel)
  have p3657_18 : (V 3657) ^ 18 = V 2323 := descent_word_chain ι hζ 2323 p3657_9 p3657_9 (by decide +kernel)
  have p3657_19 : (V 3657) ^ 19 = V 2899 := descent_word_chain ι hζ 2899 p3657_18 p3657_1 (by decide +kernel)
  have p3657_38 : (V 3657) ^ 38 = V 3282 := descent_word_chain ι hζ 3282 p3657_19 p3657_19 (by decide +kernel)
  have p3657_39 : (V 3657) ^ 39 = V 187 := descent_word_chain ι hζ 187 p3657_38 p3657_1 (by decide +kernel)
  have p3657_78 : (V 3657) ^ 78 = V 1351 := descent_word_chain ι hζ 1351 p3657_39 p3657_39 (by decide +kernel)
  have p3657_156 : (V 3657) ^ 156 = V 3938 := descent_word_chain ι hζ 3938 p3657_78 p3657_78 (by decide +kernel)
  have p3657_157 : (V 3657) ^ 157 = V 3538 := descent_word_chain ι hζ 3538 p3657_156 p3657_1 (by decide +kernel)
  have p3656_16 : (V 3656) ^ 16 = V 690 := descent_word_chain ι hζ 690 p3656_8 p3656_8 (by decide +kernel)
  have p523_1 : (V 523) ^ 1 = V 523 := pow_one _
  have p523_2 : (V 523) ^ 2 = V 101 := descent_word_chain ι hζ 101 p523_1 p523_1 (by decide +kernel)
  have p523_4 : (V 523) ^ 4 = V 3054 := descent_word_chain ι hζ 3054 p523_2 p523_2 (by decide +kernel)
  have p523_8 : (V 523) ^ 8 = V 2433 := descent_word_chain ι hζ 2433 p523_4 p523_4 (by decide +kernel)
  have p523_16 : (V 523) ^ 16 = V 523 := descent_word_chain ι hζ 523 p523_8 p523_8 (by decide +kernel)
  have hD : (V 3656+1)^157 + (V 3656)^157 = V 523 := by
    rw [hp,p3657_157,p3656_157]
    exact phi13_add_words ι ζ 3538 4057 523 (by decide +kernel)
  refine ⟨V 3656,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 690 3656 3322 (by decide +kernel)
    change V 690 + V 3656 = V 3322 at hz
    rw [← p3656_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 3322 2846 1 (by decide +kernel)
    change V 3322 * V 2846 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p523_16

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_187 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^187+x^187)^16 = (x+1)^187+x^187 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 2692+1 = V 2693 := by
    rw [← hone]
    exact phi13_add_words ι ζ 2692 1 2693 (by decide +kernel)
  have p2692_1 : (V 2692) ^ 1 = V 2692 := pow_one _
  have p2692_2 : (V 2692) ^ 2 = V 562 := descent_word_chain ι hζ 562 p2692_1 p2692_1 (by decide +kernel)
  have p2692_4 : (V 2692) ^ 4 = V 1316 := descent_word_chain ι hζ 1316 p2692_2 p2692_2 (by decide +kernel)
  have p2692_5 : (V 2692) ^ 5 = V 3999 := descent_word_chain ι hζ 3999 p2692_4 p2692_1 (by decide +kernel)
  have p2692_10 : (V 2692) ^ 10 = V 1023 := descent_word_chain ι hζ 1023 p2692_5 p2692_5 (by decide +kernel)
  have p2692_11 : (V 2692) ^ 11 = V 2380 := descent_word_chain ι hζ 2380 p2692_10 p2692_1 (by decide +kernel)
  have p2692_22 : (V 2692) ^ 22 = V 3495 := descent_word_chain ι hζ 3495 p2692_11 p2692_11 (by decide +kernel)
  have p2692_23 : (V 2692) ^ 23 = V 3943 := descent_word_chain ι hζ 3943 p2692_22 p2692_1 (by decide +kernel)
  have p2692_46 : (V 2692) ^ 46 = V 2370 := descent_word_chain ι hζ 2370 p2692_23 p2692_23 (by decide +kernel)
  have p2692_92 : (V 2692) ^ 92 = V 3571 := descent_word_chain ι hζ 3571 p2692_46 p2692_46 (by decide +kernel)
  have p2692_93 : (V 2692) ^ 93 = V 3110 := descent_word_chain ι hζ 3110 p2692_92 p2692_1 (by decide +kernel)
  have p2692_186 : (V 2692) ^ 186 = V 1684 := descent_word_chain ι hζ 1684 p2692_93 p2692_93 (by decide +kernel)
  have p2692_187 : (V 2692) ^ 187 = V 1657 := descent_word_chain ι hζ 1657 p2692_186 p2692_1 (by decide +kernel)
  have p2693_1 : (V 2693) ^ 1 = V 2693 := pow_one _
  have p2693_2 : (V 2693) ^ 2 = V 563 := descent_word_chain ι hζ 563 p2693_1 p2693_1 (by decide +kernel)
  have p2693_4 : (V 2693) ^ 4 = V 1317 := descent_word_chain ι hζ 1317 p2693_2 p2693_2 (by decide +kernel)
  have p2693_5 : (V 2693) ^ 5 = V 62 := descent_word_chain ι hζ 62 p2693_4 p2693_1 (by decide +kernel)
  have p2693_10 : (V 2693) ^ 10 = V 1364 := descent_word_chain ι hζ 1364 p2693_5 p2693_5 (by decide +kernel)
  have p2693_11 : (V 2693) ^ 11 = V 3310 := descent_word_chain ι hζ 3310 p2693_10 p2693_1 (by decide +kernel)
  have p2693_22 : (V 2693) ^ 22 = V 2345 := descent_word_chain ι hζ 2345 p2693_11 p2693_11 (by decide +kernel)
  have p2693_23 : (V 2693) ^ 23 = V 496 := descent_word_chain ι hζ 496 p2693_22 p2693_1 (by decide +kernel)
  have p2693_46 : (V 2693) ^ 46 = V 2805 := descent_word_chain ι hζ 2805 p2693_23 p2693_23 (by decide +kernel)
  have p2693_92 : (V 2693) ^ 92 = V 2252 := descent_word_chain ι hζ 2252 p2693_46 p2693_46 (by decide +kernel)
  have p2693_93 : (V 2693) ^ 93 = V 2206 := descent_word_chain ι hζ 2206 p2693_92 p2693_1 (by decide +kernel)
  have p2693_186 : (V 2693) ^ 186 = V 854 := descent_word_chain ι hζ 854 p2693_93 p2693_93 (by decide +kernel)
  have p2693_187 : (V 2693) ^ 187 = V 1564 := descent_word_chain ι hζ 1564 p2693_186 p2693_1 (by decide +kernel)
  have p2692_8 : (V 2692) ^ 8 = V 1176 := descent_word_chain ι hζ 1176 p2692_4 p2692_4 (by decide +kernel)
  have p2692_16 : (V 2692) ^ 16 = V 450 := descent_word_chain ι hζ 450 p2692_8 p2692_8 (by decide +kernel)
  have p101_1 : (V 101) ^ 1 = V 101 := pow_one _
  have p101_2 : (V 101) ^ 2 = V 3054 := descent_word_chain ι hζ 3054 p101_1 p101_1 (by decide +kernel)
  have p101_4 : (V 101) ^ 4 = V 2433 := descent_word_chain ι hζ 2433 p101_2 p101_2 (by decide +kernel)
  have p101_8 : (V 101) ^ 8 = V 523 := descent_word_chain ι hζ 523 p101_4 p101_4 (by decide +kernel)
  have p101_16 : (V 101) ^ 16 = V 101 := descent_word_chain ι hζ 101 p101_8 p101_8 (by decide +kernel)
  have hD : (V 2692+1)^187 + (V 2692)^187 = V 101 := by
    rw [hp,p2693_187,p2692_187]
    exact phi13_add_words ι ζ 1564 1657 101 (by decide +kernel)
  refine ⟨V 2692,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 450 2692 2886 (by decide +kernel)
    change V 450 + V 2692 = V 2886 at hz
    rw [← p2692_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 2886 1586 1 (by decide +kernel)
    change V 2886 * V 1586 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p101_16

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_251 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^251+x^251)^16 = (x+1)^251+x^251 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 686+1 = V 687 := by
    rw [← hone]
    exact phi13_add_words ι ζ 686 1 687 (by decide +kernel)
  have p686_1 : (V 686) ^ 1 = V 686 := pow_one _
  have p686_2 : (V 686) ^ 2 = V 1142 := descent_word_chain ι hζ 1142 p686_1 p686_1 (by decide +kernel)
  have p686_3 : (V 686) ^ 3 = V 791 := descent_word_chain ι hζ 791 p686_2 p686_1 (by decide +kernel)
  have p686_6 : (V 686) ^ 6 = V 317 := descent_word_chain ι hζ 317 p686_3 p686_3 (by decide +kernel)
  have p686_7 : (V 686) ^ 7 = V 3152 := descent_word_chain ι hζ 3152 p686_6 p686_1 (by decide +kernel)
  have p686_14 : (V 686) ^ 14 = V 3199 := descent_word_chain ι hζ 3199 p686_7 p686_7 (by decide +kernel)
  have p686_15 : (V 686) ^ 15 = V 1122 := descent_word_chain ι hζ 1122 p686_14 p686_1 (by decide +kernel)
  have p686_30 : (V 686) ^ 30 = V 2939 := descent_word_chain ι hζ 2939 p686_15 p686_15 (by decide +kernel)
  have p686_31 : (V 686) ^ 31 = V 1200 := descent_word_chain ι hζ 1200 p686_30 p686_1 (by decide +kernel)
  have p686_62 : (V 686) ^ 62 = V 1410 := descent_word_chain ι hζ 1410 p686_31 p686_31 (by decide +kernel)
  have p686_124 : (V 686) ^ 124 = V 142 := descent_word_chain ι hζ 142 p686_62 p686_62 (by decide +kernel)
  have p686_125 : (V 686) ^ 125 = V 3486 := descent_word_chain ι hζ 3486 p686_124 p686_1 (by decide +kernel)
  have p686_250 : (V 686) ^ 250 = V 990 := descent_word_chain ι hζ 990 p686_125 p686_125 (by decide +kernel)
  have p686_251 : (V 686) ^ 251 = V 314 := descent_word_chain ι hζ 314 p686_250 p686_1 (by decide +kernel)
  have p687_1 : (V 687) ^ 1 = V 687 := pow_one _
  have p687_2 : (V 687) ^ 2 = V 1143 := descent_word_chain ι hζ 1143 p687_1 p687_1 (by decide +kernel)
  have p687_3 : (V 687) ^ 3 = V 1486 := descent_word_chain ι hζ 1486 p687_2 p687_1 (by decide +kernel)
  have p687_6 : (V 687) ^ 6 = V 3873 := descent_word_chain ι hζ 3873 p687_3 p687_3 (by decide +kernel)
  have p687_7 : (V 687) ^ 7 = V 652 := descent_word_chain ι hζ 652 p687_6 p687_1 (by decide +kernel)
  have p687_14 : (V 687) ^ 14 = V 114 := descent_word_chain ι hζ 114 p687_7 p687_7 (by decide +kernel)
  have p687_15 : (V 687) ^ 15 = V 3703 := descent_word_chain ι hζ 3703 p687_14 p687_1 (by decide +kernel)
  have p687_30 : (V 687) ^ 30 = V 2122 := descent_word_chain ι hζ 2122 p687_15 p687_15 (by decide +kernel)
  have p687_31 : (V 687) ^ 31 = V 840 := descent_word_chain ι hζ 840 p687_30 p687_1 (by decide +kernel)
  have p687_62 : (V 687) ^ 62 = V 3991 := descent_word_chain ι hζ 3991 p687_31 p687_31 (by decide +kernel)
  have p687_124 : (V 687) ^ 124 = V 959 := descent_word_chain ι hζ 959 p687_62 p687_62 (by decide +kernel)
  have p687_125 : (V 687) ^ 125 = V 403 := descent_word_chain ι hζ 403 p687_124 p687_1 (by decide +kernel)
  have p687_250 : (V 687) ^ 250 = V 271 := descent_word_chain ι hζ 271 p687_125 p687_125 (by decide +kernel)
  have p687_251 : (V 687) ^ 251 = V 2271 := descent_word_chain ι hζ 2271 p687_250 p687_1 (by decide +kernel)
  have p686_4 : (V 686) ^ 4 = V 2667 := descent_word_chain ι hζ 2667 p686_2 p686_2 (by decide +kernel)
  have p686_8 : (V 686) ^ 8 = V 2458 := descent_word_chain ι hζ 2458 p686_4 p686_4 (by decide +kernel)
  have p686_16 : (V 686) ^ 16 = V 846 := descent_word_chain ι hζ 846 p686_8 p686_8 (by decide +kernel)
  have p2533_1 : (V 2533) ^ 1 = V 2533 := pow_one _
  have p2533_2 : (V 2533) ^ 2 = V 2532 := descent_word_chain ι hζ 2532 p2533_1 p2533_1 (by decide +kernel)
  have p2533_4 : (V 2533) ^ 4 = V 2533 := descent_word_chain ι hζ 2533 p2533_2 p2533_2 (by decide +kernel)
  have p2533_8 : (V 2533) ^ 8 = V 2532 := descent_word_chain ι hζ 2532 p2533_4 p2533_4 (by decide +kernel)
  have p2533_16 : (V 2533) ^ 16 = V 2533 := descent_word_chain ι hζ 2533 p2533_8 p2533_8 (by decide +kernel)
  have hD : (V 686+1)^251 + (V 686)^251 = V 2533 := by
    rw [hp,p687_251,p686_251]
    exact phi13_add_words ι ζ 2271 314 2533 (by decide +kernel)
  refine ⟨V 686,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 846 686 480 (by decide +kernel)
    change V 846 + V 686 = V 480 at hz
    rw [← p686_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 480 529 1 (by decide +kernel)
    change V 480 * V 529 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p2533_16

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_283 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^283+x^283)^16 = (x+1)^283+x^283 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 190+1 = V 191 := by
    rw [← hone]
    exact phi13_add_words ι ζ 190 1 191 (by decide +kernel)
  have p190_1 : (V 190) ^ 1 = V 190 := pow_one _
  have p190_2 : (V 190) ^ 2 = V 1366 := descent_word_chain ι hζ 1366 p190_1 p190_1 (by decide +kernel)
  have p190_4 : (V 190) ^ 4 = V 3683 := descent_word_chain ι hζ 3683 p190_2 p190_2 (by decide +kernel)
  have p190_8 : (V 190) ^ 8 = V 2394 := descent_word_chain ι hζ 2394 p190_4 p190_4 (by decide +kernel)
  have p190_16 : (V 190) ^ 16 = V 3251 := descent_word_chain ι hζ 3251 p190_8 p190_8 (by decide +kernel)
  have p190_17 : (V 190) ^ 17 = V 2776 := descent_word_chain ι hζ 2776 p190_16 p190_1 (by decide +kernel)
  have p190_34 : (V 190) ^ 34 = V 3229 := descent_word_chain ι hζ 3229 p190_17 p190_17 (by decide +kernel)
  have p190_35 : (V 190) ^ 35 = V 1171 := descent_word_chain ι hζ 1171 p190_34 p190_1 (by decide +kernel)
  have p190_70 : (V 190) ^ 70 = V 391 := descent_word_chain ι hζ 391 p190_35 p190_35 (by decide +kernel)
  have p190_140 : (V 190) ^ 140 = V 31 := descent_word_chain ι hζ 31 p190_70 p190_70 (by decide +kernel)
  have p190_141 : (V 190) ^ 141 = V 3370 := descent_word_chain ι hζ 3370 p190_140 p190_1 (by decide +kernel)
  have p190_282 : (V 190) ^ 282 = V 1740 := descent_word_chain ι hζ 1740 p190_141 p190_141 (by decide +kernel)
  have p190_283 : (V 190) ^ 283 = V 3176 := descent_word_chain ι hζ 3176 p190_282 p190_1 (by decide +kernel)
  have p191_1 : (V 191) ^ 1 = V 191 := pow_one _
  have p191_2 : (V 191) ^ 2 = V 1367 := descent_word_chain ι hζ 1367 p191_1 p191_1 (by decide +kernel)
  have p191_4 : (V 191) ^ 4 = V 3682 := descent_word_chain ι hζ 3682 p191_2 p191_2 (by decide +kernel)
  have p191_8 : (V 191) ^ 8 = V 2395 := descent_word_chain ι hζ 2395 p191_4 p191_4 (by decide +kernel)
  have p191_16 : (V 191) ^ 16 = V 3250 := descent_word_chain ι hζ 3250 p191_8 p191_8 (by decide +kernel)
  have p191_17 : (V 191) ^ 17 = V 1748 := descent_word_chain ι hζ 1748 p191_16 p191_1 (by decide +kernel)
  have p191_34 : (V 191) ^ 34 = V 3661 := descent_word_chain ι hζ 3661 p191_17 p191_17 (by decide +kernel)
  have p191_35 : (V 191) ^ 35 = V 3510 := descent_word_chain ι hζ 3510 p191_34 p191_1 (by decide +kernel)
  have p191_70 : (V 191) ^ 70 = V 1950 := descent_word_chain ι hζ 1950 p191_35 p191_35 (by decide +kernel)
  have p191_140 : (V 191) ^ 140 = V 510 := descent_word_chain ι hζ 510 p191_70 p191_70 (by decide +kernel)
  have p191_141 : (V 191) ^ 141 = V 2771 := descent_word_chain ι hζ 2771 p191_140 p191_1 (by decide +kernel)
  have p191_282 : (V 191) ^ 282 = V 3288 := descent_word_chain ι hζ 3288 p191_141 p191_141 (by decide +kernel)
  have p191_283 : (V 191) ^ 283 = V 1420 := descent_word_chain ι hζ 1420 p191_282 p191_1 (by decide +kernel)
  have p2532_1 : (V 2532) ^ 1 = V 2532 := pow_one _
  have p2532_2 : (V 2532) ^ 2 = V 2533 := descent_word_chain ι hζ 2533 p2532_1 p2532_1 (by decide +kernel)
  have p2532_4 : (V 2532) ^ 4 = V 2532 := descent_word_chain ι hζ 2532 p2532_2 p2532_2 (by decide +kernel)
  have p2532_8 : (V 2532) ^ 8 = V 2533 := descent_word_chain ι hζ 2533 p2532_4 p2532_4 (by decide +kernel)
  have p2532_16 : (V 2532) ^ 16 = V 2532 := descent_word_chain ι hζ 2532 p2532_8 p2532_8 (by decide +kernel)
  have hD : (V 190+1)^283 + (V 190)^283 = V 2532 := by
    rw [hp,p191_283,p190_283]
    exact phi13_add_words ι ζ 1420 3176 2532 (by decide +kernel)
  refine ⟨V 190,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 3251 190 3085 (by decide +kernel)
    change V 3251 + V 190 = V 3085 at hz
    rw [← p190_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 3085 720 1 (by decide +kernel)
    change V 3085 * V 720 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p2532_16

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_367 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^367+x^367)^16 = (x+1)^367+x^367 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 190+1 = V 191 := by
    rw [← hone]
    exact phi13_add_words ι ζ 190 1 191 (by decide +kernel)
  have p190_1 : (V 190) ^ 1 = V 190 := pow_one _
  have p190_2 : (V 190) ^ 2 = V 1366 := descent_word_chain ι hζ 1366 p190_1 p190_1 (by decide +kernel)
  have p190_4 : (V 190) ^ 4 = V 3683 := descent_word_chain ι hζ 3683 p190_2 p190_2 (by decide +kernel)
  have p190_5 : (V 190) ^ 5 = V 3504 := descent_word_chain ι hζ 3504 p190_4 p190_1 (by decide +kernel)
  have p190_10 : (V 190) ^ 10 = V 1930 := descent_word_chain ι hζ 1930 p190_5 p190_5 (by decide +kernel)
  have p190_11 : (V 190) ^ 11 = V 407 := descent_word_chain ι hζ 407 p190_10 p190_1 (by decide +kernel)
  have p190_22 : (V 190) ^ 22 = V 287 := descent_word_chain ι hζ 287 p190_11 p190_11 (by decide +kernel)
  have p190_44 : (V 190) ^ 44 = V 349 := descent_word_chain ι hζ 349 p190_22 p190_22 (by decide +kernel)
  have p190_45 : (V 190) ^ 45 = V 557 := descent_word_chain ι hζ 557 p190_44 p190_1 (by decide +kernel)
  have p190_90 : (V 190) ^ 90 = V 1137 := descent_word_chain ι hζ 1137 p190_45 p190_45 (by decide +kernel)
  have p190_91 : (V 190) ^ 91 = V 2824 := descent_word_chain ι hζ 2824 p190_90 p190_1 (by decide +kernel)
  have p190_182 : (V 190) ^ 182 = V 616 := descent_word_chain ι hζ 616 p190_91 p190_91 (by decide +kernel)
  have p190_183 : (V 190) ^ 183 = V 442 := descent_word_chain ι hζ 442 p190_182 p190_1 (by decide +kernel)
  have p190_366 : (V 190) ^ 366 = V 1358 := descent_word_chain ι hζ 1358 p190_183 p190_183 (by decide +kernel)
  have p190_367 : (V 190) ^ 367 = V 4071 := descent_word_chain ι hζ 4071 p190_366 p190_1 (by decide +kernel)
  have p191_1 : (V 191) ^ 1 = V 191 := pow_one _
  have p191_2 : (V 191) ^ 2 = V 1367 := descent_word_chain ι hζ 1367 p191_1 p191_1 (by decide +kernel)
  have p191_4 : (V 191) ^ 4 = V 3682 := descent_word_chain ι hζ 3682 p191_2 p191_2 (by decide +kernel)
  have p191_5 : (V 191) ^ 5 = V 876 := descent_word_chain ι hζ 876 p191_4 p191_1 (by decide +kernel)
  have p191_10 : (V 191) ^ 10 = V 2951 := descent_word_chain ι hζ 2951 p191_5 p191_5 (by decide +kernel)
  have p191_11 : (V 191) ^ 11 = V 1438 := descent_word_chain ι hζ 1438 p191_10 p191_1 (by decide +kernel)
  have p191_22 : (V 191) ^ 22 = V 478 := descent_word_chain ι hζ 478 p191_11 p191_11 (by decide +kernel)
  have p191_44 : (V 191) ^ 44 = V 3745 := descent_word_chain ι hζ 3745 p191_22 p191_22 (by decide +kernel)
  have p191_45 : (V 191) ^ 45 = V 3345 := descent_word_chain ι hζ 3345 p191_44 p191_1 (by decide +kernel)
  have p191_90 : (V 191) ^ 90 = V 905 := descent_word_chain ι hζ 905 p191_45 p191_45 (by decide +kernel)
  have p191_91 : (V 191) ^ 91 = V 1076 := descent_word_chain ι hζ 1076 p191_90 p191_1 (by decide +kernel)
  have p191_182 : (V 191) ^ 182 = V 1424 := descent_word_chain ι hζ 1424 p191_91 p191_91 (by decide +kernel)
  have p191_183 : (V 191) ^ 183 = V 2207 := descent_word_chain ι hζ 2207 p191_182 p191_1 (by decide +kernel)
  have p191_366 : (V 191) ^ 366 = V 855 := descent_word_chain ι hζ 855 p191_183 p191_183 (by decide +kernel)
  have p191_367 : (V 191) ^ 367 = V 1538 := descent_word_chain ι hζ 1538 p191_366 p191_1 (by decide +kernel)
  have p190_8 : (V 190) ^ 8 = V 2394 := descent_word_chain ι hζ 2394 p190_4 p190_4 (by decide +kernel)
  have p190_16 : (V 190) ^ 16 = V 3251 := descent_word_chain ι hζ 3251 p190_8 p190_8 (by decide +kernel)
  have p2533_1 : (V 2533) ^ 1 = V 2533 := pow_one _
  have p2533_2 : (V 2533) ^ 2 = V 2532 := descent_word_chain ι hζ 2532 p2533_1 p2533_1 (by decide +kernel)
  have p2533_4 : (V 2533) ^ 4 = V 2533 := descent_word_chain ι hζ 2533 p2533_2 p2533_2 (by decide +kernel)
  have p2533_8 : (V 2533) ^ 8 = V 2532 := descent_word_chain ι hζ 2532 p2533_4 p2533_4 (by decide +kernel)
  have p2533_16 : (V 2533) ^ 16 = V 2533 := descent_word_chain ι hζ 2533 p2533_8 p2533_8 (by decide +kernel)
  have hD : (V 190+1)^367 + (V 190)^367 = V 2533 := by
    rw [hp,p191_367,p190_367]
    exact phi13_add_words ι ζ 1538 4071 2533 (by decide +kernel)
  refine ⟨V 190,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 3251 190 3085 (by decide +kernel)
    change V 3251 + V 190 = V 3085 at hz
    rw [← p190_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 3085 720 1 (by decide +kernel)
    change V 3085 * V 720 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p2533_16

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_397 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^397+x^397)^16 = (x+1)^397+x^397 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 832+1 = V 833 := by
    rw [← hone]
    exact phi13_add_words ι ζ 832 1 833 (by decide +kernel)
  have p832_1 : (V 832) ^ 1 = V 832 := pow_one _
  have p832_2 : (V 832) ^ 2 = V 4055 := descent_word_chain ι hζ 4055 p832_1 p832_1 (by decide +kernel)
  have p832_3 : (V 832) ^ 3 = V 3164 := descent_word_chain ι hζ 3164 p832_2 p832_1 (by decide +kernel)
  have p832_6 : (V 832) ^ 6 = V 3119 := descent_word_chain ι hζ 3119 p832_3 p832_3 (by decide +kernel)
  have p832_12 : (V 832) ^ 12 = V 1749 := descent_word_chain ι hζ 1749 p832_6 p832_6 (by decide +kernel)
  have p832_24 : (V 832) ^ 24 = V 3660 := descent_word_chain ι hζ 3660 p832_12 p832_12 (by decide +kernel)
  have p832_48 : (V 832) ^ 48 = V 3343 := descent_word_chain ι hζ 3343 p832_24 p832_24 (by decide +kernel)
  have p832_49 : (V 832) ^ 49 = V 3485 := descent_word_chain ι hζ 3485 p832_48 p832_1 (by decide +kernel)
  have p832_98 : (V 832) ^ 98 = V 987 := descent_word_chain ι hζ 987 p832_49 p832_49 (by decide +kernel)
  have p832_99 : (V 832) ^ 99 = V 1051 := descent_word_chain ι hζ 1051 p832_98 p832_1 (by decide +kernel)
  have p832_198 : (V 832) ^ 198 = V 453 := descent_word_chain ι hζ 453 p832_99 p832_99 (by decide +kernel)
  have p832_396 : (V 832) ^ 396 = V 4068 := descent_word_chain ι hζ 4068 p832_198 p832_198 (by decide +kernel)
  have p832_397 : (V 832) ^ 397 = V 2657 := descent_word_chain ι hζ 2657 p832_396 p832_1 (by decide +kernel)
  have p833_1 : (V 833) ^ 1 = V 833 := pow_one _
  have p833_2 : (V 833) ^ 2 = V 4054 := descent_word_chain ι hζ 4054 p833_1 p833_1 (by decide +kernel)
  have p833_3 : (V 833) ^ 3 = V 202 := descent_word_chain ι hζ 202 p833_2 p833_1 (by decide +kernel)
  have p833_6 : (V 833) ^ 6 = V 4025 := descent_word_chain ι hζ 4025 p833_3 p833_3 (by decide +kernel)
  have p833_12 : (V 833) ^ 12 = V 2027 := descent_word_chain ι hζ 2027 p833_6 p833_6 (by decide +kernel)
  have p833_24 : (V 833) ^ 24 = V 2832 := descent_word_chain ι hζ 2832 p833_12 p833_12 (by decide +kernel)
  have p833_48 : (V 833) ^ 48 = V 808 := descent_word_chain ι hζ 808 p833_24 p833_24 (by decide +kernel)
  have p833_49 : (V 833) ^ 49 = V 3834 := descent_word_chain ι hζ 3834 p833_48 p833_1 (by decide +kernel)
  have p833_98 : (V 833) ^ 98 = V 2073 := descent_word_chain ι hζ 2073 p833_49 p833_49 (by decide +kernel)
  have p833_99 : (V 833) ^ 99 = V 1416 := descent_word_chain ι hζ 1416 p833_98 p833_1 (by decide +kernel)
  have p833_198 : (V 833) ^ 198 = V 202 := descent_word_chain ι hζ 202 p833_99 p833_99 (by decide +kernel)
  have p833_396 : (V 833) ^ 396 = V 4025 := descent_word_chain ι hζ 4025 p833_198 p833_198 (by decide +kernel)
  have p833_397 : (V 833) ^ 397 = V 2656 := descent_word_chain ι hζ 2656 p833_396 p833_1 (by decide +kernel)
  have p832_4 : (V 832) ^ 4 = V 3136 := descent_word_chain ι hζ 3136 p832_2 p832_2 (by decide +kernel)
  have p832_8 : (V 832) ^ 8 = V 3455 := descent_word_chain ι hζ 3455 p832_4 p832_4 (by decide +kernel)
  have p832_16 : (V 832) ^ 16 = V 2082 := descent_word_chain ι hζ 2082 p832_8 p832_8 (by decide +kernel)
  have hD : (V 832+1)^397 + (V 832)^397 = V 1 := by
    rw [hp,p833_397,p832_397]
    exact phi13_add_words ι ζ 2656 2657 1 (by decide +kernel)
  refine ⟨V 832,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 2082 832 2914 (by decide +kernel)
    change V 2082 + V 832 = V 2914 at hz
    rw [← p832_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 2914 3966 1 (by decide +kernel)
    change V 2914 * V 3966 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    rw [hone,one_pow]

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_671 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^671+x^671)^16 = (x+1)^671+x^671 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 3608+1 = V 3609 := by
    rw [← hone]
    exact phi13_add_words ι ζ 3608 1 3609 (by decide +kernel)
  have p3608_1 : (V 3608) ^ 1 = V 3608 := pow_one _
  have p3608_2 : (V 3608) ^ 2 = V 992 := descent_word_chain ι hζ 992 p3608_1 p3608_1 (by decide +kernel)
  have p3608_4 : (V 3608) ^ 4 = V 3029 := descent_word_chain ι hζ 3029 p3608_2 p3608_2 (by decide +kernel)
  have p3608_5 : (V 3608) ^ 5 = V 2354 := descent_word_chain ι hζ 2354 p3608_4 p3608_1 (by decide +kernel)
  have p3608_10 : (V 3608) ^ 10 = V 1804 := descent_word_chain ι hζ 1804 p3608_5 p3608_5 (by decide +kernel)
  have p3608_20 : (V 3608) ^ 20 = V 248 := descent_word_chain ι hζ 248 p3608_10 p3608_10 (by decide +kernel)
  have p3608_40 : (V 3608) ^ 40 = V 2749 := descent_word_chain ι hζ 2749 p3608_20 p3608_20 (by decide +kernel)
  have p3608_41 : (V 3608) ^ 41 = V 1171 := descent_word_chain ι hζ 1171 p3608_40 p3608_1 (by decide +kernel)
  have p3608_82 : (V 3608) ^ 82 = V 391 := descent_word_chain ι hζ 391 p3608_41 p3608_41 (by decide +kernel)
  have p3608_83 : (V 3608) ^ 83 = V 510 := descent_word_chain ι hζ 510 p3608_82 p3608_1 (by decide +kernel)
  have p3608_166 : (V 3608) ^ 166 = V 2721 := descent_word_chain ι hζ 2721 p3608_83 p3608_83 (by decide +kernel)
  have p3608_167 : (V 3608) ^ 167 = V 3510 := descent_word_chain ι hζ 3510 p3608_166 p3608_1 (by decide +kernel)
  have p3608_334 : (V 3608) ^ 334 = V 1950 := descent_word_chain ι hζ 1950 p3608_167 p3608_167 (by decide +kernel)
  have p3608_335 : (V 3608) ^ 335 = V 3968 := descent_word_chain ι hζ 3968 p3608_334 p3608_1 (by decide +kernel)
  have p3608_670 : (V 3608) ^ 670 = V 682 := descent_word_chain ι hζ 682 p3608_335 p3608_335 (by decide +kernel)
  have p3608_671 : (V 3608) ^ 671 = V 3291 := descent_word_chain ι hζ 3291 p3608_670 p3608_1 (by decide +kernel)
  have p3609_1 : (V 3609) ^ 1 = V 3609 := pow_one _
  have p3609_2 : (V 3609) ^ 2 = V 993 := descent_word_chain ι hζ 993 p3609_1 p3609_1 (by decide +kernel)
  have p3609_4 : (V 3609) ^ 4 = V 3028 := descent_word_chain ι hζ 3028 p3609_2 p3609_2 (by decide +kernel)
  have p3609_5 : (V 3609) ^ 5 = V 3326 := descent_word_chain ι hζ 3326 p3609_4 p3609_1 (by decide +kernel)
  have p3609_10 : (V 3609) ^ 10 = V 2089 := descent_word_chain ι hζ 2089 p3609_5 p3609_5 (by decide +kernel)
  have p3609_20 : (V 3609) ^ 20 = V 1601 := descent_word_chain ι hζ 1601 p3609_10 p3609_10 (by decide +kernel)
  have p3609_40 : (V 3609) ^ 40 = V 3934 := descent_word_chain ι hζ 3934 p3609_20 p3609_20 (by decide +kernel)
  have p3609_41 : (V 3609) ^ 41 = V 2428 := descent_word_chain ι hζ 2428 p3609_40 p3609_1 (by decide +kernel)
  have p3609_82 : (V 3609) ^ 82 = V 2215 := descent_word_chain ι hζ 2215 p3609_41 p3609_41 (by decide +kernel)
  have p3609_83 : (V 3609) ^ 83 = V 3678 := descent_word_chain ι hζ 3678 p3609_82 p3609_1 (by decide +kernel)
  have p3609_166 : (V 3609) ^ 166 = V 3083 := descent_word_chain ι hζ 3083 p3609_83 p3609_83 (by decide +kernel)
  have p3609_167 : (V 3609) ^ 167 = V 3237 := descent_word_chain ι hζ 3237 p3609_166 p3609_1 (by decide +kernel)
  have p3609_334 : (V 3609) ^ 334 = V 1683 := descent_word_chain ι hζ 1683 p3609_167 p3609_167 (by decide +kernel)
  have p3609_335 : (V 3609) ^ 335 = V 2086 := descent_word_chain ι hζ 2086 p3609_334 p3609_1 (by decide +kernel)
  have p3609_670 : (V 3609) ^ 670 = V 1556 := descent_word_chain ι hζ 1556 p3609_335 p3609_335 (by decide +kernel)
  have p3609_671 : (V 3609) ^ 671 = V 3792 := descent_word_chain ι hζ 3792 p3609_670 p3609_1 (by decide +kernel)
  have p3608_8 : (V 3608) ^ 8 = V 3268 := descent_word_chain ι hζ 3268 p3608_4 p3608_4 (by decide +kernel)
  have p3608_16 : (V 3608) ^ 16 = V 3437 := descent_word_chain ι hζ 3437 p3608_8 p3608_8 (by decide +kernel)
  have p523_1 : (V 523) ^ 1 = V 523 := pow_one _
  have p523_2 : (V 523) ^ 2 = V 101 := descent_word_chain ι hζ 101 p523_1 p523_1 (by decide +kernel)
  have p523_4 : (V 523) ^ 4 = V 3054 := descent_word_chain ι hζ 3054 p523_2 p523_2 (by decide +kernel)
  have p523_8 : (V 523) ^ 8 = V 2433 := descent_word_chain ι hζ 2433 p523_4 p523_4 (by decide +kernel)
  have p523_16 : (V 523) ^ 16 = V 523 := descent_word_chain ι hζ 523 p523_8 p523_8 (by decide +kernel)
  have hD : (V 3608+1)^671 + (V 3608)^671 = V 523 := by
    rw [hp,p3609_671,p3608_671]
    exact phi13_add_words ι ζ 3792 3291 523 (by decide +kernel)
  refine ⟨V 3608,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 3437 3608 885 (by decide +kernel)
    change V 3437 + V 3608 = V 885 at hz
    rw [← p3608_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 885 4077 1 (by decide +kernel)
    change V 885 * V 4077 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p523_16

end

section

open OMA.S_oeis_a401119

theorem twelve_residual_exclusions : ∀ r ∈ twelveClassReps, 4 < diffUnif 12 r := by
  let K := GaloisField 2 12
  let ι := algebraMap (ZMod 2) K
  obtain ⟨ζ,hζ⟩ := exists_phi13_root
  have hdesc {d : ℕ} (h : ∃ x : K, x^16 ≠ x ∧ ((x+1)^d+x^d)^16=(x+1)^d+x^d) :
      4 < diffUnif 12 d := by
    obtain ⟨x,hx,ho⟩ := h
    exact diffUnif_gt_four_of_odd_descent_witness (e:=4) (m:=3) (by decide) (by decide)
      (by decide) _ x ho rfl hx
  have hsix {d : ℕ} (h : ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^d+x^d=b})) :
      4 < diffUnif 12 d := by
    obtain ⟨b,⟨f⟩⟩ := h
    have hm : ∀ i ∈ (Set.univ : Set (Fin 6)), (f i).val ∈ differenceFiber d (1:K) b :=
      fun i _ => (f i).property
    have hi : Function.Injective (fun i => (f i).val) := Subtype.val_injective.comp f.injective
    have hc := Set.ncard_le_ncard_of_injOn _ hm hi.injOn
    have hlo : 6 ≤ (differenceFiber d (1:K) b).ncard := by simpa using hc
    have hdu := ncard_differenceFiber_le_diffUnif 12 d 1 b one_ne_zero
    omega
  intro r hr
  simp only [twelveClassReps,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hdesc (odd_twelfth_certificate_41 ι hζ)
  · exact hsix (phi13_six_59 ι ζ hζ)
  · exact hsix (phi13_six_89 ι ζ hζ)
  · exact hsix (phi13_six_97 ι ζ hζ)
  · exact hdesc (odd_twelfth_certificate_101 ι hζ)
  · exact hdesc (odd_twelfth_certificate_157 ι hζ)
  · exact hdesc (odd_twelfth_certificate_187 ι hζ)
  · exact hsix (phi13_six_209 ι ζ hζ)
  · exact hdesc (odd_twelfth_certificate_251 ι hζ)
  · exact hdesc (odd_twelfth_certificate_283 ι hζ)
  · exact hsix (phi13_six_307 ι ζ hζ)
  · exact hsix (phi13_six_341 ι ζ hζ)
  · exact hdesc (odd_twelfth_certificate_367 ι hζ)
  · exact hdesc (odd_twelfth_certificate_397 ι hζ)
  · exact hsix (phi13_six_461 ι ζ hζ)
  · exact hsix (phi13_six_479 ι ζ hζ)
  · exact hdesc (odd_twelfth_certificate_671 ι hζ)

end

section

open Classical

open OMA.S_oeis_a401119
open scoped BigOperators

/- Integration of the inverse-exponent baseline for the exact oeis-a401119
definition attributed to @max-otc. No classification assertion is used here. -/

theorem inverse_exponent_mem_Icc {n : ℕ} (hn : 2 ≤ n) :
    2 ^ n - 2 ∈ Finset.Icc 1 (2 ^ n - 2) := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩

theorem inverse_exponent_admissible {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    2 ^ n - 2 ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4) := by
  classical
  exact Finset.mem_filter.mpr
    ⟨inverse_exponent_mem_Icc hn, inverse_exponent_gcd hn, diffUnif_inverse hn heven⟩

theorem inverse_orbit_mem {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    orbit n (2 ^ n - 2) ∈
      ((Finset.Icc 1 (2 ^ n - 2)).filter
        (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n) := by
  classical
  exact Finset.mem_image.mpr
    ⟨2 ^ n - 2, inverse_exponent_admissible hn heven, rfl⟩

theorem one_le_a {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    1 ≤ a n := by
  classical
  unfold a
  exact Finset.card_pos.mpr ⟨orbit n (2 ^ n - 2), inverse_orbit_mem hn heven⟩

end

section

open OMA.S_oeis_a401119
open Classical

theorem subfield_mersenne_dvd {t n : ℕ} (h : t ∣ n) : 2^t-1 ∣ 2^n-1 := by
  apply Nat.gcd_eq_left_iff_dvd.mp
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_eq_left_iff_dvd.mpr h]

theorem subfield_unit_residue {t n d : ℕ} (ht : 2 ≤ t) (hdiv : t ∣ n)
    (hc : Nat.gcd d (2^n-1)=1) :
    d%(2^t-1) ∈ Finset.Icc 1 (2^t-2) ∧ Nat.gcd (d%(2^t-1)) (2^t-1)=1 := by
  have hu : Nat.gcd d (2^t-1) = 1 := by
    apply Nat.gcd_eq_one_iff.mpr
    intro a ha hb
    exact Nat.gcd_eq_one_iff.mp hc a ha (hb.trans (subfield_mersenne_dvd hdiv))
  have hr : Nat.gcd (d%(2^t-1)) (2^t-1)=1 := (Nat.mod_modEq d (2^t-1)).gcd_eq.trans hu
  have hq : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hp : d%(2^t-1) ≠ 0 := by
    intro h
    rw [h, Nat.gcd_zero_left] at hr
    omega
  have hlt := Nat.mod_lt d (by omega : 0 < 2^t-1)
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,hr⟩

theorem even_subfield_preserves_four {t n d : ℕ} (ht : 2 ≤ t) (hn : 0<n) (he : Even t)
    (hdiv : t ∣ n) (hd : d ≠ 0) (hc : Nat.gcd d (2^n-1)=1) (hdu : diffUnif n d=4) :
    diffUnif t (d%(2^t-1))=4 := by
  obtain ⟨hr,hu⟩ := subfield_unit_residue ht hdiv hc
  have hp := Nat.ne_of_gt (Finset.mem_Icc.mp hr).1
  apply (diffUnif_four_iff_le_four_of_coprime_even (by omega : 0<t) he hp hu).mpr
  exact (diffUnif_subfield_mod_le (by omega : t ≠ 0) (by omega : n ≠ 0) hdiv d hd hp).trans hdu.le

theorem even_subfield_admissible_residue {t n d : ℕ} (ht : 2 ≤ t) (hn : 0<n)
    (he : Even t) (hdiv : t ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    d%(2^t-1) ∈ (Finset.Icc 1 (2^t-2)).filter
      (fun j => Nat.gcd j (2^t-1)=1 ∧ diffUnif t j=4) := by
  obtain ⟨hI,hc,hu⟩ := Finset.mem_filter.mp hd
  obtain ⟨hr,hcop⟩ := subfield_unit_residue ht hdiv hc
  exact Finset.mem_filter.mpr ⟨hr,hcop,even_subfield_preserves_four ht hn he hdiv
    (Nat.ne_of_gt (Finset.mem_Icc.mp hI).1) hc hu⟩

theorem unique_subfield_forces_inverse_orbit {t n d : ℕ} (ht : 2≤t) (hn : 0<n)
    (he : Even t) (hdiv : t ∣ n) (hone : a t=1)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    orbit t (d%(2^t-1)) = orbit t (2^t-2) := by
  let S := ((Finset.Icc 1 (2^t-2)).filter
    (fun j => Nat.gcd j (2^t-1)=1 ∧ diffUnif t j=4)).image (orbit t)
  have hc : S.card=1 := hone
  have hi : orbit t (2^t-2) ∈ S := inverse_orbit_mem ht he
  have hj : orbit t (d%(2^t-1)) ∈ S := Finset.mem_image.mpr
    ⟨d%(2^t-1),even_subfield_admissible_residue ht hn he hdiv hd,rfl⟩
  by_contra hne
  have hsub : ({orbit t (d%(2^t-1)), orbit t (2^t-2)} : Finset (Finset ℕ)) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hj
    · exact hi
  have hh := Finset.card_le_card hsub
  rw [Finset.card_pair hne,hc] at hh
  omega

end

section

open OMA.S_oeis_a401119

theorem simultaneous_seed_index {t u d r i j : ℕ} (ht : 2≤t) (hu : 2≤u)
    (hc : Nat.gcd (2^(Nat.gcd t u)-1) d=1)
    (hi : Nat.ModEq (2^t-1) (2^i*d) r) (hj : Nat.ModEq (2^u-1) (2^j*d) r) :
    ∃ k < Nat.lcm t u, Nat.ModEq (Nat.lcm (2^t-1) (2^u-1)) (2^k*d) r := by
  let g := Nat.gcd t u
  have hg : 0<g := Nat.gcd_pos_of_pos_left u (by omega)
  have hphase : Nat.ModEq g i j := by
    by_cases h1 : g=1
    · change i % g = j % g
      rw [h1]
      exact (Nat.mod_one i).trans (Nat.mod_one j).symm
    · have hti : Nat.ModEq (2^g-1) (2^i*d) r :=
        Nat.ModEq.of_dvd (subfield_mersenne_dvd (Nat.gcd_dvd_left t u)) hi
      have huj : Nat.ModEq (2^g-1) (2^j*d) r :=
        Nat.ModEq.of_dvd (subfield_mersenne_dvd (Nat.gcd_dvd_right t u)) hj
      exact (mersenne_power_modEq_iff (by omega : 2≤g)).mp
        (Nat.ModEq.cancel_right_of_coprime hc (hti.trans huj.symm))
  let k := Nat.chineseRemainder' (n:=t) (m:=u) hphase
  refine ⟨k.val,Nat.chineseRemainder'_lt_lcm hphase (by omega) (by omega),?_⟩
  exact Nat.mod_lcm ((((mersenne_power_modEq_iff ht).mpr k.property.1).mul_right d).trans hi)
    ((((mersenne_power_modEq_iff hu).mpr k.property.2).mul_right d).trans hj)

theorem seed_index_of_projected_orbit {t d r : ℕ} (ht : 0<t)
    (h : orbit t (d%(2^t-1)) = orbit t r) :
    ∃ i : ℕ, Nat.ModEq (2^t-1) (2^i*d) r := by
  have hr : r%(2^t-1) ∈ orbit t r := by
    apply Finset.mem_image.mpr
    exact ⟨0, Finset.mem_range.mpr ht, by simp⟩
  rw [← h] at hr
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hr
  refine ⟨i,?_⟩
  simpa only [Nat.ModEq, Nat.mul_mod_mod] using hi

theorem simultaneous_seed_rotation {t u n d r : ℕ} (ht : 2≤t) (hu : 2≤u)
    (hn : 0<n) (htn : t∣n) (hun : u∣n) (hc : Nat.gcd d (2^n-1)=1)
    (htr : orbit t (d%(2^t-1))=orbit t r) (hur : orbit u (d%(2^u-1))=orbit u r) :
    ∃ e∈orbit n d, Nat.ModEq (Nat.lcm (2^t-1) (2^u-1)) e r := by
  obtain ⟨i,hi⟩ := seed_index_of_projected_orbit (by omega : 0<t) htr
  obtain ⟨j,hj⟩ := seed_index_of_projected_orbit (by omega : 0<u) hur
  have hg : Nat.gcd (2^(Nat.gcd t u)-1) d=1 := by
    apply Nat.gcd_eq_one_iff.mpr
    intro x hx hy
    exact Nat.gcd_eq_one_iff.mp hc x hy (hx.trans (subfield_mersenne_dvd
      ((Nat.gcd_dvd_left t u).trans htn)))
  obtain ⟨k,hk,hkr⟩ := simultaneous_seed_index ht hu hg hi hj
  let e := (2^k*d)%(2^n-1)
  have hkn : k<n := hk.trans_le (Nat.le_of_dvd hn (Nat.lcm_dvd htn hun))
  have hem : e∈orbit n d := Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hkn,rfl⟩
  have hLM : Nat.lcm (2^t-1) (2^u-1) ∣ 2^n-1 :=
    Nat.lcm_dvd (subfield_mersenne_dvd htn) (subfield_mersenne_dvd hun)
  exact ⟨e,hem,(Nat.ModEq.of_dvd hLM (Nat.mod_modEq _ _)).trans hkr⟩

end

section

open OMA.S_oeis_a401119

theorem admissible_reduction_at_twelve {n d : ℕ} (hn : 0 < n) (h12 : 12 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun i => Nat.gcd i (2^n-1)=1 ∧ diffUnif n i=4)) :
    orbit 12 (d%4095) ∈ twelvePositiveOrbits := by
  have h := even_subfield_admissible_residue (t:=12) (by decide) hn (by decide) h12 hd
  obtain ⟨hr,hc,hf⟩ := Finset.mem_filter.mp h
  exact twelve_unit_orbit_of_residual_exclusions twelve_residual_exclusions hr hc hf

end

section

open OMA.S_oeis_a401119

theorem dimension_eight_exact : a 8 = 1 := by
  apply le_antisymm _ (one_le_a (by decide) (by decide))
  exact eight_upper_of_four_witnesses
    (lt_of_lt_of_le (by decide : 4 < 6) six_le_diffUnif_eight_seven)
    (lt_of_lt_of_le (by decide : 4 < 6) six_le_diffUnif_eight_eleven)
    (lt_of_lt_of_le (by decide : 4 < 6) six_le_diffUnif_eight_thirteen)
    (lt_of_lt_of_le (by decide : 4 < 6) six_le_diffUnif_eight_fortythree)

theorem unique_inverse_projection_mod_255 {n d : ℕ} (hn : 0 < n) (hn8 : 8 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    orbit 8 (d%255) = orbit 8 254 :=
  unique_subfield_forces_inverse_orbit (by decide) hn (by decide) hn8 dimension_eight_exact hd

end

section

open OMA.S_oeis_a401119

theorem direct_three_seeds_at_twenty_four {n d : ℕ} (hn : 0<n) (h24 : 24∣n)
    (hd : d∈(Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    ∃ e∈orbit n d, e%69615=69614 ∨ e%69615=49724 ∨ e%69615=39779 := by
  have h8 : 8∣n := (by decide : 8∣24).trans h24
  have h12 : 12∣n := (by decide : 12∣24).trans h24
  have ht := unique_inverse_projection_mod_255 hn h8 hd
  have hu := admissible_reduction_at_twelve hn h12 hd
  have step (r s : ℕ) (h8r : orbit 8 254=orbit 8 r) (h12s : orbit 12 s=orbit 12 r)
      (hdu : orbit 12 (d%4095)=orbit 12 s) :
      ∃ e∈orbit n d, Nat.ModEq 69615 e r := by
    have hc := (Finset.mem_filter.mp hd).2.1
    have h := simultaneous_seed_rotation (by decide : 2≤8) (by decide : 2≤12)
      hn h8 h12 hc (ht.trans h8r) (hdu.trans h12s)
    simpa only [show Nat.lcm (2^8-1) (2^12-1)=69615 by decide] using h
  simp only [twelvePositiveOrbits, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with h|h|h
  · obtain ⟨e,he,hm⟩ := step 49724 73 (by decide +kernel) (by decide +kernel) h
    exact ⟨e,he,Or.inr (Or.inl hm)⟩
  · obtain ⟨e,he,hm⟩ := step 39779 731 (by decide +kernel) (by decide +kernel) h
    exact ⟨e,he,Or.inr (Or.inr hm)⟩
  · obtain ⟨e,he,hm⟩ := step 69614 2047 (by decide +kernel) (by decide +kernel) h
    exact ⟨e,he,Or.inl hm⟩

end

section

open OMA.S_oeis_a401119

theorem twenty_four_symmetry_preserves_du {d r j : ℕ} (hd : d ≠ 0) (hr : r ≠ 0) (hj : j < 24)
    (h : d = (2^j*r)%16777215 ∨ (d*r)%16777215 = 2^j) : diffUnif 24 d = diffUnif 24 r := by
  rcases h with h | h
  · rw [h] at hd ⊢
    exact diffUnif_shift_mod 24 r j (by decide) hr hd
  · have hs : j + (24-j) = 24 := by omega
    have hp : (d*(2^(24-j)*r))%16777215 = 1 := by
      calc
        (d*(2^(24-j)*r))%16777215 = ((d*r)*2^(24-j))%16777215 := by ac_rfl
        _ = (((d*r)%16777215)*2^(24-j))%16777215 := (Nat.mod_mul_mod _ _ _).symm
        _ = 1 := by rw [h, ←pow_add, hs]; decide
    exact (diffUnif_eq_of_mod_inverse 24 d (2^(24-j)*r) (by decide) hd
      (Nat.mul_ne_zero (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hr) hp).trans
        (diffUnif_frobenius 24 r (24-j))

theorem archived24_direct_admissible_orbit
    (hrows : archived24Failures.all archived24RowCheck = true) {d : ℕ}
    (hd : d∈(Finset.Icc 1 (2^24-2)).filter
      (fun j => Nat.gcd j (2^24-1)=1 ∧ diffUnif 24 j=4)) :
    orbit 24 d=orbit 24 16777214 := by
  obtain ⟨e,he,hs⟩ := direct_three_seeds_at_twenty_four (by decide) (by decide) hd
  have hc := (Finset.mem_filter.mp hd).2.1
  obtain ⟨he1,he2⟩ := Finset.mem_Icc.mp (orbit_member_Icc (by decide : 2≤24) hc he)
  change e≤16777214 at he2
  have hec := orbit_member_coprime (by decide : 0<24) hc he
  have hedge := archived24_direct_inverse_or_row (by omega : e<16777215) hec hs
  have hev : e=16777214 := by
    rcases hedge with h|⟨w,hw,k,hk,he0,hw0,hh⟩
    · exact h
    · obtain ⟨r,cl,b,x,y,z⟩ := w
      have hrow := List.all_eq_true.mp hrows (r,cl,b,x,y,z) hw
      have hhigh := packed24_collision_six (d:=r) (b:=b) (xs:=[x,y,z]) hrow
      have hsame := twenty_four_symmetry_preserves_du he0 hw0 hk hh
      change diffUnif 24 e=diffUnif 24 r at hsame
      have hde : diffUnif 24 d=4 := (Finset.mem_filter.mp hd).2.2
      have hpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hshift : diffUnif 24 e=diffUnif 24 d := by
        obtain ⟨k',_,hp⟩ := Finset.mem_image.mp he
        rw [← hp]
        exact diffUnif_shift_mod 24 d k' (by decide) (by omega) (by omega)
      omega
  exact (orbit_eq_of_mem (by decide : 0<24) he).symm.trans (congrArg (orbit 24) hev)

theorem dimension_twenty_four_from_direct_rows
    (hrows : archived24Failures.all archived24RowCheck = true) : a 24=1 := by
  classical
  apply le_antisymm _ (one_le_a (by decide) (by decide))
  let S := ((Finset.Icc 1 (2^24-2)).filter
    (fun d => Nat.gcd d (2^24-1)=1 ∧ diffUnif 24 d=4)).image (orbit 24)
  have hs : S ⊆ {orbit 24 16777214} := by
    intro w hw
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_singleton.mpr (archived24_direct_admissible_orbit hrows hd)
  change S.card≤1
  simpa only [Finset.card_singleton] using Finset.card_le_card hs

end


section

open OMA.S_oeis_a401119

theorem crt24_modulus_totient : Nat.totient 69615 = 27648 := by
  calc
    Nat.totient 69615 = (((Nat.totient 9 * Nat.totient 5) * Nat.totient 7) *
        Nat.totient 13) * Nat.totient 17 := by
      rw [show 69615 = 4095 * 17 by decide, Nat.totient_mul (by decide : Nat.Coprime 4095 17),
        show 4095 = 315 * 13 by decide, Nat.totient_mul (by decide : Nat.Coprime 315 13),
        show 315 = 45 * 7 by decide, Nat.totient_mul (by decide : Nat.Coprime 45 7),
        show 45 = 9 * 5 by decide, Nat.totient_mul (by decide : Nat.Coprime 9 5)]
    _ = 27648 := by decide +kernel

end

section

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem archived24_full_kernel_replay : archived24Failures.all archived24RowCheck = true := by
  have partition : archived24Failures = ((archived24Failures.drop 0).take 32) ++
      ((archived24Failures.drop 32).take 31) ++
      ((archived24Failures.drop 63).take 31) ++
      ((archived24Failures.drop 94).take 30) ++
      ((archived24Failures.drop 124).take 31) ++
      ((archived24Failures.drop 155).take 30) ++
      ((archived24Failures.drop 185).take 29) ++
      ((archived24Failures.drop 214).take 30) ++
      ((archived24Failures.drop 244).take 30) ++
      ((archived24Failures.drop 274).take 29) ++
      ((archived24Failures.drop 303).take 29) ++
      ((archived24Failures.drop 332).take 28) := by decide +kernel
  have collect (s01 s02 s03 s04 s05 s06 s07 s08 s09 s10 s11 s12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
      (hs01 : s01.all archived24RowCheck = true)
      (hs02 : s02.all archived24RowCheck = true)
      (hs03 : s03.all archived24RowCheck = true)
      (hs04 : s04.all archived24RowCheck = true)
      (hs05 : s05.all archived24RowCheck = true)
      (hs06 : s06.all archived24RowCheck = true)
      (hs07 : s07.all archived24RowCheck = true)
      (hs08 : s08.all archived24RowCheck = true)
      (hs09 : s09.all archived24RowCheck = true)
      (hs10 : s10.all archived24RowCheck = true)
      (hs11 : s11.all archived24RowCheck = true)
      (hs12 : s12.all archived24RowCheck = true)
      : (s01 ++ s02 ++ s03 ++ s04 ++ s05 ++ s06 ++ s07 ++ s08 ++ s09 ++ s10 ++ s11 ++ s12).all archived24RowCheck = true := by
    simp only [List.all_append]
    rw [hs01, hs02, hs03, hs04, hs05, hs06, hs07, hs08, hs09, hs10, hs11, hs12]
    decide +kernel
  exact (congrArg (fun xs : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) => xs.all archived24RowCheck) partition).trans (collect
    ((archived24Failures.drop 0).take 32) ((archived24Failures.drop 32).take 31) ((archived24Failures.drop 63).take 31)
    ((archived24Failures.drop 94).take 30) ((archived24Failures.drop 124).take 31) ((archived24Failures.drop 155).take 30)
    ((archived24Failures.drop 185).take 29) ((archived24Failures.drop 214).take 30) ((archived24Failures.drop 244).take 30)
    ((archived24Failures.drop 274).take 29) ((archived24Failures.drop 303).take 29) ((archived24Failures.drop 332).take 28)
    archived24_replay_segment_01 archived24_replay_segment_02
    archived24_replay_segment_03 archived24_replay_segment_04
    archived24_replay_segment_05 archived24_replay_segment_06
    archived24_replay_segment_07 archived24_replay_segment_08
    archived24_replay_segment_09 archived24_replay_segment_10
    archived24_replay_segment_11 archived24_replay_segment_12)

end

section

open OMA.S_oeis_a401119

theorem dimension_twenty_four_exact : a 24=1 :=
  dimension_twenty_four_from_direct_rows archived24_full_kernel_replay

theorem inverse_projection_twenty_four_exact {n d : ℕ} (hn : 0<n) (hdiv : 24∣n)
    (hd : d∈(Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    orbit 24 (d%16777215)=orbit 24 16777214 :=
  unique_subfield_forces_inverse_orbit (by decide) hn (by decide) hdiv dimension_twenty_four_exact hd

theorem inverse_residue_twenty_four_exact {n d : ℕ} (hn : 0<n) (hdiv : 24∣n)
    (hd : d∈(Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    d%16777215∈orbit 24 16777214 := by
  rw [←inverse_projection_twenty_four_exact hn hdiv hd]
  apply Finset.mem_image.mpr
  refine ⟨0,Finset.mem_range.mpr (by decide),?_⟩
  change (2^0*(d%16777215))%16777215=d%16777215
  simp

theorem strictly_above_four_outside_inverse_twenty_four {n d : ℕ}
    (hn : 0<n) (hdiv : 24∣n) (hr : d∈Finset.Icc 1 (2^n-2))
    (hc : Nat.gcd d (2^n-1)=1) (hout : d%16777215∉orbit 24 16777214) :
    4<diffUnif n d := by
  by_contra! hle
  have he : Even n := even_iff_two_dvd.mpr ((by decide : 2∣24).trans hdiv)
  have hp := (Finset.mem_Icc.mp hr).1
  have hu := (diffUnif_four_iff_le_four_of_coprime_even hn he (by omega) hc).mpr hle
  exact hout (inverse_residue_twenty_four_exact hn hdiv (Finset.mem_filter.mpr ⟨hr,hc,hu⟩))

theorem inverse_residue_count_twenty_four : (orbit 24 16777214).card=24 := by decide +kernel

theorem inverse_residue_proportion_twenty_four :
    Nat.totient 16777215=276480*(orbit 24 16777214).card := by
  rw [inverse_residue_count_twenty_four, show 16777215=69615*241 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 69615 241), crt24_modulus_totient]
  decide +kernel

end

end MathFleet.W23.A401119
