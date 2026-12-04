import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Phi25Word
import FleetResearch.W23.A401119.OddDescent
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

variable {K : Type*} [Field K]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem phi25_short_left_table (ι : ZMod 2 →+* K) (z : K) (hz : z^20=1+z^5+z^10+z^15) :
    (phi25WordVal ι z 1122)^16 = phi25WordVal ι z 3170 ∧
    (phi25WordVal ι z 1122)^343 = phi25WordVal ι z 303113 ∧
    (phi25WordVal ι z 1122)^373 = phi25WordVal ι z 304137 ∧
    (phi25WordVal ι z 1122)^853 = phi25WordVal ι z 271369 ∧
    (phi25WordVal ι z 1122)^1039 = phi25WordVal ι z 17968 ∧
    (phi25WordVal ι z 1122)^8525 = phi25WordVal ι z 1 := by
  have p1 : (phi25WordVal ι z 1122)^1 = phi25WordVal ι z 1122 := pow_one _
  have p2 := phi25_pow_step ι z hz 1122 1122 1122 36901 1 1 p1 p1 (by decide +kernel)
  have p4 := phi25_pow_step ι z hz 1122 36901 36901 542241 2 2 p2 p2 (by decide +kernel)
  have p8 := phi25_pow_step ι z hz 1122 542241 542241 303144 4 4 p4 p4 (by decide +kernel)
  have p16 := phi25_pow_step ι z hz 1122 303144 303144 3170 8 8 p8 p8 (by decide +kernel)
  have p32 := phi25_pow_step ι z hz 1122 3170 3170 164001 16 16 p16 p16 (by decide +kernel)
  have p64 := phi25_pow_step ι z hz 1122 164001 164001 17953 32 32 p32 p32 (by decide +kernel)
  have p128 := phi25_pow_step ι z hz 1122 17953 17953 294952 64 64 p64 p64 (by decide +kernel)
  have p256 := phi25_pow_step ι z hz 1122 294952 294952 3168 128 128 p128 p128 (by decide +kernel)
  have p512 := phi25_pow_step ι z hz 1122 3168 3168 164005 256 256 p256 p256 (by decide +kernel)
  have p1024 := phi25_pow_step ι z hz 1122 164005 164005 17969 512 512 p512 p512 (by decide +kernel)
  have p2048 := phi25_pow_step ι z hz 1122 17969 17969 295208 1024 1024 p1024 p1024 (by decide +kernel)
  have p4096 := phi25_pow_step ι z hz 1122 295208 295208 68704 2048 2048 p2048 p2048 (by decide +kernel)
  have p8192 := phi25_pow_step ι z hz 1122 68704 68704 163877 4096 4096 p4096 p4096 (by decide +kernel)
  have p5 := phi25_pow_step ι z hz 1122 1122 542241 114706 1 4 p1 p4 (by decide +kernel)
  have p69 := phi25_pow_step ι z hz 1122 114706 17953 557827 5 64 p5 p64 (by decide +kernel)
  have p325 := phi25_pow_step ι z hz 1122 557827 3168 917184 69 256 p69 p256 (by decide +kernel)
  have p341 := phi25_pow_step ι z hz 1122 3170 917184 8192 16 325 p16 p325 (by decide +kernel)
  have p7 := phi25_pow_step ι z hz 1122 36901 114706 486919 2 5 p2 p5 (by decide +kernel)
  have p15 := phi25_pow_step ι z hz 1122 486919 303144 647081 7 8 p7 p8 (by decide +kernel)
  have p333 := phi25_pow_step ι z hz 1122 303144 917184 732827 8 325 p8 p325 (by decide +kernel)
  have p343 := phi25_pow_step ι z hz 1122 36901 8192 303113 2 341 p2 p341 (by decide +kernel)
  have p373 := phi25_pow_step ι z hz 1122 164001 8192 304137 32 341 p32 p341 (by decide +kernel)
  have p853 := phi25_pow_step ι z hz 1122 8192 164005 271369 341 512 p341 p512 (by decide +kernel)
  have p1039 := phi25_pow_step ι z hz 1122 647081 17969 17968 15 1024 p15 p1024 (by decide +kernel)
  have p8525 := phi25_pow_step ι z hz 1122 732827 163877 1 333 8192 p333 p8192 (by decide +kernel)
  exact ⟨p16, p343, p373, p853, p1039, p8525⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem phi25_short_right_table (ι : ZMod 2 →+* K) (z : K) (hz : z^20=1+z^5+z^10+z^15) :
    (phi25WordVal ι z 1123)^343 = phi25WordVal ι z 304137 ∧
    (phi25WordVal ι z 1123)^373 = phi25WordVal ι z 271369 ∧
    (phi25WordVal ι z 1123)^853 = phi25WordVal ι z 303144 ∧
    (phi25WordVal ι z 1123)^1039 = phi25WordVal ι z 50736 ∧
    (phi25WordVal ι z 1123)^8525 = phi25WordVal ι z 1 := by
  have p1 : (phi25WordVal ι z 1123)^1 = phi25WordVal ι z 1123 := pow_one _
  have p2 := phi25_pow_step ι z hz 1123 1123 1123 36900 1 1 p1 p1 (by decide +kernel)
  have p4 := phi25_pow_step ι z hz 1123 36900 36900 542240 2 2 p2 p2 (by decide +kernel)
  have p8 := phi25_pow_step ι z hz 1123 542240 542240 303145 4 4 p4 p4 (by decide +kernel)
  have p16 := phi25_pow_step ι z hz 1123 303145 303145 3171 8 8 p8 p8 (by decide +kernel)
  have p32 := phi25_pow_step ι z hz 1123 3171 3171 164000 16 16 p16 p16 (by decide +kernel)
  have p64 := phi25_pow_step ι z hz 1123 164000 164000 17952 32 32 p32 p32 (by decide +kernel)
  have p128 := phi25_pow_step ι z hz 1123 17952 17952 294953 64 64 p64 p64 (by decide +kernel)
  have p256 := phi25_pow_step ι z hz 1123 294953 294953 3169 128 128 p128 p128 (by decide +kernel)
  have p512 := phi25_pow_step ι z hz 1123 3169 3169 164004 256 256 p256 p256 (by decide +kernel)
  have p1024 := phi25_pow_step ι z hz 1123 164004 164004 17968 512 512 p512 p512 (by decide +kernel)
  have p2048 := phi25_pow_step ι z hz 1123 17968 17968 295209 1024 1024 p1024 p1024 (by decide +kernel)
  have p4096 := phi25_pow_step ι z hz 1123 295209 295209 68705 2048 2048 p2048 p2048 (by decide +kernel)
  have p8192 := phi25_pow_step ι z hz 1123 68705 68705 163876 4096 4096 p4096 p4096 (by decide +kernel)
  have p5 := phi25_pow_step ι z hz 1123 1123 542240 623184 1 4 p1 p4 (by decide +kernel)
  have p69 := phi25_pow_step ι z hz 1123 623184 17952 819808 5 64 p5 p64 (by decide +kernel)
  have p325 := phi25_pow_step ι z hz 1123 819808 3169 261888 69 256 p69 p256 (by decide +kernel)
  have p341 := phi25_pow_step ι z hz 1123 3171 261888 262144 16 325 p16 p325 (by decide +kernel)
  have p7 := phi25_pow_step ι z hz 1123 36900 623184 771405 2 5 p2 p5 (by decide +kernel)
  have p15 := phi25_pow_step ι z hz 1123 771405 303145 456547 7 8 p7 p8 (by decide +kernel)
  have p333 := phi25_pow_step ι z hz 1123 303145 261888 254014 8 325 p8 p325 (by decide +kernel)
  have p343 := phi25_pow_step ι z hz 1123 36900 262144 304137 2 341 p2 p341 (by decide +kernel)
  have p373 := phi25_pow_step ι z hz 1123 164000 262144 271369 32 341 p32 p341 (by decide +kernel)
  have p853 := phi25_pow_step ι z hz 1123 262144 164004 303144 341 512 p341 p512 (by decide +kernel)
  have p1039 := phi25_pow_step ι z hz 1123 456547 17968 50736 15 1024 p15 p1024 (by decide +kernel)
  have p8525 := phi25_pow_step ι z hz 1123 254014 163876 1 333 8192 p333 p8192 (by decide +kernel)
  exact ⟨p343, p373, p853, p1039, p8525⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem phi25_small_output_1024 (ι : ZMod 2 →+* K) (z : K) (hz : z^20=1+z^5+z^10+z^15) :
    (phi25WordVal ι z 1024)^16 = phi25WordVal ι z 1024 := by
  have p1 : (phi25WordVal ι z 1024)^1 = phi25WordVal ι z 1024 := pow_one _
  have p2 := phi25_pow_step ι z hz 1024 1024 1024 33825 1 1 p1 p1 (by decide +kernel)
  have p4 := phi25_pow_step ι z hz 1024 33825 33825 32768 2 2 p2 p2 (by decide +kernel)
  have p8 := phi25_pow_step ι z hz 1024 32768 32768 32 4 4 p4 p4 (by decide +kernel)
  have p16 := phi25_pow_step ι z hz 1024 32 32 1024 8 8 p8 p8 (by decide +kernel)
  exact p16

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem phi25_small_output_32768 (ι : ZMod 2 →+* K) (z : K) (hz : z^20=1+z^5+z^10+z^15) :
    (phi25WordVal ι z 32768)^16 = phi25WordVal ι z 32768 := by
  have p1 : (phi25WordVal ι z 32768)^1 = phi25WordVal ι z 32768 := pow_one _
  have p2 := phi25_pow_step ι z hz 32768 32768 32768 32 1 1 p1 p1 (by decide +kernel)
  have p4 := phi25_pow_step ι z hz 32768 32 32 1024 2 2 p2 p2 (by decide +kernel)
  have p8 := phi25_pow_step ι z hz 32768 1024 1024 33825 4 4 p4 p4 (by decide +kernel)
  have p16 := phi25_pow_step ι z hz 32768 33825 33825 32768 8 8 p8 p8 (by decide +kernel)
  exact p16

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem phi25_small_output_33825 (ι : ZMod 2 →+* K) (z : K) (hz : z^20=1+z^5+z^10+z^15) :
    (phi25WordVal ι z 33825)^16 = phi25WordVal ι z 33825 := by
  have p1 : (phi25WordVal ι z 33825)^1 = phi25WordVal ι z 33825 := pow_one _
  have p2 := phi25_pow_step ι z hz 33825 33825 33825 32768 1 1 p1 p1 (by decide +kernel)
  have p4 := phi25_pow_step ι z hz 33825 32768 32768 32 2 2 p2 p2 (by decide +kernel)
  have p8 := phi25_pow_step ι z hz 33825 32 32 1024 4 4 p4 p4 (by decide +kernel)
  have p16 := phi25_pow_step ι z hz 33825 1024 1024 33825 8 8 p8 p8 (by decide +kernel)
  exact p16

theorem phi25_short_witness_chart [CharP K 2] (ι : ZMod 2 →+* K) (z : K) (hz : z^20=1+z^5+z^10+z^15) :
    ∃ x : K, x^8525=1 ∧ (x+1)^8525=1 ∧ x^16≠x ∧
    ∀ r : ℕ, (r=343 ∨ r=373 ∨ r=853 ∨ r=1039) →
      ((x+1)^r+x^r)^16=(x+1)^r+x^r := by
  let V := phi25WordVal ι z
  obtain ⟨h16, a343, a373, a853, a1039, al⟩ := phi25_short_left_table ι z hz
  obtain ⟨b343, b373, b853, b1039, bl⟩ := phi25_short_right_table ι z hz
  have ha : V 1122 + 1 = V 1123 := by
    calc
      _ = V 1122 + V 1 := congrArg (V 1122 + ·) (phi25Word_one ι z).symm
      _ = _ := phi25_add_words ι z 1122 1 1123 (by decide +kernel)
  refine ⟨V 1122, al.trans (phi25Word_one ι z), ?_, ?_, ?_⟩
  · rw [ha]
    exact bl.trans (phi25Word_one ι z)
  · intro h
    exact phi25_ne_words ι z hz 3170 1122 2048 16384 (by decide +kernel)
      (by decide +kernel) (h16.symm.trans h)
  · intro r hr
    rcases hr with h | h | h | h
    · subst r
      rw [ha, b343, a343, phi25_add_words ι z 304137 303113 1024 (by decide +kernel)]
      exact phi25_small_output_1024 ι z hz
    · subst r
      rw [ha, b373, a373, phi25_add_words ι z 271369 304137 32768 (by decide +kernel)]
      exact phi25_small_output_32768 ι z hz
    · subst r
      rw [ha, b853, a853, phi25_add_words ι z 303144 271369 33825 (by decide +kernel)]
      exact phi25_small_output_33825 ι z hz
    · subst r
      rw [ha, b1039, a1039, phi25_add_words ι z 50736 17968 32768 (by decide +kernel)]
      exact phi25_small_output_32768 ι z hz

def phi25ShortRep (i : Fin 4) : ℕ := ![343, 373, 853, 1039] i

def phi25ShortCode (p : Fin 4 × Fin 20) : ℕ := (phi25ShortRep p.1 * 2^p.2.val) % 8525

def phi25ShortResidues : Finset ℕ := Finset.univ.image phi25ShortCode

set_option maxRecDepth 3000 in
theorem phi25_short_residues_card : phi25ShortResidues.card = 80 := by decide +kernel

theorem phi25_short_period_excludes {n d : ℕ} (hn : n ≠ 0) (ht : 20 ∣ n)
    (hd : d % 8525 ∈ phi25ShortResidues) : 4 < diffUnif n d := by
  change d % 1048575 ∈ (Finset.univ : Finset ((↥phi25ShortResidues) × Fin 123)).image phi25ExpandedCode at hd
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (f := phi25ExpandedCode) hd
  obtain ⟨z, _, hphi⟩ := exists_phi25_root
  have hz : z^20=1+z^5+z^10+z^15 := by
    apply CharTwo.add_eq_zero.mp
    linear_combination hphi
  let ι := algebraMap (ZMod 2) (GaloisField 2 20)
  obtain ⟨x, hx, hx1, hout, hall⟩ := phi25_short_witness_chart ι z hz
  have hrep : ∀ i : Fin 4, phi25ShortRep i=343 ∨ phi25ShortRep i=373 ∨
      phi25ShortRep i=853 ∨ phi25ShortRep i=1039 := by decide +kernel
  have hc : Nat.ModEq 8525 d (phi25ShortRep p.1 * 2^p.2.val) := hp.symm
  exact odd_witness_period_exclusion (t := 20) (e := 4) (m := 5)
    (by decide) hn ht (by decide) (by decide) x _ hx hx1
    (hall _ (hrep p.1)) rfl hout hc

theorem phi25_short_code_lt {a : ℕ} (ha : a ∈ phi25ShortResidues) : a < 8525 := by
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp ha
  rw [← hp]
  exact Nat.mod_lt _ (by decide)

def phi25ExpandedCode (p : (↥phi25ShortResidues) × Fin 123) : ℕ :=
  p.1.val + 8525 * p.2.val

theorem phi25_expanded_code_injective : Function.Injective phi25ExpandedCode := by
  rintro ⟨⟨a,ha⟩,b⟩ ⟨⟨c,hc⟩,d⟩ h
  change a + 8525 * b.val = c + 8525 * d.val at h
  have hal := phi25_short_code_lt ha
  have hcl := phi25_short_code_lt hc
  have hbd : b.val = d.val := by omega
  have hac : a = c := by omega
  exact Prod.ext (Subtype.ext hac) (Fin.ext hbd)

def phi25ExpandedResidues : Finset ℕ := Finset.univ.image phi25ExpandedCode

theorem phi25_expanded_residues_card : phi25ExpandedResidues.card = 9840 := by
  calc
    _ = Fintype.card ((↥phi25ShortResidues) × Fin 123) :=
      (Finset.card_image_of_injective _ phi25_expanded_code_injective).trans Finset.card_univ
    _ = _ := by simp [phi25_short_residues_card]

set_option maxRecDepth 8000 in
theorem phi25_expanded_period_excludes {n d : ℕ} (hn : n ≠ 0) (ht : 20 ∣ n)
    (hd : d % 1048575 ∈ phi25ExpandedResidues) : 4 < diffUnif n d := by
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hd
  apply phi25_short_period_excludes hn ht
  have hv : phi25ExpandedCode p % 8525 = p.1.val := by
    have hl := phi25_short_code_lt p.1.property
    change (p.1.val + 8525 * p.2.val) % 8525 = p.1.val
    omega
  rw [← Nat.mod_mod_of_dvd d (by decide : 8525 ∣ 1048575), ← hp, hv]
  exact p.1.property

end MathFleet.W23.A401119
