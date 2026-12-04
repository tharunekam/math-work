import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.ThirtySixTransport
import FleetResearch.W23.A401119.ThirtySixProjection
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem twelve_reduction_table : ∀ d : Fin 4095, twelveReducedIntegerTest d.val := by
  unfold twelveReducedIntegerTest
  decide +kernel

theorem twelve_reduced_unit_cover (d : ℕ) (hd : d < 4095) (hu : d.gcd 4095 = 1) :
    (∃ j < 3, d%7 = 2^j) ∨ (∃ j < 4, d%15 = 2^j) ∨ (∃ j < 6, d%63 = 2^j) ∨
    orbit 12 d ∈ twelvePositiveOrbits ∨
    ∃ r ∈ twelveClassReps, ∃ j < 12, d = (2^j*r)%4095 ∨ (d*r)%4095=2^j := by
  obtain h := twelve_reduction_table ⟨d,hd⟩
  change twelveReducedIntegerTest d at h
  let c := twelveReductionCode d
  change (if c=0 then _ else _) at h
  split at h
  next => exact (h hu).elim
  next h0 =>
    split at h
    next h4 => exact Or.inl ⟨c-1, by change c < 4 at h4; omega, h⟩
    next hc4 =>
      split at h
      next h8 => exact Or.inr (Or.inl ⟨c-4, by change c < 8 at h8; omega, h⟩)
      next hc8 =>
        split at h
        next h14 => exact Or.inr (Or.inr (Or.inl ⟨c-8, by change c < 14 at h14; omega, h⟩))
        next hc14 =>
          split at h
          next h38 => exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          next hc38 =>
            obtain ⟨hk,hr⟩ := h
            let k := (c-38)/12
            let j := (c-38)%12
            have hkr : twelveClassReps.getD k 0 ∈ twelveClassReps := by
              rw [List.getD_eq_getElem _ _ hk]
              exact List.getElem_mem _
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,hkr,j,Nat.mod_lt _ (by decide),hr⟩)))

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem differenceFiber_zero_eq_empty_of_injective (d : ℕ)
    (hinj : Function.Injective (fun x : K => x ^ d)) (a : K) (ha : a ≠ 0) :
    differenceFiber d a 0 = ∅ := by
  ext x
  constructor
  · intro hx
    have heq : (x + a) ^ d = x ^ d := CharTwo.add_eq_zero.mp hx
    have hxa : x + a = x := hinj heq
    have ha0 : a = 0 := add_left_cancel (hxa.trans (add_zero x).symm)
    exact (ha ha0).elim
  · intro hx
    exact hx.elim

def inversePowerFiberEquiv (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x)
    (hrev : ∀ x : K, (x ^ e) ^ d = x) (a b : K) :
    differenceFiber d a b ≃ differenceFiber e b a where
  toFun x := by
    refine ⟨(x : K) ^ d, ?_⟩
    change ((x : K) ^ d + b) ^ e + ((x : K) ^ d) ^ e = a
    have hs : (x : K) ^ d + b = ((x : K) + a) ^ d :=
      (add_comm _ _).trans (CharTwo.add_eq_iff_eq_add.mp x.property).symm
    rw [hs, hinv, hinv]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  invFun y := by
    refine ⟨(y : K) ^ e, ?_⟩
    change ((y : K) ^ e + a) ^ d + ((y : K) ^ e) ^ d = b
    have hs : (y : K) ^ e + a = ((y : K) + b) ^ e :=
      (add_comm _ _).trans (CharTwo.add_eq_iff_eq_add.mp y.property).symm
    rw [hs, hrev, hrev]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  left_inv := by
    intro x
    apply Subtype.ext
    exact hinv (x : K)
  right_inv := by
    intro y
    apply Subtype.ext
    exact hrev (y : K)

omit [CharP K 2] in
theorem power_injective_of_inverse (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x) :
    Function.Injective (fun x : K => x ^ d) := by
  intro x y h
  have hh := congrArg (fun z : K => z ^ e) h
  simpa only [hinv] using hh

theorem diffUnif_le_of_power_inverse (n d e : ℕ)
    (hinv : ∀ x : GaloisField 2 n, (x ^ d) ^ e = x)
    (hrev : ∀ x : GaloisField 2 n, (x ^ e) ^ d = x) :
    OMA.S_oeis_a401119.diffUnif n d ≤ OMA.S_oeis_a401119.diffUnif n e := by
  apply csSup_le
  · exact ⟨(differenceFiber d (1 : GaloisField 2 n) 0).ncard,
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    by_cases hb : b = 0
    · subst b
      change (differenceFiber d a 0).ncard ≤ _
      rw [differenceFiber_zero_eq_empty_of_injective d
        (power_injective_of_inverse d e hinv) a ha, Set.ncard_empty]
      exact Nat.zero_le _
    · calc
        (differenceFiber d a b).ncard = (differenceFiber e b a).ncard :=
          Set.ncard_congr' (inversePowerFiberEquiv d e hinv hrev a b)
        _ ≤ OMA.S_oeis_a401119.diffUnif n e :=
          ncard_differenceFiber_le_diffUnif n e b a hb

theorem diffUnif_eq_of_power_inverse (n d e : ℕ)
    (hinv : ∀ x : GaloisField 2 n, (x ^ d) ^ e = x)
    (hrev : ∀ x : GaloisField 2 n, (x ^ e) ^ d = x) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e :=
  le_antisymm (diffUnif_le_of_power_inverse n d e hinv hrev)
    (diffUnif_le_of_power_inverse n e d hrev hinv)

theorem power_comp_mod_inverse (n d e : ℕ) (hn : n ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : (d * e) % (2 ^ n - 1) = 1)
    (x : GaloisField 2 n) :
    (x ^ d) ^ e = x := by
  calc
    (x ^ d) ^ e = x ^ (d * e) := (pow_mul x d e).symm
    _ = x ^ ((d * e) % (2 ^ n - 1)) :=
      galoisField_pow_mod n (d * e) hn (Nat.mul_ne_zero hd he) (by omega) x
    _ = x := by rw [hde, pow_one]

theorem diffUnif_eq_of_mod_inverse (n d e : ℕ) (hn : n ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : (d * e) % (2 ^ n - 1) = 1) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e := by
  apply diffUnif_eq_of_power_inverse n d e
  · exact power_comp_mod_inverse n d e hn hd he hde
  · apply power_comp_mod_inverse n e d hn he hd
    simpa only [Nat.mul_comm e d] using hde

theorem diffUnif_shift_mod (n d k : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : (2 ^ k * d) % (2 ^ n - 1) ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n ((2 ^ k * d) % (2 ^ n - 1)) =
      OMA.S_oeis_a401119.diffUnif n d := by
  calc
    OMA.S_oeis_a401119.diffUnif n ((2 ^ k * d) % (2 ^ n - 1)) =
        OMA.S_oeis_a401119.diffUnif n (2 ^ k * d) :=
      (diffUnif_mod n (2 ^ k * d) hn
        (Nat.mul_ne_zero (pow_ne_zero k (by decide)) hd) hr).symm
    _ = OMA.S_oeis_a401119.diffUnif n d := diffUnif_frobenius n d k

end

section

open OMA.S_oeis_a401119

theorem twelve_symmetry_preserves_du {d r j : ℕ} (hd : d ≠ 0) (hr : r ≠ 0) (hj : j < 12)
    (h : d = (2^j*r)%4095 ∨ (d*r)%4095 = 2^j) : diffUnif 12 d = diffUnif 12 r := by
  rcases h with h | h
  · rw [h] at hd ⊢
    exact diffUnif_shift_mod 12 r j (by decide) hr hd
  · have hs : j + (12-j) = 12 := by omega
    have hp : (d*(2^(12-j)*r))%4095 = 1 := by
      calc
        (d*(2^(12-j)*r))%4095 = ((d*r)*2^(12-j))%4095 := by ac_rfl
        _ = (((d*r)%4095)*2^(12-j))%4095 := (Nat.mod_mul_mod _ _ _).symm
        _ = 1 := by rw [h, ←pow_add, hs]; decide
    exact (diffUnif_eq_of_mod_inverse 12 d (2^(12-j)*r) (by decide) hd
      (Nat.mul_ne_zero (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hr) hp).trans
        (diffUnif_frobenius 12 r (12-j))

theorem twelve_unit_orbit_of_residual_exclusions
    (hex : ∀ r ∈ twelveClassReps, 4 < diffUnif 12 r) {d : ℕ}
    (hd : d ∈ Finset.Icc 1 4094) (hu : d.gcd 4095=1) (hf : diffUnif 12 d=4) :
    orbit 12 d ∈ twelvePositiveOrbits := by
  have hh := Finset.mem_Icc.mp hd
  have hd0 : d ≠ 0 := by omega
  obtain h | h | h | h | h := twelve_reduced_unit_cover d (by omega) hu
  · obtain ⟨j,_,hj⟩ := h
    have hb := frobenius_subfield_obstruction (t:=3) (n:=12) (d:=d) (j:=j)
      (by decide) (by decide) (by decide) hd0 hj
    omega
  · obtain ⟨j,_,hj⟩ := h
    have hb := frobenius_subfield_obstruction (t:=4) (n:=12) (d:=d) (j:=j)
      (by decide) (by decide) (by decide) hd0 hj
    omega
  · obtain ⟨j,_,hj⟩ := h
    have hb := frobenius_subfield_obstruction (t:=6) (n:=12) (d:=d) (j:=j)
      (by decide) (by decide) (by decide) hd0 hj
    omega
  · exact h
  · obtain ⟨r,hr,j,hj,he⟩ := h
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact (by decide : 0 ∉ twelveClassReps) hr
    have hb := hex r hr
    rw [← twelve_symmetry_preserves_du hd0 hr0 hj he,hf] at hb
    omega

theorem admissible_reduction_at_twelve {n d : ℕ} (hn : 0 < n) (h12 : 12 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun i => Nat.gcd i (2^n-1)=1 ∧ diffUnif n i=4)) :
    orbit 12 (d%4095) ∈ twelvePositiveOrbits := by
  have h := even_subfield_admissible_residue (t:=12) (by decide) hn (by decide) h12 hd
  obtain ⟨hr,hc,hf⟩ := Finset.mem_filter.mp h
  exact twelve_unit_orbit_of_residual_exclusions twelve_residual_exclusions hr hc hf

def twelveAllowedResidues : Finset ℕ :=
  ([73, 146, 292, 521, 577, 584, 731, 1042, 1154, 1168, 1462, 1627, 1739, 1753, 2047, 2084, 2308, 2336, 2413, 2861, 2917, 2924, 3071, 3254, 3478, 3506, 3583, 3839, 3967, 4031, 4063, 4079, 4087, 4091, 4093, 4094] : List ℕ).toFinset

theorem twelve_allowed_residues_as_orbits :
    twelveAllowedResidues = (orbit 12 73 ∪ orbit 12 731) ∪ orbit 12 2047 := by
  decide +kernel

theorem admissible_mod4095_mem_explicit {n d : ℕ} (hn : 0 < n) (h12 : 12 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun i => Nat.gcd i (2^n-1)=1 ∧ diffUnif n i=4)) :
    d % 4095 ∈ twelveAllowedResidues := by
  have ho := admissible_reduction_at_twelve hn h12 hd
  have hself : d % 4095 ∈ orbit 12 (d % 4095) := by
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by decide), ?_⟩
    change (2 ^ (0 : ℕ) * (d % 4095)) % 4095 = d % 4095
    simp
  rw [twelve_allowed_residues_as_orbits]
  simp only [twelvePositiveOrbits, Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with h | h | h
  · rw [h] at hself
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hself)))
  · rw [h] at hself
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hself)))
  · rw [h] at hself
    exact Finset.mem_union.mpr (Or.inr hself)

def cubicThirtySixSeeds : Finset ℕ :=
  ([521,262153,2097161,1073741833,32833,134217793,262657] : List ℕ).toFinset

def cubicThirtySixTwelve : Finset ℕ :=
  ([73,146,292,521,577,584,731,1042,1154,1168,1462,1627,1739,1753,2047,2084,2308,2336,
    2413,2861,2917,2924,3071,3254,3478,3506,3583,3839,3967,4031,4063,4079,4087,4091,4093,4094]
    : List ℕ).toFinset

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem cubic_thirtysix_index_cover : ∀ i j : Fin 36,
    1 + 2^i.val + 2^j.val ∈ Finset.Icc 1 (2^36-2) →
    (1 + 2^i.val + 2^j.val) % 4095 ∈ cubicThirtySixTwelve →
    Nat.gcd (1 + 2^i.val + 2^j.val) (2^36-1)=1 →
    1 + 2^i.val + 2^j.val ∈ cubicThirtySixSeeds.biUnion (orbit 36) := by
  decide +kernel

theorem cubic_thirtysix_seed_cases {s : ℕ} (hs : s ∈ cubicThirtySixSeeds) :
    s=262657 ∨ s∈([521,262153,2097161,1073741833,32833,134217793] : List ℕ) := by
  simpa [cubicThirtySixSeeds,or_comm,or_left_comm,or_assoc] using hs

theorem cubic_thirtysix_seeds_units :
    ∀ s ∈ cubicThirtySixSeeds, 0 < s ∧ Nat.gcd s (2^36-1)=1 := by decide +kernel

def degree36CollisionRows : List (ℕ × ℕ × List ℕ) :=
  [(521,62369419446,[1218139102,9247017304,59667200152]),
    (262153,6572793777,[64131932152,50666180985,41951206928]),
    (2097161,34728531648,[1505130526,14297536724,38448577185]),
    (1073741833,36627045616,[18502940738,2024126318,12984146520]),
    (32833,50598802920,[1218139102,9247017304,59667200152]),
    (134217793,46804008874,[18502940738,2024126318,12984146520])]

def degree36CubicExcluded : Finset ℕ := (degree36CollisionRows.map Prod.fst).toFinset

end

section

variable {R : Type*} [CommRing R]

def packedX (w red a : ℕ) : ℕ :=
  ((a*2) ^^^ (if (a*2).testBit w then red else 0)) % 2^w

def packedMulAux (w red a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, b => (if b.testBit 0 then a else 0) ^^^ packedX w red (packedMulAux w red a k (b/2))

def packedMul (w red a b : ℕ) : ℕ := packedMulAux w red a w b % 2^w

def packedPow (w red a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, d =>
    let p := packedPow w red a k (d/2)
    let sq := packedMul w red p p
    if d % 2 = 1 then packedMul w red sq a else sq

end

section

open OMA.S_oeis_a401119

def packedDifference (w red k d x : ℕ) : ℕ :=
  (packedPow w red (x ^^^ 1) k d) ^^^ (packedPow w red x k d)

def packedPairInputs (xs : List ℕ) : List ℕ := xs.flatMap (fun x => [x, x ^^^ 1])

def packedCollisionCheck (w red k d b : ℕ) (xs : List ℕ) : Bool :=
  decide (d < 2^k) && (((packedPairInputs xs).toFinset.card == 6) &&
    xs.all (fun x => decide (x < 2^w) && (decide ((x ^^^ 1) < 2^w) &&
      (packedDifference w red k d x == b))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem degree36_collision_checks :
    degree36CollisionRows.all (fun p => packedCollisionCheck 36 119 36 p.1 p.2.1 p.2.2)=true := by
  decide +kernel

def packed36OrderChecks : List (ℕ × ℕ) :=
  [(3,87308995),(5,36669479917),(7,965678017),(13,13232752273),(19,31379085995),(37,32144270256),(73,54731497092),(109,18815224584)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem packed36_model_checks :
    packedPow 36 119 2 37 (2^36)=2 ∧
    packedPow 36 119 2 36 (2^36-1)=1 ∧
    packed36OrderChecks.all (fun pt =>
      packedMul 36 119 ((packedPow 36 119 2 36 ((2^36-1)/pt.1)) ^^^ 1) pt.2 == 1) = true := by
  decide +kernel

end

end MathFleet.W23.A401119
