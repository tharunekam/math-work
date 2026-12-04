import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.SparseCubicField
import FleetResearch.W23.A401119.SparseCubicArithmetic
import FleetResearch.W23.A401119.SparseCubicChecks
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

def degree36CubicExcluded : Finset ℕ := (degree36CollisionRows.map Prod.fst).toFinset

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

theorem packed36_prime_index {p : ℕ} (hp : p.Prime) (hd : p ∣ 2^36-1) :
    ∃ x : ℕ, (p,x) ∈ packed36OrderChecks := by
  have H {q : ℕ} (hq : q.Prime) (h : p ∣ q) : p=q :=
    ((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one
  have hds : p ∣ 3*(3*(3*(5*(7*(13*(19*(37*(73*(109))))))))) := hd
  simp only [hp.dvd_mul] at hds
  rcases hds with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9
  · obtain rfl := H (by decide : Nat.Prime 3) h0
    exact ⟨87308995,by decide⟩
  · obtain rfl := H (by decide : Nat.Prime 3) h1
    exact ⟨87308995,by decide⟩
  · obtain rfl := H (by decide : Nat.Prime 3) h2
    exact ⟨87308995,by decide⟩
  · obtain rfl := H (by decide : Nat.Prime 5) h3
    exact ⟨36669479917,by decide⟩
  · obtain rfl := H (by decide : Nat.Prime 7) h4
    exact ⟨965678017,by decide⟩
  · obtain rfl := H (by decide : Nat.Prime 13) h5
    exact ⟨13232752273,by decide⟩
  · obtain rfl := H (by decide : Nat.Prime 19) h6
    exact ⟨31379085995,by decide⟩
  · obtain rfl := H (by decide : Nat.Prime 37) h7
    exact ⟨32144270256,by decide⟩
  · obtain rfl := H (by decide : Nat.Prime 73) h8
    exact ⟨54731497092,by decide⟩
  · obtain rfl := H (by decide : Nat.Prime 109) h9
    exact ⟨18815224584,by decide⟩

theorem packed36_model : ∃ z : GaloisField 2 36, z^36=packedValue z 36 119 ∧
    Function.Bijective (fun a : Fin (2^36) => packedValue z 36 a.val) := by
  obtain ⟨z,hz⟩ := packed_model_exists_root_of_frob (n := 36) (red := 119) (by decide) packed36_model_checks.1
  have ho := packed_model_order_of_certificates (by decide : 2≤36) z hz packed36_model_checks.2.1
    (fun p hp hd => by
      obtain ⟨x,hx⟩ := packed36_prime_index hp hd
      exact ⟨x,beq_iff_eq.mp (List.all_eq_true.mp packed36_model_checks.2.2 (p,x) hx)⟩)
  exact ⟨z,hz,packed_model_bijective (by decide) z hz ho⟩

theorem degree36_cubic_excludes {d : ℕ} (hd : d ∈ degree36CubicExcluded) : 4 < diffUnif 36 d := by
  obtain ⟨z,hz,hbij⟩ := packed36_model
  change d ∈ (degree36CollisionRows.map Prod.fst).toFinset at hd
  obtain ⟨p,hp,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
  have h := packed_collision_six z (by decide : 0<36) hz hbij.1 p.2.2
    (List.all_eq_true.mp degree36_collision_checks p hp)
  rw [← he]
  exact lt_of_lt_of_le (by decide : 4<6) h

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem difference_frobenius (d k : ℕ) (a x : K) :
    (x + a) ^ (2 ^ k * d) + x ^ (2 ^ k * d) =
      iterateFrobenius K 2 k ((x + a) ^ d + x ^ d) := by
  rw [map_add]
  simp only [iterateFrobenius_def, ← pow_mul, Nat.mul_comm d]

theorem differenceFiber_frobenius (d k : ℕ) (a b : K) :
    differenceFiber (2 ^ k * d) a (iterateFrobenius K 2 k b) =
      differenceFiber d a b := by
  ext x
  change (x + a) ^ (2 ^ k * d) + x ^ (2 ^ k * d) =
      iterateFrobenius K 2 k b ↔ (x + a) ^ d + x ^ d = b
  rw [difference_frobenius]
  exact (iterateFrobenius K 2 k).injective.eq_iff

theorem diffUnif_frobenius (n d k : ℕ) :
    OMA.S_oeis_a401119.diffUnif n (2 ^ k * d) =
      OMA.S_oeis_a401119.diffUnif n d := by
  have hsurj : Function.Surjective (iterateFrobenius (GaloisField 2 n) 2 k) :=
    Finite.injective_iff_surjective.mp
      (iterateFrobenius (GaloisField 2 n) 2 k).injective
  unfold OMA.S_oeis_a401119.diffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    obtain ⟨c, rfl⟩ := hsurj b
    exact ⟨a, ha, c, congrArg Set.ncard (differenceFiber_frobenius d k a c)⟩
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨a, ha, iterateFrobenius (GaloisField 2 n) 2 k b,
      (congrArg Set.ncard (differenceFiber_frobenius d k a b)).symm⟩

end

section

open OMA.S_oeis_a401119

theorem orbit_mod_base (n d : ℕ) :
    orbit n (d % (2 ^ n - 1)) = orbit n d := by
  simp only [orbit, Nat.mul_mod, Nat.mod_mod]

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

theorem admissible_cubic_at_thirtysix_aux {i j k : ℕ} (hij : i ≤ j) (hik : i ≤ k)
    (hj : j < 36) (hk : k < 36)
    (hd : 2^i+2^j+2^k ∈ (Finset.Icc 1 (2^36-2)).filter
      (fun s => Nat.gcd s (2^36-1)=1 ∧ diffUnif 36 s=4)) :
    orbit 36 (2^i+2^j+2^k)=orbit 36 262657 := by
  let w:=1+2^(j-i)+2^(k-i)
  have rep : 2^i+2^j+2^k=2^i*w := by
    dsimp [w]
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,←pow_add,←pow_add,
      show i+(j-i)=j by omega,show i+(k-i)=k by omega]
  obtain ⟨hr,hc,hf⟩ := Finset.mem_filter.mp hd
  obtain ⟨_,hi⟩ := Finset.mem_Icc.mp hr
  have hpos : 0 < (2:ℕ)^i := by positivity
  have hle : w ≤ 2^i+2^j+2^k := by
    rw [rep]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right w hpos
  have hwpos : 0 < w := by dsimp [w]; omega
  have hwmem : w ∈ Finset.Icc 1 (2^36-2) := Finset.mem_Icc.mpr ⟨hwpos,hle.trans hi⟩
  have hwcop : Nat.Coprime w (2^36-1) := by
    rw [rep] at hc
    exact (Nat.coprime_mul_iff_left.mp hc).2
  have hwfour : diffUnif 36 w=4 := by rwa [rep,diffUnif_frobenius] at hf
  have hw12:=cubic_twelve_sparse_projection (a:=j-i) (b:=k-i) (by omega) (by omega) hwcop hwfour
  have cover := cubic_thirtysix_index_cover ⟨j-i,by omega⟩ ⟨k-i,by omega⟩ hwmem hw12 hwcop
  obtain ⟨s,hs,hsw⟩ := Finset.mem_biUnion.mp cover
  obtain ⟨hspos,hscop⟩:=cubic_thirtysix_seeds_units s hs
  have hs4 : diffUnif 36 s=4 :=
    (diffUnif_eq_of_mem_orbit (by decide : 2 ≤ 36) hscop hspos hsw).symm.trans hwfour
  have hseed : s=262657 := by
    rcases cubic_thirtysix_seed_cases hs with e|e
    · exact e
    · have heq : degree36CubicExcluded = ([521,262153,2097161,1073741833,32833,134217793] : List ℕ).toFinset := by decide +kernel
      have hn := degree36_cubic_excludes (d:=s) (by rw [heq]; exact List.mem_toFinset.mpr e)
      omega
  have hrotation : 2^i+2^j+2^k ∈ orbit 36 w := by
    refine Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),?_⟩
    rw [←rep,Nat.mod_eq_of_lt (by omega)]
  exact (orbit_eq_of_mem (by decide) hrotation).trans ((orbit_eq_of_mem (by decide) hsw).trans
    (congrArg (orbit 36) hseed))

theorem only_bracken_cubic_at_thirtysix {i j k : ℕ} (hi : i < 36) (hj : j < 36) (hk : k < 36)
    (hd : 2^i+2^j+2^k ∈ (Finset.Icc 1 (2^36-2)).filter
      (fun s => Nat.gcd s (2^36-1)=1 ∧ diffUnif 36 s=4)) :
    orbit 36 (2^i+2^j+2^k)=orbit 36 262657 := by
  by_cases hij : i ≤ j
  · by_cases hik : i ≤ k
    · exact admissible_cubic_at_thirtysix_aux hij hik hj hk hd
    · have e : 2^i+2^j+2^k=2^k+2^i+2^j := by ac_rfl
      rw [e] at hd ⊢
      exact admissible_cubic_at_thirtysix_aux (by omega) (by omega) hi hj hd
  · by_cases hjk : j ≤ k
    · have e : 2^i+2^j+2^k=2^j+2^i+2^k := by ac_rfl
      rw [e] at hd ⊢
      exact admissible_cubic_at_thirtysix_aux (by omega) hjk hi hk hd
    · have e : 2^i+2^j+2^k=2^k+2^i+2^j := by ac_rfl
      rw [e] at hd ⊢
      exact admissible_cubic_at_thirtysix_aux (by omega) (by omega) hi hj hd

end

end MathFleet.W23.A401119
