import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.PackedPrimitive
import Mathlib

/-! Six normalized cubic exclusions in degree 36. Reduction word 119 means
X^36 = X^6+X^5+X^4+X^2+X+1. The six tuples are exactly the successful rows
from the archived degree36.out, one representative from each partner pair.
The seventh row contains no witness and plays no role in the proof. -/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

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

def degree36CollisionRows : List (ℕ × ℕ × List ℕ) :=
  [(521,62369419446,[1218139102,9247017304,59667200152]),
    (262153,6572793777,[64131932152,50666180985,41951206928]),
    (2097161,34728531648,[1505130526,14297536724,38448577185]),
    (1073741833,36627045616,[18502940738,2024126318,12984146520]),
    (32833,50598802920,[1218139102,9247017304,59667200152]),
    (134217793,46804008874,[18502940738,2024126318,12984146520])]

def degree36CubicExcluded : Finset ℕ := (degree36CollisionRows.map Prod.fst).toFinset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem degree36_collision_checks :
    degree36CollisionRows.all (fun p => packedCollisionCheck 36 119 36 p.1 p.2.1 p.2.2)=true := by
  decide +kernel

theorem degree36_cubic_excludes {d : ℕ} (hd : d ∈ degree36CubicExcluded) : 4 < diffUnif 36 d := by
  obtain ⟨z,hz,hbij⟩ := packed36_model
  change d ∈ (degree36CollisionRows.map Prod.fst).toFinset at hd
  obtain ⟨p,hp,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
  have h := packed_collision_six z (by decide : 0<36) hz hbij.1 p.2.2
    (List.all_eq_true.mp degree36_collision_checks p hp)
  rw [← he]
  exact lt_of_lt_of_le (by decide : 4<6) h

theorem degree36_six_cubic_exclusions :
    4 < diffUnif 36 521 ∧
    4 < diffUnif 36 262153 ∧
    4 < diffUnif 36 2097161 ∧
    4 < diffUnif 36 1073741833 ∧
    4 < diffUnif 36 32833 ∧
    4 < diffUnif 36 134217793 :=
  ⟨degree36_cubic_excludes (by decide),
   degree36_cubic_excludes (by decide),
   degree36_cubic_excludes (by decide),
   degree36_cubic_excludes (by decide),
   degree36_cubic_excludes (by decide),
   degree36_cubic_excludes (by decide)⟩

end MathFleet.W23.A401119
