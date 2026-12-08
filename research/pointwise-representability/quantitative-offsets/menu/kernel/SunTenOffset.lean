module
prelude
public import Init.Data.List.Count
public import Init.Data.List.Nat.Range
public import Init.Data.List.Perm
public import Init.Data.Nat.Coprime
import Init.Omega
import Init.RCases
import Init.ByCases
import Init.Classical
import Init.Data.Nat.Div.Lemmas
import Init.Data.List.Pairwise
import Init.Data.List.Range
import Init.Data.Nat.Lemmas

public section
namespace SunTenOffset

set_option exponentiation.threshold 600
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def shifts : List Nat := [0,3,4,5,6,7,9,10,12,13]
def gaps : List Nat := [1,2,3,4,5,6,7,8,9,10,12,13]
def residues (p : Nat) := shifts.map (fun j => 9^j % p)

theorem actual_gaps :
    shifts.length = 10 ∧ shifts.Nodup ∧ gaps.Nodup ∧
    (shifts.all (fun i => shifts.all (fun j => i ≤ j || gaps.contains (i-j)))) ∧
    (gaps.all (fun h => shifts.any (fun i => shifts.any (fun j => i-j == h)))) := by decide

/-- Exact factors for all positive exponent gaps in this family. -/
theorem factor_products :
    gaps.map (fun h => 9^h-1) =
    [2^3,2^4*5,2^3*7*13,2^5*5*41,2^3*11^2*61,2^4*5*7*13*73,
     2^3*547*1093,2^6*5*17*41*193,2^3*7*13*19*37*757,
     2^4*5^2*11^2*61*1181,2^5*5*7*13*41*73*6481,2^3*398581*797161] := by decide

def rotateCount (p g k target : Nat) : Nat :=
  ((residues p).map (fun v => (v * g^k)%p)).count target

/-- A rotation of the first exponent makes at most one of the ten offsets
zero, for each normalized right-hand side at each of the first three primes. -/
theorem small_rotation :
    (∀ t : Fin 7, ∃ k : Fin 3, rotateCount 7 (9^1%7) k.val t.val ≤ 1) ∧
    (∀ t : Fin 11, ∃ k : Fin 5, rotateCount 11 (9^294%11) k.val t.val ≤ 1) ∧
    (∀ t : Fin 19, ∃ k : Fin 3, rotateCount 19 (9^12%19) k.val t.val ≤ 1) := by decide

/-- Repeated left-hand residues at the final prefix prime. -/
def forbidden : List Nat := [1,182,304,520]

theorem repeated_547 (t : Fin 547) :
    1 < (residues 547).count t.val ↔ t.val ∈ forbidden := by
  revert t
  decide

private theorem period_reduce (a m u q r : Nat) (hu : a^u%m=1) :
    a^(u*q+r)%m=a^r%m := by
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (a^u) q m,hu,Nat.one_pow,
    Nat.mod_mul_mod,Nat.one_mul,Nat.mod_mod]

theorem prefix_powers :
    9^177870%19 = 9^12%19 ∧ 25^192633210%547 = 46 := by
  constructor
  · rw [show (177870 : Nat) = 18*9881+12 by decide, period_reduce 9 19 18 9881 12 (by decide)]
  · rw [show (192633210 : Nat) = 546*352808+42 by decide,
        period_reduce 25 547 546 352808 42 (by decide)]

def orbit : List Nat := (List.range 13).map (fun k => 46^k%547)

theorem orbit_order :
    orbit.Nodup ∧ 46^13%547=1 := by decide

private theorem cancel_scale (z i j : Nat) (unit : Nat.Coprime 547 z)
    (hi : i<547) (le : j≤i) (eq : (z*i)%547=(z*j)%547) : i=j := by
  have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq eq)
  rw [← Nat.mul_sub] at hd
  have div := unit.dvd_of_dvd_mul_left hd
  by_cases e : i=j
  · exact e
  · have := Nat.le_of_dvd (by omega : 0<i-j) div
    omega

/-- For every right-hand side and every unit second summand there is a
second-exponent rotation avoiding all four repeated residues at 547. -/
theorem final_rotation (target z : Nat) (unit : Nat.Coprime 547 z) :
    ∃ k < 13, (target + 547 - (z*(46^k%547))%547)%547 ∉ forbidden := by
  classical
  let reflect := fun w : Nat => (target+547-(z*w)%547)%547
  have nodup : (orbit.map reflect).Nodup := by
    apply List.pairwise_map.mpr
    apply orbit_order.1.imp_of_mem
    intro a b ha hb ne eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    dsimp only [reflect] at eq
    have smallA := Nat.mod_lt (46^i) (by decide : 0<547)
    have smallB := Nat.mod_lt (46^j) (by decide : 0<547)
    have same : (z*(46^i%547))%547=(z*(46^j%547))%547 := by omega
    by_cases h : 46^j%547≤46^i%547
    · exact ne (cancel_scale _ _ _ unit smallA h same)
    · exact ne (cancel_scale _ _ _ unit smallB (by omega) same.symm).symm
  apply Classical.byContradiction
  intro no
  have sub : orbit.map reflect ⊆ forbidden := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
    apply Classical.byContradiction
    intro bad
    exact no ⟨k,List.mem_range.mp hk,bad⟩
  have length := nodup.length_le_of_subset sub
  have impossible : ¬ ((orbit.map reflect).length ≤ forbidden.length) := by
    simp only [orbit,List.length_map,List.length_range,forbidden,List.length_cons,List.length_nil]
    decide
  exact impossible length

/-- The chosen second-exponent phase leaves at most one divisibility hit
among all ten positions, for every normalized target and unit multiplier. -/
theorem final_singleton (target z : Nat) (unit : Nat.Coprime 547 z) :
    ∃ k < 13, (residues 547).count ((target+547-(z*(46^k%547))%547)%547) ≤ 1 := by
  obtain ⟨k,hk,good⟩ := final_rotation target z unit
  refine ⟨k,hk,?_⟩
  let t : Fin 547 := ⟨(target+547-(z*(46^k%547))%547)%547,Nat.mod_lt _ (by decide)⟩
  exact Nat.le_of_not_gt (fun h => good ((repeated_547 t).mp h))

end SunTenOffset
