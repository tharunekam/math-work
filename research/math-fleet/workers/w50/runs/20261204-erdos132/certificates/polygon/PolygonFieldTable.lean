import PolygonPolynomial
import Mathlib.Data.ZMod.Basic

namespace Erdos132.PolygonFieldTable

open Polynomial Erdos132.PolygonPolynomial
open scoped Polynomial

structure FieldData where
  order : ℕ
  prime : ℕ
  residue : ℕ
  relation : List ℤ
  proper : List ℕ
  quotient : List ℤ
  deriving Repr

def valid (d : FieldData) : Bool :=
  let positive := decide (0 < d.order)
  let prime := decide d.prime.Prime
  let proper := d.proper.all (fun k => decide (0 < k ∧ k < d.order))
  let identity := (plus (product d.relation (factors d.proper))
    (scaled (-1) (product (difference d.order) d.quotient))).all (fun x => x == 0)
  let power := decide ((d.residue : ZMod d.prime)^d.order = 1)
  let bounded := (List.range d.order).all (fun k => decide (k=0 ∨ (d.residue : ZMod d.prime)^k ≠ 1))
  ((((positive && prime) && proper) && identity) && power) && bounded

theorem sound (d : FieldData) (v : valid d = true) {z : ℂ} (hz : IsPrimitiveRoot z d.order) :
    evalCoeffs z d.relation = 0 ∧
    Polynomial.aeval (d.residue : ZMod d.prime) (cyclotomic d.order ℤ) = 0 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨⟨⟨pos,prime⟩,proper⟩,identity⟩,power⟩,bounds⟩ := v
  haveI : Fact d.prime.Prime := ⟨prime⟩
  constructor
  · apply primitive_relation hz d.relation d.quotient d.proper _ identity
    intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp proper k hk)
  · have hp : IsPrimitiveRoot (d.residue : ZMod d.prime) d.order := by
      apply primitive_of_bounded pos power
      intro j positive
      have proof := List.all_eq_true.mp bounds j.val (List.mem_range.mpr j.isLt)
      exact (of_decide_eq_true proof).resolve_left positive.ne'
    simpa [aeval_def,eval₂_eq_eval_map,Polynomial.IsRoot.def,map_cyclotomic] using hp.isRoot_cyclotomic pos

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def order3 : FieldData := ⟨6, 3001, 935, [1,-1,1], [3,2], [-1,1]⟩
theorem order3_valid : valid order3 = true := by decide

def order4 : FieldData := ⟨8, 3001, 711, [1,0,0,0,1], [4], [1]⟩
theorem order4_valid : valid order4 = true := by decide

def order5 : FieldData := ⟨10, 3001, 797, [1,-1,1,-1,1], [5,2], [-1,1]⟩
theorem order5_valid : valid order5 = true := by decide

def order6 : FieldData := ⟨12, 3001, 281, [1,0,-1,0,1], [6,4], [-1,0,1]⟩
theorem order6_valid : valid order6 = true := by decide

def order7 : FieldData := ⟨14, 3011, 157, [1,-1,1,-1,1,-1,1], [7,2], [-1,1]⟩
theorem order7_valid : valid order7 = true := by decide

def order8 : FieldData := ⟨16, 3041, 221, [1,0,0,0,0,0,0,0,1], [8], [1]⟩
theorem order8_valid : valid order8 = true := by decide

def order9 : FieldData := ⟨18, 3061, 570, [1,0,0,-1,0,0,1], [9,6], [-1,0,0,1]⟩
theorem order9_valid : valid order9 = true := by decide

def order10 : FieldData := ⟨20, 3001, 382, [1,0,-1,0,1,0,-1,0,1], [10,4], [-1,0,1]⟩
theorem order10_valid : valid order10 = true := by decide

def order11 : FieldData := ⟨22, 3037, 44, [1,-1,1,-1,1,-1,1,-1,1,-1,1], [11,2], [-1,1]⟩
theorem order11_valid : valid order11 = true := by decide

def order12 : FieldData := ⟨24, 3001, 387, [1,0,0,0,-1,0,0,0,1], [12,8], [-1,0,0,0,1]⟩
theorem order12_valid : valid order12 = true := by decide

def order13 : FieldData := ⟨26, 3121, 64, [1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1], [13,2], [-1,1]⟩
theorem order13_valid : valid order13 = true := by decide

def order14 : FieldData := ⟨28, 3109, 371, [1,0,-1,0,1,0,-1,0,1,0,-1,0,1], [14,4], [-1,0,1]⟩
theorem order14_valid : valid order14 = true := by decide

def order15 : FieldData := ⟨30, 3001, 150, [1,1,0,-1,-1,-1,0,1,1], [15,10,6], [1,1,0,-1,-1,-1,-1,0,1,1]⟩
theorem order15_valid : valid order15 = true := by decide

def order16 : FieldData := ⟨32, 3041, 516, [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1], [16], [1]⟩
theorem order16_valid : valid order16 = true := by decide

def order17 : FieldData := ⟨34, 3061, 5, [1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1], [17,2], [-1,1]⟩
theorem order17_valid : valid order17 = true := by decide

def order18 : FieldData := ⟨36, 3061, 103, [1,0,0,0,0,0,-1,0,0,0,0,0,1], [18,12], [-1,0,0,0,0,0,1]⟩
theorem order18_valid : valid order18 = true := by decide

def order19 : FieldData := ⟨38, 3041, 245, [1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1], [19,2], [-1,1]⟩
theorem order19_valid : valid order19 = true := by decide

def order20 : FieldData := ⟨40, 3001, 522, [1,0,0,0,-1,0,0,0,1,0,0,0,-1,0,0,0,1], [20,8], [-1,0,0,0,1]⟩
theorem order20_valid : valid order20 = true := by decide

def order21 : FieldData := ⟨42, 3067, 612, [1,1,0,-1,-1,0,1,0,-1,-1,0,1,1], [21,14,6], [1,1,0,-1,-1,0,0,-1,-1,0,1,1]⟩
theorem order21_valid : valid order21 = true := by decide

def order22 : FieldData := ⟨44, 3037, 216, [1,0,-1,0,1,0,-1,0,1,0,-1,0,1,0,-1,0,1,0,-1,0,1], [22,4], [-1,0,1]⟩
theorem order22_valid : valid order22 = true := by decide

def order23 : FieldData := ⟨46, 3037, 107, [1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1], [23,2], [-1,1]⟩
theorem order23_valid : valid order23 = true := by decide

def order24 : FieldData := ⟨48, 3121, 805, [1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,1], [24,16], [-1,0,0,0,0,0,0,0,1]⟩
theorem order24_valid : valid order24 = true := by decide

def order25 : FieldData := ⟨50, 3001, 124, [1,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,-1,0,0,0,0,1], [25,10], [-1,0,0,0,0,1]⟩
theorem order25_valid : valid order25 = true := by decide

end Erdos132.PolygonFieldTable
#print axioms Erdos132.PolygonFieldTable.sound
