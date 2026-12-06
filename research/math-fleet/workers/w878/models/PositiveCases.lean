import Mathlib

/-!
The order-35 cage classification encodes its three models as perfect matchings.
A certificate gives a model, a side choice, and two index permutations. Explicit
inverse arrays certify the permutations. Three input incidences per model row
suffice for the registered existential goal.
-/
namespace CageWitness

def edge {n : Nat} (R : Fin n → Fin n → Bool) (flip : Bool)
    (p l : Fin n → Fin n) (x y : Fin n) : Bool :=
  if flip then R (p y) (l x) else R (p x) (l y)

def Checks {n k : Nat} (b c : Fin k → Vector (Fin n) n)
    (R : Fin n → Fin n → Bool) (t : Fin k) (flip : Bool)
    (p invP l invL : Fin n → Fin n) : Prop :=
  (∀ i, invP (p i) = i ∧ p (invP i) = i ∧ invL (l i) = i ∧ l (invL i) = i) ∧
  (∀ x, edge R flip p l x x = true ∧
    edge R flip p l x ((b t).get x) = true ∧ edge R flip p l x ((c t).get x) = true)

instance {n k : Nat} (b c : Fin k → Vector (Fin n) n) (R : Fin n → Fin n → Bool)
    (t : Fin k) (flip : Bool) (p invP l invL : Fin n → Fin n) :
    Decidable (Checks b c R t flip p invP l invL) := by unfold Checks; infer_instance

theorem sound {n k : Nat} (b c : Fin k → Vector (Fin n) n)
    (R : Fin n → Fin n → Bool) (t : Fin k) (flip : Bool) (p invP l invL : Fin n → Fin n)
    (ok : Checks b c R t flip p invP l invL) :
    ∃ t : Fin k, ∃ flip : Bool, ∃ p l : Equiv.Perm (Fin n), ∀ x y,
      y = x ∨ y = (b t).get x ∨ y = (c t).get x →
        (if flip then R (p y) (l x) else R (p x) (l y)) = true := by
  obtain ⟨inv, edges⟩ := ok
  let P : Equiv.Perm (Fin n) := ⟨p, invP, fun i => (inv i).1, fun i => (inv i).2.1⟩
  let L : Equiv.Perm (Fin n) := ⟨l, invL, fun i => (inv i).2.2.1, fun i => (inv i).2.2.2⟩
  refine ⟨t, flip, P, L, ?_⟩
  intro x y h
  rcases h with h | h | h <;> subst y
  · exact (edges x).1
  · exact (edges x).2.1
  · exact (edges x).2.2

end CageWitness

-- Registered reduction blob c8d6e2b17edd334aca4e02370ba035aa93f27e95
namespace CageWitness.Examples
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
def b : Fin 3 → Vector (Fin 35) 35 := ![#v[3,0,13,17,22,23,5,15,1,10,29,33,2,28,32,16,14,8,31,4,30,26,24,34,12,20,25,11,27,6,7,9,18,19,21],
  #v[6,10,1,0,22,26,27,23,7,20,16,12,32,28,2,3,25,24,17,4,14,29,34,13,5,21,19,15,8,30,18,9,33,31,11],
  #v[6,8,1,17,0,23,29,15,34,10,16,2,24,22,13,11,3,28,26,4,25,30,21,33,9,5,32,31,27,7,18,19,12,20,14]]
def c : Fin 3 → Vector (Fin 35) 35 := ![#v[5,10,0,16,3,25,27,1,26,24,19,2,30,34,13,11,29,12,17,28,4,22,32,15,23,14,33,9,8,21,6,20,7,18,31],
  #v[1,7,12,17,0,6,30,29,19,10,34,15,24,2,25,23,3,8,31,33,4,22,28,5,20,26,11,9,27,32,14,21,16,13,18],
  #v[1,10,13,0,21,6,27,8,28,31,20,25,2,33,19,3,14,24,17,7,4,9,32,15,23,34,5,11,22,12,29,26,16,18,30]]

namespace T0Direct
def p : Fin 35 → Fin 35 := (#v[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def invP : Fin 35 → Fin 35 := (#v[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def l : Fin 35 → Fin 35 := (#v[0,3,4,1,5,2,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def invL : Fin 35 → Fin 35 := (#v[0,3,5,1,2,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def rows : Vector Nat 35 := #v[7,1033,8209,196610,4194338,41943044,134217796,32904,67109128,16778752,537396224,8589936656,1073745936,17448312832,4294991872,100352,536952832,135424,2147876864,268959776,1074790432,73400320,4315938816,17188290560,25169920,34619392,8690597888,134220288,402653440,538968128,1073742016,2148532736,4295229568,8590721024,19329449984]
def R (x y : Fin 35) : Bool := (rows.get x).testBit y.val
theorem witness : Checks b c R 0 false p invP l invL := by decide +kernel
theorem normalized : ∀ (x : Fin 35) (j : Fin 3), R x ⟨j.val, by omega⟩ = true ↔
    x.val = 0 ∨ x.val = 2*j.val+1 ∨ x.val = 2*j.val+2 := by decide +kernel
theorem cubic : (∀ x, (univ.filter (fun y => R x y = true)).card = 3) ∧
    (∀ y, (univ.filter (fun x => R x y = true)).card = 3) := by decide +kernel
end T0Direct

namespace T0Transpose
def p : Fin 35 → Fin 35 := (#v[0,3,5,1,7,2,8,9,10,11,4,12,13,6,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def invP : Fin 35 → Fin 35 := (#v[0,3,5,1,10,2,13,4,6,7,8,9,11,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def l : Fin 35 → Fin 35 := (#v[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def invL : Fin 35 → Fin 35 := (#v[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def rows : Vector Nat 35 := #v[7,25,97,386,1538,6148,24580,1572880,1610612800,5368709248,268566784,2281701888,134252544,16912384,33636352,8421504,98312,393224,12885164032,8590459904,2182086656,17718837248,6291472,25165856,20972032,100663328,69206272,402653248,268967936,536937472,1074794496,19327614976,4299177984,8657045504,17188265984]
def R (x y : Fin 35) : Bool := (rows.get x).testBit y.val
theorem witness : Checks b c R 0 true p invP l invL := by decide +kernel
theorem normalized : ∀ (x : Fin 35) (j : Fin 3), R x ⟨j.val, by omega⟩ = true ↔
    x.val = 0 ∨ x.val = 2*j.val+1 ∨ x.val = 2*j.val+2 := by decide +kernel
theorem cubic : (∀ x, (univ.filter (fun y => R x y = true)).card = 3) ∧
    (∀ y, (univ.filter (fun x => R x y = true)).card = 3) := by decide +kernel
end T0Transpose

namespace T1Direct
def p : Fin 35 → Fin 35 := (#v[0,3,4,1,2,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def invP : Fin 35 → Fin 35 := (#v[0,3,4,1,2,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def l : Fin 35 → Fin 35 := (#v[0,1,3,4,5,6,2,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def invL : Fin 35 → Fin 35 := (#v[0,1,6,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def rows : Vector Nat 35 := #v[7,131089,4194337,1154,4106,67108932,1207959556,545259648,524672,1050112,17179935744,38912,4311748608,268443656,33570824,8421392,33619984,16908544,2147876864,8590458912,1064992,543162368,17452498944,8396864,17825856,102760448,67635200,134251008,402653440,5905580032,1074020352,2149581312,12884967424,10737426432,17180133376]
def R (x y : Fin 35) : Bool := (rows.get x).testBit y.val
theorem witness : Checks b c R 1 false p invP l invL := by decide +kernel
theorem normalized : ∀ (x : Fin 35) (j : Fin 3), R x ⟨j.val, by omega⟩ = true ↔
    x.val = 0 ∨ x.val = 2*j.val+1 ∨ x.val = 2*j.val+2 := by decide +kernel
theorem cubic : (∀ x, (univ.filter (fun y => R x y = true)).card = 3) ∧
    (∀ y, (univ.filter (fun x => R x y = true)).card = 3) := by decide +kernel
end T1Direct

namespace T1Transpose
def p : Fin 35 → Fin 35 := (#v[0,1,7,3,5,8,2,9,10,11,12,13,14,15,16,17,18,4,19,20,21,22,6,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def invP : Fin 35 → Fin 35 := (#v[0,1,6,3,17,4,22,2,5,7,8,9,10,11,12,13,14,15,16,18,19,20,21,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def l : Fin 35 → Fin 35 := (#v[0,3,4,1,2,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def invL : Fin 35 → Fin 35 := (#v[0,3,4,1,2,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def rows : Vector Nat 35 := #v[7,25,97,98306,393218,1572868,6291460,24592,25165856,392,268566784,2281701888,1544,17246980096,6160,8598331392,1074806784,134252544,4295033856,18253873152,67633408,17826304,2183135232,8421504,16912384,33636352,100663328,402653248,272637952,538968192,1610612800,10737680384,4831842304,12885426176,17184064512]
def R (x y : Fin 35) : Bool := (rows.get x).testBit y.val
theorem witness : Checks b c R 1 true p invP l invL := by decide +kernel
theorem normalized : ∀ (x : Fin 35) (j : Fin 3), R x ⟨j.val, by omega⟩ = true ↔
    x.val = 0 ∨ x.val = 2*j.val+1 ∨ x.val = 2*j.val+2 := by decide +kernel
theorem cubic : (∀ x, (univ.filter (fun y => R x y = true)).card = 3) ∧
    (∀ y, (univ.filter (fun x => R x y = true)).card = 3) := by decide +kernel
end T1Transpose

namespace T2Direct
def p : Fin 35 → Fin 35 := (#v[0,3,4,1,2,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def invP : Fin 35 → Fin 35 := (#v[0,3,4,1,2,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def l : Fin 35 → Fin 35 := (#v[0,1,3,4,5,6,2,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def invL : Fin 35 → Fin 35 := (#v[0,1,6,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def rows : Vector Nat 35 := #v[7,131089,2097185,1282,8202,8388676,671088644,33152,17448304896,2147485184,1115136,33556488,16781320,8594137088,548864,34832,81936,285343744,67502080,524448,34603040,1075839488,4301258752,8598355968,25166336,17213423680,4362076224,2281703424,406847488,536875136,1610874880,2215116800,4295036928,8591245312,18253627392]
def R (x y : Fin 35) : Bool := (rows.get x).testBit y.val
theorem witness : Checks b c R 2 false p invP l invL := by decide +kernel
theorem normalized : ∀ (x : Fin 35) (j : Fin 3), R x ⟨j.val, by omega⟩ = true ↔
    x.val = 0 ∨ x.val = 2*j.val+1 ∨ x.val = 2*j.val+2 := by decide +kernel
theorem cubic : (∀ x, (univ.filter (fun y => R x y = true)).card = 3) ∧
    (∀ y, (univ.filter (fun x => R x y = true)).card = 3) := by decide +kernel
end T2Direct

namespace T2Transpose
def p : Fin 35 → Fin 35 := (#v[0,1,7,3,5,8,2,9,10,11,12,13,14,15,16,17,18,4,19,20,21,6,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def invP : Fin 35 → Fin 35 := (#v[0,1,6,3,17,4,21,2,5,7,8,9,10,11,12,13,14,15,16,18,19,20,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def l : Fin 35 → Fin 35 := (#v[0,3,4,1,2,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def invL : Fin 35 → Fin 35 := (#v[0,3,4,1,2,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : Vector (Fin 35) 35).get
def rows : Vector Nat 35 := #v[7,25,97,98306,393218,1572868,6291460,6160,100663328,537395328,392,18874880,1544,134252544,4831842304,24592,17179951104,8421504,4295033856,9663938560,2148024320,8590984192,272637952,25165856,16912384,34605056,2214854656,402653248,268566784,1610612800,18255708160,2281701888,4366270464,8598331392,17213423872]
def R (x y : Fin 35) : Bool := (rows.get x).testBit y.val
theorem witness : Checks b c R 2 true p invP l invL := by decide +kernel
theorem normalized : ∀ (x : Fin 35) (j : Fin 3), R x ⟨j.val, by omega⟩ = true ↔
    x.val = 0 ∨ x.val = 2*j.val+1 ∨ x.val = 2*j.val+2 := by decide +kernel
theorem cubic : (∀ x, (univ.filter (fun y => R x y = true)).card = 3) ∧
    (∀ y, (univ.filter (fun x => R x y = true)).card = 3) := by decide +kernel
end T2Transpose
end CageWitness.Examples
#print axioms CageWitness.sound
#print axioms CageWitness.Examples.T0Direct.witness
#print axioms CageWitness.Examples.T0Direct.normalized
#print axioms CageWitness.Examples.T0Direct.cubic
#print axioms CageWitness.Examples.T0Transpose.witness
#print axioms CageWitness.Examples.T0Transpose.normalized
#print axioms CageWitness.Examples.T0Transpose.cubic
#print axioms CageWitness.Examples.T1Direct.witness
#print axioms CageWitness.Examples.T1Direct.normalized
#print axioms CageWitness.Examples.T1Direct.cubic
#print axioms CageWitness.Examples.T1Transpose.witness
#print axioms CageWitness.Examples.T1Transpose.normalized
#print axioms CageWitness.Examples.T1Transpose.cubic
#print axioms CageWitness.Examples.T2Direct.witness
#print axioms CageWitness.Examples.T2Direct.normalized
#print axioms CageWitness.Examples.T2Direct.cubic
#print axioms CageWitness.Examples.T2Transpose.witness
#print axioms CageWitness.Examples.T2Transpose.normalized
#print axioms CageWitness.Examples.T2Transpose.cubic
