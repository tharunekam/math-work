module
prelude
public import MixedFourLinearCertificate

@[expose] public section
namespace Erdos41.MixedFourTwenty
open MixedFourLinearCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

/-- The twenty sites in increasing order. -/
def sites : List Nat := [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826]

structure Four where
  b₁ : Nat
  b₂ : Nat
  c₁ : Nat
  c₂ : Nat

def balanced (t : Four) : Bool :=
  t.b₁ < 10 && t.b₂ < 10 && 10 ≤ t.c₁ && t.c₁ < 20 && 10 ≤ t.c₂ && t.c₂ < 20

def physical (t : Four) : Nat :=
  sites[t.b₁]! + sites[t.b₂]! + sites[t.c₁]! + sites[t.c₂]!

def value (f : Nat → Int) (t : Four) : Int := f t.b₁+f t.b₂+f t.c₁+f t.c₂

def Preserves (f : Nat → Int) : Prop :=
  ∀ t u, balanced t=true → balanced u=true → physical t=physical u → value f t=value f u

def collisions : List Row :=
  [[1,0,0,1,-1,0,-1,0,0,0,-1,2,-1,0,0,0,0,0,0,0],
   [0,0,0,0,0,0,0,2,-2,0,-1,2,-1,0,0,0,0,0,0,0],
   [0,1,-1,0,1,0,-1,0,0,0,1,-1,-1,1,0,0,0,0,0,0],
   [0,0,0,0,0,0,0,1,-2,1,1,-2,1,0,0,0,0,0,0,0],
   [0,0,0,0,0,0,2,-1,0,-1,1,-2,0,1,0,0,0,0,0,0],
   [0,0,1,-1,0,0,0,1,-1,0,1,-1,-1,1,0,0,0,0,0,0],
   [1,-1,1,-1,0,0,0,0,0,0,1,0,-2,0,1,0,0,0,0,0],
   [0,0,1,-2,1,0,0,0,0,0,-1,0,2,0,-1,0,0,0,0,0],
   [1,-1,0,0,-1,1,0,0,0,0,-1,0,2,0,-1,0,0,0,0,0],
   [1,0,-1,0,0,1,0,0,0,-1,1,-1,-1,0,1,0,0,0,0,0],
   [0,1,0,0,-1,1,0,-1,0,0,0,1,-2,1,0,0,0,0,0,0],
   [1,-1,-1,1,0,0,0,0,0,0,-1,1,0,0,1,-1,0,0,0,0],
   [2,0,-2,0,0,0,0,0,0,0,1,0,-1,0,0,-1,1,0,0,0],
   [1,0,1,0,0,0,-1,0,0,-1,1,0,-1,0,-1,0,1,0,0,0],
   [0,2,0,-1,-1,0,0,0,0,0,1,0,0,-1,0,-1,0,1,0,0],
   [1,1,-1,-1,0,0,0,0,0,0,1,0,0,0,0,-2,0,0,1,0],
   [2,-1,0,0,-1,0,0,0,0,0,1,0,0,0,-1,0,0,-1,0,1]]

private def basis : Nat → Nat → Row
  | 0, _ => []
  | n+1, 0 => 1 :: List.replicate n 0
  | n+1, i+1 => 0 :: basis n i

private theorem zeros (f : Nat → Int) (s n : Nat) :
    evaluate f s (List.replicate n (0:Int))=0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,evaluate,ih]

private theorem unit_value (f : Nat → Int) (s n i : Nat) (hi : i<n) :
    evaluate f s (basis n i)=f (s+i) := by
  induction n generalizing s i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [basis,evaluate,zeros]
    | succ i =>
      simp only [basis,evaluate,Int.zero_mul,Int.zero_add,ih (s+1) i (by omega)]
      congr 1
      omega

private def vector (t : Four) : Row :=
  plus (plus (basis 20 t.b₁) (basis 20 t.b₂)) (plus (basis 20 t.c₁) (basis 20 t.c₂))

private theorem vector_value (f : Nat → Int) (t : Four) (ht : balanced t=true) :
    evaluate f 0 (vector t)=value f t := by
  simp only [balanced,Bool.and_eq_true,decide_eq_true_eq] at ht
  have h₁ : t.b₁<20 := by omega
  have h₂ : t.b₂<20 := by omega
  have h₃ : t.c₁<20 := by omega
  have h₄ : t.c₂<20 := by omega
  simp only [vector,evaluate_plus,unit_value f 0 20 t.b₁ h₁,unit_value f 0 20 t.b₂ h₂,
    unit_value f 0 20 t.c₁ h₃,unit_value f 0 20 t.c₂ h₄,Nat.zero_add,value]
  omega

private abbrev Comparison := Four × Four
private def coefficients (e : Comparison) : Row := plus (vector e.1) (scale (-1) (vector e.2))
private def examples : List Comparison :=
  [(⟨0,3,11,11⟩,⟨4,6,10,12⟩),
   (⟨7,7,11,11⟩,⟨8,8,10,12⟩),
   (⟨1,4,10,13⟩,⟨2,6,11,12⟩),
   (⟨7,9,10,12⟩,⟨8,8,11,11⟩),
   (⟨6,6,10,13⟩,⟨7,9,11,11⟩),
   (⟨2,7,10,13⟩,⟨3,8,11,12⟩),
   (⟨0,2,10,14⟩,⟨1,3,12,12⟩),
   (⟨2,4,12,12⟩,⟨3,3,10,14⟩),
   (⟨0,5,12,12⟩,⟨1,4,10,14⟩),
   (⟨0,5,10,14⟩,⟨2,9,11,12⟩),
   (⟨1,5,11,13⟩,⟨4,7,12,12⟩),
   (⟨0,3,11,14⟩,⟨1,2,10,15⟩),
   (⟨0,0,10,16⟩,⟨2,2,12,15⟩),
   (⟨0,2,10,16⟩,⟨6,9,12,14⟩),
   (⟨1,1,10,17⟩,⟨3,4,13,15⟩),
   (⟨0,1,10,18⟩,⟨2,3,15,15⟩),
   (⟨0,0,10,19⟩,⟨1,4,14,17⟩)]

private def valid (e : Comparison) : Bool :=
  balanced e.1 && balanced e.2 && decide (physical e.1 = physical e.2)

private theorem audited : examples.all valid=true := by decide +kernel
private theorem decoded : examples.map coefficients=collisions := by decide +kernel

theorem kills (f : Nat → Int) (law : Preserves f) :
    ∀x∈collisions,evaluate f 0 x=0 := by
  intro x hx
  rw [←decoded] at hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  have ok := List.all_eq_true.mp audited e he
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have same := law e.1 e.2 ok.1.1 ok.1.2 ok.2
  simp only [coefficients,evaluate_plus,evaluate_scale,vector_value f e.1 ok.1.1,
    vector_value f e.2 ok.1.2]
  omega

end Erdos41.MixedFourTwenty
#print axioms Erdos41.MixedFourTwenty.kills
