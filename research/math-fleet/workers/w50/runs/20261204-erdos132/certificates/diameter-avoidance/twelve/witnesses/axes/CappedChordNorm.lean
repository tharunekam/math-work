module
prelude
public import CappedAxisMasks
public import CappedDenominatorNorm

@[expose] public section
namespace Erdos132.CappedChordNorm
open Erdos132.FourCoefficient
open Erdos132.CappedSparseRows

def mixedVector (c : Shape) (i j k l : Nat) : V :=
  sub (add (edge c i l) (edge c j k)) (add (edge c i k) (edge c j l))

def gap (c : Shape) (i j k l : Nat) : V :=
  let m := mul (modulus c)
  let d := mixedVector c i j k l
  sub (m d d) (scale 4 (m (edge c i j) (edge c k l)))

def normTest (c : Shape) (i j k l : Nat) : Bool :=
  let v := gap c i j k l
  if v = constant 0 then true else
    let n := DenominatorNorm.integerNorm c v
    decide (n < 0 ∧ (c = .hept → n = -7) ∧
      (c = .hex → n = -3 ∨ n = -12 ∨ n = -27 ∨ n = -48))

theorem nonzero_norm (c : Shape) (i j k l : Nat) (checked : normTest c i j k l = true)
    (nonzero : gap c i j k l ≠ constant 0) :
    DenominatorNorm.integerNorm c (gap c i j k l) ≠ 0 := by
  simp only [normTest,if_neg nonzero,decide_eq_true_eq] at checked
  exact Int.ne_of_lt checked.1

private theorem old_closed (c : Shape) (k : Nat) : Closed (modulus c) (old c k) := by
  cases c <;> cases k with
  | zero => simp [modulus,old,Closed,constant]
  | succ k => cases k <;> simp [modulus,old,Closed,constant]

theorem edge_closed (c : Shape) (i j : Nat) : Closed (modulus c) (edge c i j) := by
  let a := min (perm c i) (perm c j)
  let b := max (perm c i) (perm c j)
  change Closed (modulus c) (if a = b then constant 0 else old c ((word c / 8^(a*(13-a)/2+(b-a-1)))%8))
  by_cases eq : a = b
  · rw [if_pos eq]
    exact constant_closed _ _
  · rw [if_neg eq]
    exact old_closed _ _

theorem mixed_closed (c : Shape) (i j k l : Nat) : Closed (modulus c) (mixedVector c i j k l) :=
  sub_closed (add_closed (edge_closed ..) (edge_closed ..))
    (add_closed (edge_closed ..) (edge_closed ..))

theorem gap_closed (c : Shape) (i j k l : Nat) : Closed (modulus c) (gap c i j k l) :=
  sub_closed (mul_closed _ _ _ (mixed_closed ..))
    (scale_closed (mul_closed _ _ _ (edge_closed ..)) 4)

private theorem sub_zero_iff (u v : V) : sub u v = constant 0 ↔ u = v := by
  constructor
  · intro h
    obtain ⟨a,b,c,d⟩ := u
    obtain ⟨e,f,g,k⟩ := v
    have ha := congrArg V.a h
    have hb := congrArg V.b h
    have hc := congrArg V.c h
    have hd := congrArg V.d h
    simp only [sub,constant] at ha hb hc hd
    congr 1 <;> omega
  · intro h
    subst v
    cases u
    simp [sub,constant]

theorem parallel_iff_gap (c : Shape) (i j k l : Nat) :
    CappedAxisMasks.parallel c i j k l ↔ gap c i j k l = constant 0 :=
  (sub_zero_iff _ _).symm

theorem all_fin7 {P : Fin 7 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) : ∀ i, P i := by
  rintro ⟨i,hi⟩
  match i,hi with
  | 0,_ => exact h0
  | 1,_ => exact h1
  | 2,_ => exact h2
  | 3,_ => exact h3
  | 4,_ => exact h4
  | 5,_ => exact h5
  | 6,_ => exact h6
  | k+7,h => omega

end Erdos132.CappedChordNorm
#print axioms Erdos132.CappedChordNorm.parallel_iff_gap
#print axioms Erdos132.CappedChordNorm.nonzero_norm
