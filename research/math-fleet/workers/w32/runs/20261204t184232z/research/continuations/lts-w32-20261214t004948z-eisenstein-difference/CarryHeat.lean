import Mathlib

namespace W32CarryHeat

variable {R : Type*} [CommRing R]

def carryDigits (g h p : R) : List R → List R
  | [] => []
  | c :: cs => (h*p-g*c) :: carryDigits g h c cs

def lastCarry (p : R) : List R → R
  | [] => p
  | c :: cs => lastCarry c cs

def geometricEval (g h : R) : List R → R
  | [] => 0
  | d :: ds => h^ds.length*d + g*geometricEval g h ds

theorem carryDigits_length (g h p : R) (cs : List R) :
    (carryDigits g h p cs).length = cs.length := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => simp [carryDigits, ih]

theorem carry_telescoping (g h p : R) (cs : List R) :
    geometricEval g h (carryDigits g h p cs) =
      h^cs.length*p-g^cs.length*lastCarry p cs := by
  induction cs generalizing p with
  | nil => simp [geometricEval, carryDigits, lastCarry]
  | cons c cs ih =>
      simp only [carryDigits, geometricEval, carryDigits_length,
        lastCarry, List.length_cons, pow_succ]
      rw [ih c]
      ring

theorem carry_telescoping_zero (g h : R) (cs : List R)
    (hc : lastCarry (0 : R) cs = 0) :
    geometricEval g h (carryDigits g h 0 cs) = 0 := by
  rw [carry_telescoping, hc]
  ring

def residueDigits13 : List ℕ := [0,1,12,3,10,4,9]

def residueFour13 : List ℕ :=
  residueDigits13.flatMap fun a =>
    residueDigits13.flatMap fun b =>
      residueDigits13.flatMap fun c =>
        residueDigits13.map fun d => (a+13-b+13-c+d)%13

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem residueFour13_counts :
    (List.range 13).map (fun r => residueFour13.count r) =
      [199,187,180,187,187,180,180,180,180,187,187,180,187] := by decide

theorem carry_probability_gap : (199 : ℚ)/2401 < 1/7 := by norm_num

theorem low_radix_norms :
    (3 : ℤ)^2-3*1+1^2 = 7 ∧ (4 : ℤ)^2-4*1+1^2 = 13 := by norm_num

end W32CarryHeat
