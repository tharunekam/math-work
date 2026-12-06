import Std

/-! Two finite residue covers where retaining a common old parity leaves a
positive lower bound although subtracting independently chosen maxima gives zero.
The interval is [0,y] inclusive. -/

namespace WheelPhaseSeparation

def survivors (y : Nat) (a : Fin 2) : List Nat :=
  (List.range (y + 1)).filter (fun n => n % 2 != a.val)

def occupancy (sites : List Nat) (q r : Nat) : Nat :=
  (sites.filter (fun n => n % q == r)).length

def maxOccupancy (sites : List Nat) (q : Nat) : Nat :=
  (List.range q).foldl (fun best r => max best (occupancy sites q r)) 0

def profile (y : Nat) (qs : List Nat) (a : Fin 2) : Nat × List Nat :=
  let s := survivors y a
  (s.length, qs.map (maxOccupancy s))

def independentCertificate (y : Nat) (qs : List Nat) : Int :=
  let s₀ := survivors y 0
  let s₁ := survivors y 1
  let cap := qs.map (fun q => max (maxOccupancy s₀ q) (maxOccupancy s₁ q))
  Int.ofNat (min s₀.length s₁.length) - Int.ofNat cap.sum

def commonCertificate (y : Nat) (qs : List Nat) : Int :=
  let atPhase (a : Fin 2) :=
    let (stock, caps) := profile y qs a
    Int.ofNat stock - Int.ofNat caps.sum
  min (atPhase 0) (atPhase 1)

theorem profiles_six :
    profile 6 [3,5] 0 = (3,[1,1]) ∧ profile 6 [3,5] 1 = (4,[2,1]) := by
  decide +kernel

theorem separation_six :
    independentCertificate 6 [3,5] = 0 ∧ commonCertificate 6 [3,5] = 1 := by
  decide +kernel

theorem separation_ten :
    independentCertificate 10 [3,5,7] = 0 ∧ commonCertificate 10 [3,5,7] = 1 := by
  decide +kernel

theorem survives_every_assignment :
    ∀ (a : Fin 2) (b : Fin 3) (c : Fin 5) (e : Fin 7), ∃ n : Fin 11,
      n.val % 2 ≠ a.val ∧ n.val % 3 ≠ b.val ∧ n.val % 5 ≠ c.val ∧ n.val % 7 ≠ e.val := by
  decide +kernel

#print axioms profiles_six
#print axioms separation_six
#print axioms separation_ten
#print axioms survives_every_assignment
end WheelPhaseSeparation
