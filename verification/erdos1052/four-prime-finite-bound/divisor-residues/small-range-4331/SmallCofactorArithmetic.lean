module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Dvd
public import Init.Data.List.Basic
public import Init.Data.List.Range

public section
namespace SmallCofactorArithmetic

def witness : Nat → Nat
  | 7 => 29
  | 13 => 1613
  | 17 => 137
  | 23 => 1013
  | 29 => 536903681
  | 31 => 8681
  | 37 => 149
  | 41 => 10169
  | 43 => 173
  | 47 => 3761
  | 53 => 586477649
  | 59 => 1181
  | 61 => 1709
  | 67 => 269
  | 71 => 569
  | 73 => 293
  | 79 => 317
  | 97 => 389
  | 101 => 809
  | 103 => 41201
  | 107 => 857
  | 109 => 5669
  | 127 => 509
  | _ => 1


def trial (r bound : Nat) : Bool :=
  decide (2 ≤ r) && (List.range bound).all fun k => r ≤ k+2 || r % (k+2) != 0

def special : List Nat := [2,3,5,11,19,83,89,113]

def checked (r : Nat) : Bool :=
  !(trial r 12) || special.contains r ||
  (let f := witness r
   decide (f ∣ 2^(2*r)+1 ∧ f%3 = 2 ∧ Nat.gcd f (2*5*23*41*53*97) = 1))

theorem complete_table : (List.range 128).all checked = true := by decide +kernel

theorem ordinary_paths :
    ([(11,397),(19,229),(83,997),(89,1069),(113,58309)] : List (Nat × Nat)).all
      (fun a => decide (a.2 ∣ 2^(2*a.1)+1)) = true ∧
    ([397,199,229,997,499,1069,58309] : List Nat).all (fun q => trial q 250) = true ∧
    199 ∣ 397+1 ∧ 499 ∣ 997+1 ∧
    ([199,229,499,1069,58309] : List Nat).all (fun q => decide (5 ∣ q+1)) = true ∧
    25 ∣ 2^(2*5)+1 := by decide +kernel

#print axioms complete_table
#print axioms ordinary_paths

end SmallCofactorArithmetic
