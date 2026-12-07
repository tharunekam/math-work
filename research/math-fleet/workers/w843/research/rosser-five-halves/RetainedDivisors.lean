import FirstDiscard

namespace Fleet687.Rosser

variable {ι : Type*}

/-- Divisors carrying a nonzero Möbius coefficient in the alternating polynomial. -/
def retained (stop : Bool) (gate : Gate) (charge : ι → Nat) :
    List ι → Bool → Nat → List (List ι)
  | [], _, _ => [[]]
  | p :: rest, parity, cost =>
    retained stop gate charge rest parity cost ++
      (if !parity == stop && gate (cost + charge p) (charge p) then []
       else (retained stop gate charge rest (!parity) (cost+charge p)).map (p :: ·))

def signedWeight (v : ι → ℝ) : List ι → ℝ
  | [] => 1
  | p :: rest => -(v p)*signedWeight v rest

def totalWeight (v : ι → ℝ) : List (List ι) → ℝ
  | [] => 0
  | term :: rest => signedWeight v term + totalWeight v rest

private theorem total_append (v : ι → ℝ) (xs ys : List (List ι)) :
    totalWeight v (xs++ys) = totalWeight v xs + totalWeight v ys := by
  induction xs with
  | nil => simp [totalWeight]
  | cons x xs ih => simp [totalWeight,ih,add_assoc]

private theorem total_prefix (v : ι → ℝ) (p : ι) (terms : List (List ι)) :
    totalWeight v (terms.map (p :: ·)) = -(v p)*totalWeight v terms := by
  induction terms with
  | nil => simp [totalWeight]
  | cons t ts ih => simp [totalWeight,signedWeight,ih,mul_add]

theorem truncated_eq_retained (stop : Bool) (gate : Gate) (charge : ι → Nat)
    (v : ι → ℝ) (ps : List ι) (parity : Bool) (cost : Nat) :
    truncated stop gate charge v ps parity cost =
      totalWeight v (retained stop gate charge ps parity cost) := by
  induction ps generalizing parity cost with
  | nil => simp [truncated,retained,totalWeight,signedWeight]
  | cons p rest ih =>
    simp only [truncated,retained,total_append,ih]
    split <;> simp [totalWeight,total_prefix] <;> ring

def levelGate (D cost charge : Nat) : Bool := decide (5*D < 5*cost+12*charge)

def totalCharge (charge : ι → Nat) : List ι → Nat
  | [] => 0
  | p :: rest => charge p + totalCharge charge rest

theorem retained_charge_le (stop : Bool) (charge : ι → Nat) (D : Nat)
    (ps : List ι) (parity : Bool) (cost : Nat)
    (descending : ps.Pairwise (fun p q => charge q≤charge p))
    (limit : cost≤D) (room : parity=stop → ∀ p ∈ ps, cost+charge p≤D)
    {path : List ι} (found : path ∈ retained stop (levelGate D) charge ps parity cost) :
    cost+totalCharge charge path ≤ D := by
  induction ps generalizing parity cost path with
  | nil =>
    have empty : path=[] := by simpa [retained] using found
    simpa [empty,totalCharge] using limit
  | cons p rest ih =>
    have sorted := List.pairwise_cons.mp descending
    rw [retained,List.mem_append] at found
    rcases found with skipped | taken
    · exact ih parity cost sorted.2 limit (fun eq q hq => room eq q (by simp [hq])) skipped
    · by_cases cut : (!parity == stop && levelGate D (cost+charge p) (charge p)) = true
      · simp [cut] at taken
      · simp only [if_neg cut,List.mem_map] at taken
        obtain ⟨tail,member,rfl⟩ := taken
        have nextRule (eq : !parity = stop) :
            5*(cost+charge p)+12*charge p ≤ 5*D := by
          by_contra! bad
          exact cut (by simp [eq,levelGate,bad])
        have nextLimit : cost+charge p ≤ D := by
          by_cases eq : !parity = stop
          · have h := nextRule eq
            omega
          · have same : parity=stop := by cases parity <;> cases stop <;> simp_all
            exact room same p (List.mem_cons_self ..)
        have nextRoom (eq : !parity = stop) (q : ι) (hq : q∈rest) :
            cost+charge p+charge q ≤ D := by
          have h := nextRule eq
          have smaller := sorted.1 q hq
          omega
        have result := ih (!parity) (cost+charge p) sorted.2 nextLimit nextRoom member
        simpa [totalCharge,Nat.add_assoc] using result

end Fleet687.Rosser

#print axioms Fleet687.Rosser.truncated_eq_retained
#print axioms Fleet687.Rosser.retained_charge_le
