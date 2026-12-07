prelude
import Init.Data.Nat.Dvd
import Init.Data.Bool
import Init.NotationExtra
import Init.RCases

/-! A narrow-import proof of the actual six-divisor obstruction; indices are 0 through 5. -/
namespace PrimeWidth59Narrow

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def start : Nat := 4263986561

def row (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 37
  | 1 => 41
  | 2 => 43
  | 3 => 47
  | 4 => 53
  | _ => 59

private def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => every p n && p n

private theorem every_sound (p : Nat → Bool) (n : Nat) :
    every p n = true → ∀ i, i<n → p i = true := by
  induction n with
  | zero => intro h i hi; exact (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    intro h i hi
    have pair : every p n = true ∧ p n = true := by
      exact Bool.and_eq_true_iff.mp h
    exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
      (fun hn => ih pair.1 i hn) (fun e => (congrArg p e).trans pair.2)

private def test (d a b : Nat) :=
  every (fun y => decide (d ∣ start+y → y=a ∨ y=b)) 110

private theorem endpoints {d a b y : Nat} (ok : test d a b=true)
    (bound : y<110) (hit : d ∣ start+y) : y=a ∨ y=b :=
  (of_decide_eq_true (every_sound _ _ ok y bound)) hit

private theorem takeLeft {x a b z : Nat} (h : x=a ∨ x=b) (e : z=b) (apart : x≠z) : x=a :=
  h.elim id (fun t => (apart (t.trans e.symm)).elim)

private theorem takeRight {x a b z : Nat} (h : x=a ∨ x=b) (e : z=a) (apart : x≠z) : x=b :=
  h.elim (fun t => (apart (t.trans e.symm)).elim) id

/-- These six row divisors admit no injective assignment to the 110 actual integers. -/
theorem obstruction (f : Fin 6 → Nat) (bound : ∀ i, f i<110)
    (hit : ∀ i, row i ∣ start+f i)
    (inj : ∀ {i j : Fin 6}, f i=f j → i=j) : False := by
  have apart (i j : Fin 6) (d : i≠j) : f i≠f j := fun h => d (inj h)
  have h0 := endpoints (d:=37) (a:=36) (b:=73) (by rfl) (bound 0) (hit 0)
  have h1 := endpoints (d:=41) (a:=32) (b:=73) (by rfl) (bound 1) (hit 1)
  have h2 := endpoints (d:=43) (a:=36) (b:=79) (by rfl) (bound 2) (hit 2)
  have h3 := endpoints (d:=47) (a:=32) (b:=79) (by rfl) (bound 3) (hit 3)
  have h4 := endpoints (d:=53) (a:=20) (b:=73) (by rfl) (bound 4) (hit 4)
  have h5 := endpoints (d:=59) (a:=20) (b:=79) (by rfl) (bound 5) (hit 5)
  have no73 : f 4≠73 := by
    intro e
    have x := takeLeft h0 e (apart 0 4 (by decide))
    have y := takeLeft h1 e (apart 1 4 (by decide))
    have a := takeRight h2 x (apart 2 0 (by decide))
    have b := takeRight h3 y (apart 3 1 (by decide))
    exact (apart 2 3 (by decide)) (a.trans b.symm)
  have no79 : f 5≠79 := by
    intro e
    have x := takeLeft h2 e (apart 2 5 (by decide))
    have y := takeLeft h3 e (apart 3 5 (by decide))
    have a := takeRight h0 x (apart 0 2 (by decide))
    have b := takeRight h1 y (apart 1 3 (by decide))
    exact (apart 0 1 (by decide)) (a.trans b.symm)
  have a := h4.elim id (fun t => (no73 t).elim)
  have b := h5.elim id (fun t => (no79 t).elim)
  exact (apart 4 5 (by decide)) (a.trans b.symm)

#print axioms obstruction

end PrimeWidth59Narrow
