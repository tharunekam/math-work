import W51ForcedRunJump

/-! For a periodic input with a single run of black ticks and a single
run of white ticks, replace the complete spacetime test by an
autonomous sampled map and one residue test per full period. -/
namespace W51.ForcedRunReturn

open W51.ForcedPacked W51.ForcedRunClock W51.ForcedRunResidue W51.ForcedRunJump

def period (d g : Nat) := d+g+2
def drive (d g t : Nat) := decide (t%period d g≤d)

def advance (d g n : Nat) :=
  rows (fun _ => false) (burst d (n/2^(d+1))) (g+1)

def sample (d g seed : Nat) : Nat → Nat
  | 0 => seed
  | k+1 => advance d g (sample d g seed k)

private theorem atPhase (d g k i : Nat) (small : i<period d g) :
    drive d g (period d g*k+i)=decide (i≤d) := by
  rw [drive,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt small]

private theorem block (d g k : Nat) : Run (drive d g) (period d g*k) d := by
  constructor
  · intro j early
    rw [atPhase d g k j (by unfold period; omega),decide_eq_true early]
  · rw [Nat.add_assoc,atPhase d g k (d+1) (by unfold period; omega)]
    exact decide_eq_false (by omega)

private theorem follows_white (w : Nat → Bool) (seed A j : Nat)
    (white : ∀ i, i<j → w (A+i)=false) :
    rows w seed (A+j)=rows (fun _ => false) (rows w seed A) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change tick (w (A+j)) (rows w seed (A+j))=tick false (rows (fun _ => false) (rows w seed A) j)
    rw [white j (by omega),ih (fun i hi => white i (by omega))]

theorem period_step (d g seed k : Nat)
    (matching : rows (drive d g) seed (period d g*k)%2^(d+1)=base d) :
    rows (drive d g) seed (period d g*(k+1))=
      advance d g (rows (drive d g) seed (period d g*k)) := by
  let A := period d g*k
  let n := rows (drive d g) seed A
  let q := n/2^(d+1)
  have start : n=lift d q := by
    have eq := Nat.div_add_mod n (2^(d+1))
    rw [show n%2^(d+1)=base d from matching] at eq
    exact eq.symm
  have black := driven_state (drive d g) seed A d q (block d g k) start
  have white (i : Nat) (small : i<g+1) : drive d g (A+(d+1)+i)=false := by
    rw [Nat.add_assoc,atPhase d g k (d+1+i) (by unfold period; omega)]
    exact decide_eq_false (by omega)
  have next := follows_white (drive d g) seed (A+(d+1)) (g+1) white
  rw [black] at next
  have date : period d g*(k+1)=A+(d+1)+(g+1) := by
    rw [Nat.mul_succ]
    change A+period d g=A+(d+1)+(g+1)
    unfold period
    omega
  rw [date]
  exact next

private theorem physical_match (d g seed k : Nat)
    (safe : ∀ t, ¬Hit (drive d g) seed t) :
    rows (drive d g) seed (period d g*k)%2^(d+1)=base d := by
  let A := period d g*k
  let n := rows (drive d g) seed A
  obtain ⟨v,ord⟩ := exact_order_exists (3*n+2) (by omega)
  have eq : v=d := by
    apply Classical.byContradiction
    intro ne
    exact safe (A+min v d) ((first_in_run (drive d g) seed A d v (block d g k) ord).2.1 ne)
  subst v
  exact (exact_residue n d).mp ord

/-- Absence of a physical witness for the entire infinite periodically
driven half is equivalent to one explicit congruence on every iterate
of the return map. The first state can be any finite western row. -/
theorem no_hit_iff_return (d g seed : Nat) :
    (∀ t, ¬Hit (drive d g) seed t) ↔ ∀ k, sample d g seed k%2^(d+1)=base d := by
  constructor
  · intro safe
    have actual (k : Nat) : rows (drive d g) seed (period d g*k)=sample d g seed k := by
      induction k with
      | zero => rfl
      | succ k ih => exact (period_step d g seed k (physical_match _ _ _ k safe)).trans (congrArg (advance d g) ih)
    intro k
    rw [←actual]
    exact physical_match _ _ _ k safe
  · intro all
    have actual (k : Nat) : rows (drive d g) seed (period d g*k)=sample d g seed k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have matchesAt : rows (drive d g) seed (period d g*k)%2^(d+1)=base d := by rw [ih,all]
        exact (period_step d g seed k matchesAt).trans (congrArg (advance d g) ih)
    intro t hit
    let k := t/period d g
    let j := t%period d g
    have date : period d g*k+j=t := Nat.div_add_mod _ _
    have bound : j≤d := of_decide_eq_true hit.1
    have ord := (exact_residue (rows (drive d g) seed (period d g*k)) d).mpr
      (show rows (drive d g) seed (period d g*k)%2^(d+1)=base d by rw [actual,all])
    have no := (first_in_run (drive d g) seed (period d g*k) d d (block d g k) ord).2.2 rfl j bound
    exact no (date.symm ▸ hit)

#print axioms period_step
#print axioms no_hit_iff_return
end W51.ForcedRunReturn
