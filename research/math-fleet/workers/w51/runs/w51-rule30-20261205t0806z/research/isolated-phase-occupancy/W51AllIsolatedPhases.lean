import W51ForcedHalf

namespace W51.AllIsolatedPhases
open W51.ForcedHalf (step simulate)

def off : Nat → Bool := fun _ => false
def Isolated (w : Nat → Bool) := ∀ t, w t=true → w (t+1)=false
def Hits (w initial : Nat → Bool) (h : Nat) :=
  ∃ t, t<h ∧ w t=true ∧ simulate w initial t 0=w (t+1)
def Clears (p h : Nat) (initial : Nat → Bool) :=
  ∀ w : Nat → Bool, (∀ t, w (t+p)=w t) → (∃ t,w t=true) → Isolated w → Hits w initial h
def WhitePhases (p h : Nat) (initial : Nat → Bool) :=
  ∀ r : Fin p, ∃ t, t<h ∧ t%p=r.val ∧ simulate off initial t 0=false

private theorem masked (w initial : Nat → Bool) (h : Nat)
    (guard : ∀ t,t<h → w t=true →
      simulate w initial t 0=true ∨ simulate off initial t 0=true) :
    ∀ t,t≤h → simulate w initial t=simulate off initial t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev := ih (by omega)
    change step (w t) (simulate w initial t)=step false (simulate off initial t)
    rw [prev]
    cases b : w t with
    | false => rfl
    | true =>
      have black : simulate off initial t 0=true := by
        rcases guard t (by omega) b with left | right
        · exact (congrFun prev 0).symm.trans left
        · exact right
      funext j
      cases j with
      | zero => simp only [step,black,Bool.true_or]
      | succ j => rfl

/-- Up to the first white observation under an isolated black driver,
the forced and autonomous western configurations are identical. -/
theorem hits_iff (w initial : Nat → Bool) (h : Nat) (isolated : Isolated w) :
    Hits w initial h ↔ ∃ t,t<h ∧ w t=true ∧ simulate off initial t 0=false := by
  constructor
  · rintro ⟨t,ht,on,hit⟩
    apply Classical.byContradiction
    intro impossible
    have guard (i : Nat) (hi : i<h) (black : w i=true) : simulate off initial i 0=true := by
      cases e : simulate off initial i 0 with
      | false => exact False.elim (impossible ⟨i,hi,black,e⟩)
      | true => rfl
    have same := masked w initial h (fun i hi black => Or.inr (guard i hi black)) t (by omega)
    rw [same,guard t ht on,isolated t on] at hit <;> contradiction
  · rintro ⟨t,ht,on,white⟩
    apply Classical.byContradiction
    intro impossible
    have guard (i : Nat) (hi : i<h) (black : w i=true) : simulate w initial i 0=true := by
      cases e : simulate w initial i 0 with
      | false => exact False.elim (impossible ⟨i,hi,black,e.trans (isolated i black).symm⟩)
      | true => rfl
    have same := masked w initial h (fun i hi black => Or.inl (guard i hi black)) t (by omega)
    have black := guard t ht on
    rw [same,white] at black <;> contradiction

private theorem reduce_clock (w : Nat → Bool) (p : Nat) (period : ∀ t,w (t+p)=w t) (t : Nat) :
    w t=w (t%p) := by
  have through (a k : Nat) : w (a+p*k)=w a := by
    induction k with
    | zero => rw [Nat.mul_zero,Nat.add_zero]
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,period,ih]
  simpa only [Nat.mod_add_div] using through (t%p) (t/p)

private def pulse (p r t : Nat) := decide (t%p=r)

private theorem pulse_isolated (p r : Nat) (hp : 2≤p) (hr : r<p) :
    Isolated (pulse p r) := by
  intro t on
  have same : t%p=r := of_decide_eq_true on
  apply decide_eq_false
  have next : (t+1)%p=(r+1)%p := by
    rw [Nat.add_mod,same,Nat.mod_eq_of_lt (by omega : 1<p)]
  rw [next]
  by_cases small : r+1<p
  · rw [Nat.mod_eq_of_lt small]; omega
  · have endpt : r+1=p := by omega
    rw [endpt,Nat.mod_self]; omega

/-- Every nonwhite isolated p-periodic driver has a witness in the finite
window iff each of the p phases contains a white autonomous observation. -/
theorem clears_iff (p h : Nat) (hp : 2≤p) (initial : Nat → Bool) :
    Clears p h initial ↔ WhitePhases p h initial := by
  constructor
  · intro clear r
    let w := pulse p r.val
    have period (t : Nat) : w (t+p)=w t := by simp only [w,pulse,Nat.add_mod_right]
    have on : w r.val=true := decide_eq_true (Nat.mod_eq_of_lt r.isLt)
    have isolated : Isolated w := pulse_isolated p r.val hp r.isLt
    obtain ⟨t,ht,phase,white⟩ := (hits_iff w initial h isolated).mp
      (clear w period ⟨r.val,on⟩ isolated)
    exact ⟨t,ht,of_decide_eq_true phase,white⟩
  · intro white w period nonempty isolated
    obtain ⟨a,on⟩ := nonempty
    obtain ⟨t,ht,phase,black⟩ := white ⟨a%p,Nat.mod_lt _ (by omega)⟩
    have same : w t=w a :=
      (reduce_clock w p period t).trans ((congrArg w phase).trans (reduce_clock w p period a).symm)
    exact (hits_iff w initial h isolated).mpr ⟨t,ht,same.trans on,black⟩

#print axioms hits_iff
#print axioms clears_iff
end W51.AllIsolatedPhases
