import W51ForcedPrefixes

/-! Temporal periodicity gives a quantitative obstruction to a white
western tail. If a nonwhite wall supports a temporally p-periodic
western trajectory, every 2p consecutive cells in every row contain
black. A finite block of 2p white cells would pin two adjacent columns
white for a full clock and force the wall itself to stay white. -/
namespace W51.WallPeriodicGap

open W51.ForcedHalf W51.ForcedPrefixes

def Periodic {α : Type} (p : Nat) (a : Nat → α) := ∀ t, a (t+p)=a t

theorem reduce_phase {α : Type} {a : Nat → α} {p : Nat} (pos : 0<p)
    (per : Periodic p a) (t : Nat) : a t=a (t%p) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases early : t<p
    · rw [Nat.mod_eq_of_lt early]
    · have eq : t-p+p=t := by omega
      have back := per (t-p)
      have rem := Nat.add_mod_right (t-p) p
      rw [eq] at back rem
      exact back.trans ((ih (t-p) (by omega)).trans (congrArg a rem.symm))

private theorem pin_wall {w X} (ex : Evolves w X) (j : Nat)
    (a : ∀ t, X t j=false) (b : ∀ t, X t (j+1)=false) :
    ∀ t, w t=false := by
  induction j with
  | zero =>
    intro t
    have eq := ex.1 t
    rw [a (t+1),a t,b t] at eq
    cases h : w t with
    | false => rfl
    | true => rw [h] at eq; exact Bool.noConfusion eq
  | succ j ih =>
    apply ih _ a
    intro t
    have eq := ex.2 t j
    rw [a (t+1),a t,b t] at eq
    cases h : X t j with
    | false => rfl
    | true => rw [h] at eq; exact Bool.noConfusion eq

private theorem white_cone {w X} (ex : Evolves w X) (T L B : Nat)
    (white : ∀ j, L≤j → j<B → X T j=false) (t j : Nat)
    (left : L+t≤j) (right : j+t<B) : X (T+t) j=false := by
  induction t generalizing j with
  | zero => exact white j left right
  | succ t ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [show T+(t+1)=T+t+1 by omega,ex.2 (T+t) j,
        ih (j+2) (by omega) (by omega),ih (j+1) (by omega) (by omega),
        ih j (by omega) (by omega)]
      rfl

theorem bounded_gaps {w X} (ex : Evolves w X) (p : Nat) (pos : 0<p)
    (per : ∀ j, Periodic p (fun t => X t j)) (on : ∃ t, w t=true)
    (T L : Nat) : ∃ j, L≤j ∧ j<L+2*p ∧ X T j=true := by
  classical
  apply Classical.byContradiction
  intro empty
  have white (j : Nat) (lo : L≤j) (hi : j<L+2*p) : X T j=false := by
    cases e : X T j with
    | false => rfl
    | true => exact False.elim (empty ⟨j,lo,hi,e⟩)
  let m := L+p-1
  have pair (j : Nat) (lo : m≤j) (hi : j≤m+1) (t : Nat) : X (T+t) j=false := by
    have clock : Periodic p (fun r => X (T+r) j) := fun r => by
      exact (show X (T+(r+p)) j=X (T+r) j by rw [←Nat.add_assoc,per j])
    have h := reduce_phase pos clock t
    change X (T+t) j=X (T+t%p) j at h
    rw [h]
    have rem := Nat.mod_lt t pos
    exact white_cone ex T L (L+2*p) white (t%p) j
      (by dsimp only [m] at lo; omega) (by dsimp only [m] at hi; omega)
  have all (j : Nat) (lo : m≤j) (hi : j≤m+1) (t : Nat) : X t j=false := by
    let k := T*p
    have wide : T≤k := by
      simpa only [k,Nat.mul_one] using Nat.mul_le_mul_left T pos
    have many (n : Nat) : X (t+n*p) j=X t j := by
      induction n with
      | zero => simp
      | succ n ih => simpa only [Nat.succ_mul,←Nat.add_assoc,per j] using ih
    have eq := many T
    have seen := pair j lo hi (t+k-T)
    rw [show T+(t+k-T)=t+k by omega] at seen
    exact eq.symm.trans seen
  obtain ⟨t,yes⟩ := on
  have no := pin_wall ex m (all m (by omega) (by omega)) (all (m+1) (by omega) (by omega)) t
  exact Bool.noConfusion (no.symm.trans yes)

#print axioms reduce_phase
#print axioms bounded_gaps
end W51.WallPeriodicGap
