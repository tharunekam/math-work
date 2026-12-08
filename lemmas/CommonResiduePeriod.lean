prelude
import Init.Data.Nat.Lcm
import Init.Data.Nat.Dvd
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Init.Omega

/-! The full vector of labelled modular tests has period the least common multiple of its individual moduli. -/
namespace CommonResiduePeriod

theorem shift_iff {n h : Nat} (lt : h < n) (delta : Nat) :
    (∀ e : Nat, e % n = h ↔ (e + delta) % n = h) ↔ n ∣ delta := by
  constructor
  · intro all
    have got := (all h).mp (Nat.mod_eq_of_lt lt)
    have recov := Nat.mod_add_div (h+delta) n
    rw [got] at recov
    exact ⟨(h+delta)/n, by omega⟩
  · intro divides e
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd divides, Nat.add_zero, Nat.mod_mod]

def periods : List Nat → Nat
  | [] => 1
  | n :: ns => Nat.lcm n (periods ns)

theorem periods_dvd (ns : List Nat) (delta : Nat) :
    periods ns ∣ delta ↔ ∀ n ∈ ns, n ∣ delta := by
  induction ns with
  | nil => simp [periods, Nat.one_dvd]
  | cons n ns ih =>
    constructor
    · intro h k hk
      rcases List.mem_cons.mp hk with rfl | tail
      · exact Nat.dvd_trans (Nat.dvd_lcm_left _ _) h
      · exact ih.mp (Nat.dvd_trans (Nat.dvd_lcm_right _ _) h) k tail
    · intro h
      exact Nat.lcm_dvd (h n (.head _)) (ih.mpr (fun k hk => h k (.tail _ hk)))

end CommonResiduePeriod
