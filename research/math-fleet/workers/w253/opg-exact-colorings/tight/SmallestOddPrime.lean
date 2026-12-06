import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Find

namespace OMA.EricksonBoundary

def LeastMissing (g p : Nat) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ ¬p ∣ g ∧ ∀ q < p, q.Prime → q ≠ 2 → q ∣ g

theorem exists_least_missing (g : Nat) (hg : 0 < g) : ∃ p, LeastMissing g p := by
  let q := (2*g+1).minFac
  have hp : q.Prime := Nat.minFac_prime (by omega : 2*g+1 ≠ 1)
  have hd : q ∣ 2*g+1 := Nat.minFac_dvd _
  have odd : q ≠ 2 := by
    intro he
    have h := hd
    rw [he] at h
    omega
  have miss : ¬q ∣ g := by
    intro h
    have hmul : q ∣ 2*g := dvd_mul_of_dvd_right h 2
    have hdif := Nat.dvd_sub hd hmul
    have : q ∣ 1 := by simpa only [Nat.add_sub_cancel_left] using hdif
    exact hp.not_dvd_one this
  have witnessed : ∃ p : Nat, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ g := ⟨q,hp,odd,miss⟩
  obtain ⟨pp,p2,pg⟩ := Nat.find_spec witnessed
  refine ⟨Nat.find witnessed,pp,p2,pg,?_⟩
  intro a al ap a2
  by_cases divides : a ∣ g
  · exact divides
  · exact (Nat.find_min witnessed al ⟨ap,a2,divides⟩).elim

theorem small_missing {g p : Nat} (h : LeastMissing g p) (limit : p < 29) :
    p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by
  have table : ∀ i : Fin 29, i.val.Prime → i.val≠2 →
      i.val=3 ∨ i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 := by
    decide +kernel
  exact table ⟨p,limit⟩ h.1 h.2.1

#print axioms exists_least_missing
#print axioms small_missing
end OMA.EricksonBoundary
