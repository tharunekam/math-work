import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace WilsonCRT

/-- Among more than n distinct integers in [0,H], two differ by g with
n*g ≤ H. Buckets of length floor(H/n)+1 avoid sorting the representatives. -/
theorem short_gap {n H : ℕ} (s : Finset ℕ) (hn : 0<n)
    (card : n<s.card) (inside : ∀ x ∈ s, x≤H) :
    ∃ a ∈ s, ∃ b ∈ s, a<b ∧ n*(b-a)≤H := by
  let L := H/n+1
  have pos : 0<L := Nat.succ_pos _
  have cover : H<n*L := Nat.lt_mul_div_succ H hn
  have maps : Set.MapsTo (fun x : ℕ => x/L) (s : Set ℕ) (Finset.range n : Finset ℕ) := by
    intro x hx
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).2 ((inside x hx).trans_lt cover))
  have fewer : (Finset.range n).card<s.card := by simpa using card
  obtain ⟨x,hx,y,hy,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to fewer maps
  have bound {i j : ℕ} (e : i/L=j/L) : n*(j-i)≤H := by
    have hi := Nat.mod_add_div i L
    have hj := Nat.mod_add_div j L
    rw [e] at hi
    have rem := Nat.mod_lt j pos
    have small : j-i<L := by omega
    have rounded : j-i≤H/n := Nat.le_of_lt_succ small
    exact (Nat.mul_le_mul_left n rounded).trans (Nat.mul_div_le H n)
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨x,hx,y,hy,h,bound eq⟩
  · exact ⟨y,hy,x,hx,h,bound eq.symm⟩

theorem short_gap_of_card_succ {n D : ℕ} (s : Finset ℕ) (hn : 0<n)
    (card : s.card=n+1) (inside : ∀ x ∈ s, x<D) :
    ∃ a ∈ s, ∃ b ∈ s, a<b ∧ n*(b-a)≤D-1 := by
  apply short_gap s hn (by omega)
  intro x hx
  have h := inside x hx
  omega

theorem dvd_pred_of_modEq_one {p g : ℕ} (hg : 1≤g) (hm : g ≡ 1 [MOD p]) :
    p ∣ g-1 := by
  have eq : g-1+1=g := by omega
  have lifted : (g-1)+1 ≡ 0+1 [MOD p] := by simpa only [eq, zero_add] using hm
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 lifted)

/-- A globally consistent sign for the nonzero CRT coordinates gives a
positive earlier consecutive-product witness for the entire squarefree support. -/
theorem signed_gap_witness (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (g : ℕ) (hg : 2≤g)
    (residues : (∀ p ∈ S, p ∣ g ∨ p ∣ g+1) ∨ (∀ p ∈ S, p ∣ g ∨ p ∣ g-1)) :
    ∃ r : ℕ, 1≤r ∧ r≤g ∧ (∏ p ∈ S, p) ∣ r*(r+1) := by
  have primes : ∀ p ∈ S, Prime p := fun p hp => Nat.prime_iff.mp (hprime p hp)
  rcases residues with plus | minus
  · refine ⟨g, by omega, le_rfl, Finset.prod_primes_dvd _ primes ?_⟩
    intro p hp
    rcases plus p hp with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  · refine ⟨g-1, by omega, by omega, ?_⟩
    have pred : g-1+1=g := by omega
    rw [pred]
    apply Finset.prod_primes_dvd _ primes
    intro p hp
    rcases minus p hp with h | h
    · exact dvd_mul_of_dvd_right h _
    · exact dvd_mul_of_dvd_left h _

#print axioms short_gap
#print axioms short_gap_of_card_succ
#print axioms dvd_pred_of_modEq_one
#print axioms signed_gap_witness
end WilsonCRT
