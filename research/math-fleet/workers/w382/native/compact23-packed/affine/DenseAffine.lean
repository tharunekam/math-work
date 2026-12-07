import AdjacentBase
import ForwardCap29

namespace Erdos142Interval90.DenseAffine
open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema FourTermInterval.AffineCover

abbrev capacities : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17]
def bank : List (Nat × Nat) := [(4,3), (7,5), (12,8), (14,9), (16,10), (18,11), (20,12), (22,13), (24,14), (26,15), (29,17)]

theorem bank_sound : BankSound bank := by
  intro w b member s free
  have fits : bank.all (fun r => decide (bound capacities r.1 = r.2)) = true := by decide +kernel
  have value : bound capacities w = b :=
    of_decide_eq_true (List.all_eq_true.mp fits (w,b) member)
  have caps : CapsValid capacities := ForwardCap29.all
  rw [←value]
  exact bound_sound caps free 0 w (by omega)

def Good (word : Nat) := ∀ s : Nat → Bool, Free s 90 → mask s 0 45 = word → count s 0 90 ≤ 40

def Family (words : List Nat) := ∀ w ∈ words, Good w

theorem from_certificate {w : Nat} (t : Certificate)
    (checked : fastCheck 90 40 bank t (AdjacentHalves.sites w true) (AdjacentHalves.sites w false) = true) :
    Good w := by
  intro s free fixed
  exact sound bank_sound free t _ _ (fun _ h => AdjacentHalves.on_sites fixed h)
    (fun _ h => AdjacentHalves.on_sites fixed h) ((fastCheck_eq _ _ _ _ _ _).symm.trans checked)

theorem add {w : Nat} {ws : List Nat} (head : Good w) (tail : Family ws) : Family (w::ws) := by
  intro v member
  rcases List.mem_cons.mp member with equal | rest
  · simpa only [equal] using head
  · exact tail v rest

theorem empty : Family [] := by intro w h; exact False.elim (List.not_mem_nil h)

theorem append {xs ys : List Nat} (left : Family xs) (right : Family ys) : Family (xs++ys) := by
  intro w h
  rcases List.mem_append.mp h with hx | hy
  · exact left w hx
  · exact right w hy

theorem opposite {word : Nat} (ok : Good word) {s : Nat → Bool} (free : Free s 90)
    (fixed : mask s 0 45 = word) (left : count s 0 45 = 23) : count s 45 45 ≤ 17 := by
  have total := ok s free fixed
  have halves := count_append s 0 45 45
  omega

#print axioms bank_sound
#print axioms from_certificate
#print axioms opposite
end Erdos142Interval90.DenseAffine
