import RamseyErrorCounting
import Mathlib.Tactic

namespace Erdos77CleanSizeTransfer

open Erdos77GreedyIndependence

theorem density {V : Type} (E : V → V → Bool) (sym : ∀ x y,E x y=E y x)
    (refl : ∀ x,E x x=true) (S : List V) (C : ℕ)
    (cap : ∀ P : List V, P⊆S → P.Pairwise (fun x y => E x y=false) → P.length≤C) :
    S.length*S.length ≤ C*(S.length+2*edges E S) := by
  obtain ⟨P,hsub,hclean,hmass⟩ := independence_edge_bound E sym refl S
  exact hmass.trans (Nat.mul_le_mul_right _ (cap P hsub hclean))

theorem power_gain (N e C k t m s : ℕ) (hN : 0<N)
    (hmass : N*N ≤ C*(N+2*e)) (hcap : C<k*2^m)
    (hlower : k*2^t≤N) (hscale : m+s≤t) :
    N*2^s<N+2*e := by
  have hpow : 2^(m+s)≤2^t := Nat.pow_le_pow_right (by decide) hscale
  have hmult : (k*2^m)*2^s≤N := by
    rw [Nat.mul_assoc,← Nat.pow_add]
    exact (Nat.mul_le_mul_left _ hpow).trans hlower
  by_contra! h
  have hx := Nat.mul_le_mul_left C h
  have hp : 0<N*2^s := Nat.mul_pos hN (Nat.pow_pos (by decide))
  have hy := Nat.mul_lt_mul_of_pos_right hcap hp
  have hz := Nat.mul_le_mul_left N hmult
  nlinarith

end Erdos77CleanSizeTransfer
#print axioms Erdos77CleanSizeTransfer.density
#print axioms Erdos77CleanSizeTransfer.power_gain
