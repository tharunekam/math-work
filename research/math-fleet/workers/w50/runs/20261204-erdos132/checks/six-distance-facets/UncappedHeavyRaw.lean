module
prelude
public import UncappedHeavyMask
public import Init.Data.Nat.Div.Lemmas
@[expose] public section
namespace Erdos132.UncappedHeavyCover

def spokesOf (raw i : Nat) : Fin 5 := ⟨digit raw i,Nat.mod_lt _ (by decide)⟩

theorem same_digits (n s t : Nat) (hs : s<5^n) (ht : t<5^n)
    (eq : ∀i,i<n → digit s i=digit t i) : s=t := by
  induction n generalizing s t with
  | zero => simp only [Nat.pow_zero] at hs ht; omega
  | succ n ih =>
    have heads : s%5=t%5 := by simpa [digit] using eq 0 (Nat.zero_lt_succ n)
    have tails (i : Nat) (hi : i<n) : digit (s/5) i=digit (t/5) i := by
      have more:=eq (i+1) (Nat.succ_lt_succ hi)
      simpa only [digit,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm 5] using more
    rw [Nat.pow_succ] at hs ht
    have left : s/5<5^n := by omega
    have right : t/5<5^n := by omega
    have both:=ih _ _ left right tails
    omega

theorem registered_raw {raw : Nat} {allowed : List Nat} (small : raw<78125)
    (bounds : ∀t∈allowed,t<78125) (got : ∃t∈allowed, Exact (spokesOf raw) t) :
    raw∈allowed := by
  obtain ⟨t,member,digits⟩:=got
  have eq:=same_digits 7 raw t small (bounds t member) digits
  simpa only [eq] using member

end Erdos132.UncappedHeavyCover
#print axioms Erdos132.UncappedHeavyCover.registered_raw
end
