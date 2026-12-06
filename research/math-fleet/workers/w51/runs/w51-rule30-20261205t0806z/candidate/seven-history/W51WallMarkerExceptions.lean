import W51WallFiveMarker
import W51WallFibreExceptions

/-! For a 5(n+1)-step inverse stack, the excluded terminal dictionary
can use blocks of just 14n+15 fixed bits. The following free suffix
may cross the end of the chosen finite encoding and is supplied by
the actual row. -/
namespace W51.WallMarkerExceptions

open W51.WallFiveMarker W51.WallFibreExceptions W51.SevenHistory
open W51.WallCascadePhysical W51.WallFullFibre W51.WallReverse W51.ForcedHalf

def code (n : Nat) := pack (fun j => (construction n).marker.prefix.getD j false) (14*n+15) 0
def radix (n : Nat) := 2^(14*n+15)
def missed (n high blocks : Nat) := bank (radix n) (code n) high blocks

theorem missed_size (n high blocks : Nat) :
    (missed n high blocks).length=high*(radix n-1)^blocks :=
  bank_length _ _ _ _ (packed_bound _ _ _)

private theorem occurrence (n i y : Nat) (found : (y/(radix n)^i)%(radix n)=code n) :
    read y.testBit ((14*n+15)*i) (14*n+15)=(construction n).marker.prefix := by
  rw [← specified_length n]
  apply W51.WallFibreExceptions.read_list
  intro j hj
  have inside : j<14*n+15 := by simpa only [specified_length] using hj
  have eq := congrArg (fun a : Nat => a.testBit j) found
  change ((y/(2^(14*n+15))^i)%(2^(14*n+15))).testBit j=(code n).testBit j at eq
  rw [← Nat.pow_mul,Nat.testBit_mod_two_pow,decide_eq_true inside,Bool.true_and,
    Nat.testBit_div_two_pow,code,packed_value _ _ _ _ inside,Nat.zero_add] at eq
  simpa only [Nat.add_comm j ((14*n+15)*i)] using eq

theorem all_histories_or_listed {w X} (ex : Evolves w X) (n high blocks y : Nat)
    (small : y<high*(radix n)^blocks) (last : ∀ j, X (5*(n+1)) j=y.testBit j)
    (finite : ∃ K, ∀ j, K≤j → X 0 j=false) :
    y∈missed n high blocks ∨ ∀ v b : Nat → Bool,
      let k := 5*(n+1)
      let u := lift v b k (X k)
      (∃ K, ∀ j, K≤j → u j=false) ∧ simulate v u k=X k ∧
      ∀ t, t<k → simulate v u t 0=b t := by
  rcases alternative (radix n) (code n) high blocks y (Nat.two_pow_pos _) small with inside|⟨i,_,hit⟩
  · exact Or.inl inside
  · right
    intro v b
    have observed := occurrence n i y hit
    rw [← show X (5*(n+1))=y.testBit from funext last] at observed
    have full := physical_histories ex n ((14*n+15)*i) finite observed v b
    exact ⟨full.1,full.2.1,full.2.2.1⟩

#print axioms missed_size
#print axioms all_histories_or_listed
end W51.WallMarkerExceptions
