import CertifiedAxisSeed
import SeedPrimeSupport

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace A154258.AxisDoubling.Seed
open A154258.AxisDoubling

def Domain (g : Gate) : Prop :=
  1 < g.q ∧ g.q < 4849845 ∧ isDivisorCandidate g.q=true ∧
  g.q∣seedModulus ∧ (seedResidue:ZMod g.q)^2=(g.m2:ZMod g.q)
instance (g : Gate) : Decidable (Domain g) := by unfold Domain; infer_instance

private theorem allDomains : allChunks.all (fun c=>c.all (fun g=>decide (Domain g)))=true := by
  decide +kernel

theorem actual_index {m p n : ℕ} (sq : Bool) (prime : p.Prime)
    (root : m≡seedResidue [MOD seedModulus]) (eqn : Equation sq m p n)
    (par : if sq then n%3≠0 else n%3=0) :
    n%9888905459623703186974934643609600000∈labels736 sq := by
  apply all_indices
  · cases sq with
    | false => simpa [labelsBase] using par
    | true =>
      change n%3≠0 at par
      change n%3∈[1,2]
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
  · intro packet hpacket g hg
    have inside := List.all_eq_true.mp allDomains packet hpacket
    have dom : Domain g := of_decide_eq_true (List.all_eq_true.mp inside g hg)
    exact true_gate_admits g sq root eqn par prime dom

private theorem far_ordinary {k s m p : ℕ} (large : 23 ≤ m) (cap : m < Nat.fib k)
    (far : 2*k+1 ≤ s) : p+Nat.fib s ≠ m^2+2 := by
  have gap := Nat.fib_mono far
  rw [Nat.fib_two_mul_add_one] at gap
  have h := Nat.pow_le_pow_left (show m+1 ≤ Nat.fib k by omega) 2
  intro eqn
  nlinarith [Nat.zero_le p]

private theorem far_square {k t m p : ℕ} (large : 23 ≤ m) (cap : m < Nat.fib k)
    (far : k ≤ t) : p+Nat.fib t^2 ≠ m^2+9 := by
  have gap := Nat.fib_mono far
  have h := Nat.pow_le_pow_left (show m+1 ≤ Nat.fib t by omega) 2
  intro eqn
  nlinarith [Nat.zero_le p]

theorem ordinary_line_impossible {m p s : ℕ} (prime : p.Prime)
    (root : m≡seedResidue [MOD seedModulus]) (large : 23 ≤ m)
    (cap : m < Nat.fib 4944452729811851593487467321804799996) (valid : s%3=0) :
    p+Nat.fib s ≠ m^2+2 := by
  intro eqn
  have hit := actual_index false prime root (show Equation false m p s from eqn) valid
  have bound : 9888905459623703186974934643609599997 ≤ s ∨ s=3 := by
    by_cases low : s < 9888905459623703186974934643609599997
    · rw [Nat.mod_eq_of_lt (show s < 9888905459623703186974934643609600000 by omega)] at hit
      simp only [labels736,List.mem_cons,List.not_mem_nil,or_false] at hit
      omega
    · omega
  rcases bound with big|central
  · exact far_ordinary large cap (by omega) eqn
  · rw [central] at eqn
    have v : Nat.fib 3=2 := by decide
    rw [v] at eqn
    have val : p=m^2 := by omega
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (val ▸ prime)

theorem square_line_impossible {m p t : ℕ} (prime : p.Prime)
    (root : m≡seedResidue [MOD seedModulus]) (large : 23 ≤ m)
    (cap : m < Nat.fib 4944452729811851593487467321804799996) (valid : t%3≠0) :
    p+Nat.fib t^2 ≠ m^2+9 := by
  intro eqn
  have hit := actual_index true prime root (show Equation true m p t from eqn) valid
  have bound : 4944452729811851593487467321804799996 ≤ t ∨ t=4 := by
    by_cases low : t < 4944452729811851593487467321804799996
    · rw [Nat.mod_eq_of_lt (show t < 9888905459623703186974934643609600000 by omega)] at hit
      simp only [labels736,List.mem_cons,List.not_mem_nil,or_false] at hit
      omega
    · omega
  rcases bound with big|central
  · exact far_square large cap big eqn
  · rw [central] at eqn
    have v : Nat.fib 4^2=9 := by decide
    rw [v] at eqn
    have val : p=m^2 := by omega
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (val ▸ prime)

private theorem no_divisor {q p : ℕ} (prime : p.Prime) (lo : 1 < q) (hi : q < p)
    (zero : (p:ZMod q)=0) : False := by
  rcases prime.eq_one_or_self_of_dvd q ((ZMod.natCast_eq_zero_iff p q).mp zero) with one|same <;> omega

theorem five_exceptions_impossible {m p : ℕ} (prime : p.Prime)
    (root : m≡seedResidue [MOD seedModulus]) (large : 23 ≤ m) :
    ¬(p=m^2+6 ∨ p=m^2+4 ∨ p=m^2+2 ∨ p+24=m^2 ∨ p+54=m^2) := by
  have h3 : (m:ZMod 3)^2=1 := root_cast root (by decide +kernel) (by decide +kernel)
  have h5 : (m:ZMod 5)^2=4 := root_cast root (by decide +kernel) (by decide +kernel)
  have h17 : (m:ZMod 17)^2=13 := root_cast root (by decide +kernel) (by decide +kernel)
  have mb := Nat.pow_le_pow_left large 2
  rintro (e|e|e|e|e)
  · apply no_divisor prime (by decide : 1 < 5) (by omega)
    have cast := congrArg (fun n : ℕ => (n:ZMod 5)) e
    push_cast at cast
    rw [h5] at cast
    exact cast.trans (by decide +kernel)
  · apply no_divisor prime (by decide : 1 < 17) (by omega)
    have cast := congrArg (fun n : ℕ => (n:ZMod 17)) e
    push_cast at cast
    rw [h17] at cast
    exact cast.trans (by decide +kernel)
  · apply no_divisor prime (by decide : 1 < 3) (by omega)
    have cast := congrArg (fun n : ℕ => (n:ZMod 3)) e
    push_cast at cast
    rw [h3] at cast
    exact cast.trans (by decide +kernel)
  · apply no_divisor prime (by decide : 1 < 5) (by omega)
    have cast := congrArg (fun n : ℕ => (n:ZMod 5)) e
    push_cast at cast
    rw [h5] at cast
    have equal : (p:ZMod 5)+24=(0:ZMod 5)+24 := cast.trans (by decide +kernel)
    exact add_right_cancel equal
  · apply no_divisor prime (by decide : 1 < 5) (by omega)
    have cast := congrArg (fun n : ℕ => (n:ZMod 5)) e
    push_cast at cast
    rw [h5] at cast
    have equal : (p:ZMod 5)+54=(0:ZMod 5)+54 := cast.trans (by decide +kernel)
    exact add_right_cancel equal

#print axioms actual_index
#print axioms ordinary_line_impossible
#print axioms square_line_impossible
#print axioms five_exceptions_impossible
end A154258.AxisDoubling.Seed
