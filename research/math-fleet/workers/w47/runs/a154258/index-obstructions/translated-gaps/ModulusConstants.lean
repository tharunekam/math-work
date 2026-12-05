module
public import Init
public import Init.Data.List.Lemmas

@[expose] public section
namespace A154258.Gaps.ModulusConstants

def primes : List Nat := [3,5,7,11,13,17,19,23,29,31]
def product (xs : List Nat) : Nat := xs.foldl (· * ·) 1
def D : Nat := 500 * product primes
def A : Nat := 2451 * product primes - (primes.map (fun p => D/p)).sum
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

def elementary : List Nat → Nat → Nat
  | [],0 => 1
  | [],_+1 => 0
  | _::_,0 => 1
  | x::xs,k+1 => elementary xs (k+1) + x*elementary xs k

def headNum : Nat := ((List.range 11).map (fun i =>
  elementary (primes.map (fun p => D/p)) i * A^(32-i) * (fac 32 / fac (32-i)))).sum
def headDen : Nat := D^32 * fac 32 * 58905
def tailNum : Nat := 2304 * 2^45 * product (primes.map (fun p => p+8))
def tailDen : Nat := 10^37 * 148 * product primes

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
theorem rare_bound :
    D = 50140122532500 ∧ A = 192352710695315 ∧
    8*A*100 < 45*69*D ∧
    10^19 * (headNum * tailDen + tailNum * headDen) < headDen * tailDen := by decide

end A154258.Gaps.ModulusConstants
#print axioms A154258.Gaps.ModulusConstants.rare_bound
