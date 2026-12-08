import SunBitset

/-! Finite certificates for Sun's restricted four-square problem. -/

namespace SunFiniteCoverage

def Represents (n : Nat) : Prop :=
  ∃ a b c d x y : Nat, n = (2^a*3^b)^2 + (2^c*5^d)^2 + x^2 + y^2

abbrev Exponents := Nat × Nat × Nat × Nat

def offset (e : Exponents) : Nat :=
  (2^e.1 * 3^e.2.1)^2 + (2^e.2.2.1 * 5^e.2.2.2)^2

def mask (exponents : List Exponents) (rootBound : Nat) : Nat :=
  SunBitset.representedMask (exponents.map offset)
    ((List.range (rootBound+1)).map (fun r => r^2))

theorem mask_sound (exponents : List Exponents) (rootBound n : Nat)
    (witness : (mask exponents rootBound).testBit n = true) : Represents n := by
  obtain ⟨t, ht, x, hx, y, hy, eqn⟩ :=
    (SunBitset.representedMask_spec _ _ n).mp witness
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
  exact ⟨e.1,e.2.1,e.2.2.1,e.2.2.2,u,v,eqn⟩

/-- Multiplication by a power of four adds the same dyadic exponent
to each restricted root and scales both free coordinates. -/
theorem scale_four {n : Nat} (witness : Represents n) (k : Nat) : Represents (4^k*n) := by
  obtain ⟨a,b,c,d,x,y,rfl⟩ := witness
  refine ⟨k+a,b,k+c,d,2^k*x,2^k*y,?_⟩
  have four : 4^k = (2^k)^2 := calc
    4^k = ((2:Nat)^2)^k := rfl
    _ = (2^k)^2 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 2 k]
  rw [four]
  simp only [Nat.pow_add, Nat.pow_two, Nat.mul_add]
  ac_rfl

-- FINITE_BLOCK

/-- Exponent quadruples selected to cover the finite interval. The proof
uses only the resulting list and validates its full coverage in Lean. -/
def selected : List Exponents :=
  [(0,0,0,0), (1,1,2,0), (2,0,2,0), (0,1,0,0), (1,1,1,0), (0,0,0,1),
   (1,0,2,0), (0,1,0,1), (4,0,4,0), (2,1,4,0), (0,1,0,2), (4,1,3,0),
   (0,0,0,2), (3,0,2,1), (3,0,3,0), (0,2,1,0), (2,2,2,0), (0,0,4,0),
   (1,0,1,0), (4,1,5,0), (0,2,0,0), (0,0,1,0), (2,0,3,0), (3,1,4,0),
   (5,0,5,0), (1,3,2,0), (6,0,6,0), (4,0,6,0), (1,3,6,0), (0,3,0,0),
   (5,1,6,0), (2,3,5,0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 16386 in
private theorem interval_bits :
    (mask selected 128 >>> 2) % 2^16382 = 2^16382-1 := by
  decide +kernel

set_option exponentiation.threshold 16386 in
theorem initial_interval (n : Nat) (lo : 2 ≤ n) (hi : n < 16384) : Represents n := by
  apply mask_sound selected 128
  exact SunBitset.covers_interval (L := 2) (k := 16382) interval_bits n lo (by omega)

theorem scaled_interval (k n : Nat) (lo : 2 ≤ n) (hi : n < 16384) :
    Represents (4^k*n) :=
  scale_four (initial_interval n lo hi) k

end SunFiniteCoverage
