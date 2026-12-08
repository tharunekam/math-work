import Init

namespace ResidualTable

set_option exponentiation.threshold 1600000

def modulus : Nat := 53^786432+1
def exponent : Nat := 1572864

def excludes (c : Nat) : Bool :=
  Nat.gcd modulus ((2*c)^exponent - 1) == 1

def candidates : List Nat := (List.range 65).map (fun j => 4*j+1)

theorem through257 : candidates.all excludes = true := by decide +kernel

theorem entry {c : Nat} (bound : c ≤ 257) (res : c % 4 = 1) :
    Nat.gcd modulus ((2*c)^exponent-1) = 1 := by
  have mem : c ∈ candidates := by
    refine List.mem_map.mpr ⟨c/4, List.mem_range.mpr (by omega), ?_⟩
    omega
  exact beq_iff_eq.mp ((List.all_eq_true.mp through257) c mem)

end ResidualTable
