import RegularOrders

/-! Products (k+1)p may lie in the exact two-square interval of the degree schedule. -/
namespace Ramsey552.InteriorOrders
open RegularOrders

/-- Aligning the prime parameter with an even degree gives a specific interior order. -/
theorem band {k c : Nat} (room : (c+1)*(c+1)≤2*k) :
    (k+c+1)^2≤(k+1)*(k+2*c+3) ∧ (k+1)*(k+2*c+3)<(k+c+3)^2 := by
  simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_left_comm k 2] at *
  grind

/-- An anchor of degree k on (k+1)p vertices produces a supported order in this band. -/
theorem supported {k c p : Nat} (room : (c+1)*(c+1)≤2*k) (pencil : p=k+2*c+3)
    (anchor : ExistsAt k ((k+1)*p)) :
    ∃ n, (k+c+1)^2≤n ∧ n<(k+c+3)^2 ∧ ExistsAt k n := by
  subst p
  exact ⟨_,(band room).1,(band room).2,anchor⟩

#print axioms band
#print axioms supported
end Ramsey552.InteriorOrders
