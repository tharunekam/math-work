import FourEndpoint
import MuirheadBalance

namespace MO121687.Full
open Finset MvPolynomial

/-- Coefficientwise rectangular rounding on the cumulative variables of the
original problem. Its type is definitionally the R1.H1 premise. -/
theorem h1_original (n r : ℕ) (_ : 4≤n) (hr : r<n) :
    let x : Fin n → Poly (Fin n) := fun k => ∑ i ∈ univ.filter (fun i => i≤k),X i
    ∀ m, ((∏ i,x i)^r).coeff m ≤
      (C (1/(n.choose r:ℚ))* ∑ t ∈ univ.powersetCard r, ∏ i∈t,(x i)^n).coeff m := by
  let x : Fin n → Poly (Fin n) := fun k => ∑ i ∈ univ.filter (fun i => i≤k),X i
  have hp (i) : Positive (x i) := Positive.sum _ _ fun k _ => Positive.var k
  have hchain (i j : Fin n) (hij : i≤j) : Below (x i) (x j) := by
    intro m
    simp only [x,coeff_sum]
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans hij⟩
    · exact fun k _ _ => Positive.var k m
  exact rectangular x hp hchain hr.le

/-- Complete H2 reduction to arithmetical q=0 grid certificates and
three/four-variable finite endpoints. The target matches the R1.H2 premise. -/
theorem h2_original (four : EndpointFour)
    (small : ∀ n, 5≤n → n<40 → ZeroCertificates n 2)
    (ends : ∀ n, 4≤n → n<40 → Endpoint n)
    (large : ∀ n, 40≤n → ZeroCertificates n 0)
    (n : ℕ) (hn : 4≤n) (A : Fin n → Poly (Fin n))
    (hpos : ∀ i m, 0 ≤ (A i).coeff m) (hchain : ∀ i j, i≤j → ∀ m, (A i).coeff m ≤ (A j).coeff m) :
    let rounded := fun S : Finset (Fin n) =>
      let U : Finset (Fin n) := if S=univ then ∅ else S
      let b := 2*(n-1-U.card)
      (∏ i∈U,A i)^2 * (∏ i,A i)^(b/n) * (C (1/(n.choose (b%n):ℚ)) *
        ∑ T∈univ.powersetCard (b%n),∏ i∈T,A i)
    ∀ m, (C ((1/2:ℚ)^n)* ∑ S, rounded S).coeff m ≤ ((C (1/(n:ℚ))*∑ i,A i)^(2*n-2)).coeff m :=
  h2_from_certificates (fun A hp hc => endpointFour_apply four A hp hc) small ends large n hn A hpos hchain

#print axioms h1_original
#print axioms h2_original
end MO121687.Full
