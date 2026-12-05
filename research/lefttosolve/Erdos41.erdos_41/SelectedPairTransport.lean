module
prelude
public import PairBinTransport

@[expose] public section
namespace Erdos41.SelectedPairTransport
open UncoloredShift PairBinTransport

private theorem twice_product (a b : Nat) : 2*(a*b)≤a*a+b*b := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul,Nat.mul_add,Nat.two_mul]
    simp only [Nat.mul_comm]
    omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul,Nat.mul_add,Nat.two_mul]
    simp only [Nat.mul_comm]
    omega

private theorem mixed (a : Nat) (bs : List (List Pair)) :
    2*(a*bs.flatten.length)≤bs.length*(a*a)+squareMass bs := by
  induction bs with
  | nil => simp [squareMass]
  | cons b bs ih =>
    have one := twice_product a b.length
    simp only [List.flatten_cons,List.length_append,List.length_cons,squareMass,Nat.add_mul,
      Nat.mul_add,Nat.one_mul] at *
    omega

theorem bin_cauchy (bs : List (List Pair)) :
    bs.flatten.length*bs.flatten.length≤bs.length*squareMass bs := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have cross := mixed b.length bs
    simp only [List.flatten_cons,List.length_append,List.length_cons,squareMass,Nat.add_mul,
      Nat.mul_add,Nat.one_mul]
    rw [Nat.mul_comm bs.flatten.length b.length]
    omega

/-- Cardinality estimate for selected pair-sum labels in disjoint windows.
The H-bin cover of m windows meeting L integer sites supplies the two
arithmetic cover bounds. All collision control is proved from B₃. -/
theorem selected_union (vertices : List Nat)
    (uniq : ListTripleBridge.Unique (fun x => x∈vertices)) (H m L : Nat)
    (bins : List (List Pair)) (nd : bins.flatten.Nodup)
    (supported : ∀b∈bins,∀p∈b,p.valid (fun x => x∈vertices))
    (ordered : ∀b∈bins,b.Pairwise (fun p q => value q<value p ∧ value p<value q+H))
    (number : bins.length≤3*m) (length : m*(H-1)≤L) :
    bins.flatten.length*bins.flatten.length≤3*m*bins.flatten.length+6*L*vertices.length := by
  have square := square_budget vertices uniq H bins nd supported ordered
  have product := Nat.mul_le_mul number square
  have full := Nat.le_trans (bin_cauchy bins) product
  have bound := Nat.mul_le_mul_right vertices.length (Nat.mul_le_mul_left 6 length)
  have identity : (3*m)*(bins.flatten.length+2*((H-1)*vertices.length))=
      3*m*bins.flatten.length+(6*(m*(H-1)))*vertices.length := by
    rw [Nat.mul_add]
    congr 1
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [identity] at full
  omega

end Erdos41.SelectedPairTransport
#print axioms Erdos41.SelectedPairTransport.bin_cauchy
#print axioms Erdos41.SelectedPairTransport.selected_union
