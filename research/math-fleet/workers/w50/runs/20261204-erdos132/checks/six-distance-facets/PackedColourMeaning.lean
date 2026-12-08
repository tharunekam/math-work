import PackedColourCounter

namespace Erdos132.SixColourFacets.Packed

/-- Three-bit little-endian encoding of a list of edge colours. -/
def encode : List Nat → Nat
  | [] => 0
  | c :: rest => c + 8 * encode rest

/-- Decode exactly the specified number of edges, including trailing zero colours. -/
def decode : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, w => w%8 :: decode k (w/8)

theorem decode_encode (xs : List Nat) (bounded : ∀ c ∈ xs, c < 8) :
    decode xs.length (encode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    have small := bounded c (by simp)
    have tail := ih (fun x hx => bounded x (by simp [hx]))
    have rem : (c+8*encode xs)%8=c := by omega
    have quo : (c+8*encode xs)/8=encode xs := by omega
    simp only [List.length_cons,encode,decode,rem,quo,tail]

theorem countColour_eq_list_count (c k w : Nat) :
    countColour c k w = (decode k w).count c := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    simp only [countColour,decode,List.count_cons,← ih]
    by_cases h : w%8=c
    · simp [h,Nat.add_comm]
    · simp [h,Nat.add_comm]

/-- The kernel census on the packed word counts precisely the positive colour
classes of cardinality at most n in the input graph's unordered edge list. -/
theorem rareCount_encode (n : Nat) (edges : List Nat) (bounded : ∀ c ∈ edges, c < 6)
    (length : edges.length=n*(n-1)/2) :
    rareCount n (encode edges) = ([0,1,2,3,4,5].filter fun c =>
      decide (0 < edges.count c ∧ edges.count c ≤ n)).length := by
  have bounds : ∀ c ∈ edges, c < 8 := fun c h => by have := bounded c h; omega
  unfold rareCount
  simp only [← length,countColour_eq_list_count,decode_encode edges bounds]

end Erdos132.SixColourFacets.Packed

#print axioms Erdos132.SixColourFacets.Packed.decode_encode
#print axioms Erdos132.SixColourFacets.Packed.countColour_eq_list_count
#print axioms Erdos132.SixColourFacets.Packed.rareCount_encode
