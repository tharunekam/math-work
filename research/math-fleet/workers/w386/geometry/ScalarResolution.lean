import BitResolution
namespace W386Scalar

def Sat (b : Nat) (v : Nat → Prop) (c : Nat) : Prop :=
  ∃ i, i<b ∧ ((c.testBit i = true ∧ v i) ∨ (c.testBit (b+i) = true ∧ ¬ v i))

def cut (b k : Nat) := (2^(2*b)-1) ^^^ (1 <<< k)

theorem cut_bit {i k b : Nat} (hi : i<2*b) (diff : k≠i) : (cut b k).testBit i=true := by
  simp [cut,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.one_shiftLeft,hi,diff]

def merge (b k x y : Nat) : Nat := (x &&& cut b k) ||| (y &&& cut b (b+k))

theorem merge_sat {b k : Nat} {v : Nat → Prop} {x y : Nat} (hk : k<b)
    (hx : Sat b v x) (hy : Sat b v y) : Sat b v (merge b k x y) := by
  by_cases vk : v k
  · obtain ⟨i,hi,h | h⟩ := hy
    · obtain ⟨e,vi⟩ := h
      exact ⟨i,hi,Or.inl ⟨by simp [merge,Nat.testBit_or,Nat.testBit_and,e,cut_bit (by omega : i<2*b) (by omega : b+k≠i)],vi⟩⟩
    · obtain ⟨e,vi⟩ := h
      have diff : b+k≠b+i := fun hc => vi ((show k=i by omega) ▸ vk)
      exact ⟨i,hi,Or.inr ⟨by simp [merge,Nat.testBit_or,Nat.testBit_and,e,cut_bit (by omega : b+i<2*b) diff],vi⟩⟩
  · obtain ⟨i,hi,h | h⟩ := hx
    · obtain ⟨e,vi⟩ := h
      have diff : k≠i := fun hc => vk (hc ▸ vi)
      exact ⟨i,hi,Or.inl ⟨by simp [merge,Nat.testBit_or,Nat.testBit_and,e,cut_bit (by omega : i<2*b) diff],vi⟩⟩
    · obtain ⟨e,vi⟩ := h
      exact ⟨i,hi,Or.inr ⟨by simp [merge,Nat.testBit_or,Nat.testBit_and,e,cut_bit (by omega : b+i<2*b) (by omega : k≠b+i)],vi⟩⟩

def combine (b acc incoming signed : Nat) :=
  let k := (signed >>> 1) % b
  if signed % 2 == 1 then merge b k incoming acc else merge b k acc incoming

theorem combine_sat {b x y : Nat} {v : Nat → Prop} (pos : 0<b)
    (hx : Sat b v x) (hy : Sat b v y) (p : Nat) : Sat b v (combine b x y p) := by
  unfold combine
  dsimp only
  split
  · exact merge_sat (Nat.mod_lt _ pos) hy hx
  · exact merge_sat (Nat.mod_lt _ pos) hx hy

def pack (b : Nat) (c : W386Resolution.Clause) := c.pos ||| (c.neg <<< b)

def derive (b : Nat) (fetch : Nat → Nat) (piv : Nat) : List Nat → Nat
  | [] => 1+(1 <<< b)
  | i::tail =>
    let rec walk (w : Nat) (l : List Nat) (z : Nat) :=
      match l with
      | [] => z
      | j::rest => walk (w >>> 12) rest (combine b z (fetch j) (w &&& 4095))
    walk piv tail (fetch i)
end W386Scalar
#print axioms W386Scalar.combine_sat

