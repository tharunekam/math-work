import RowCertificate
import Init.Data.Nat.Bitwise.Lemmas

namespace W402

/-- The lower triangle lies in 32-bit rows. The bound 32 is larger than every
vertex label in this finite problem. -/
def edgeIndex (u v : ℕ) : ℕ := 32 * max u v + min u v

def bitAdj (mask u v : ℕ) : Bool := decide (u ≠ v) && mask.testBit (edgeIndex u v)

def bitEdges (mask n : ℕ) : EdgeList :=
  (List.range n).flatMap fun a =>
    ((List.range a).filter fun b => mask.testBit (32*a+b)).map fun b => (a,b)

theorem mem_bitEdges {mask n a b : ℕ} :
    (a,b) ∈ bitEdges mask n ↔ a < n ∧ b < a ∧ mask.testBit (32*a+b) = true := by
  simp only [bitEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, test⟩, eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨hu,hv,test⟩
  · rintro ⟨ha,hb,test⟩
    exact ⟨a,ha,b,⟨hb,test⟩,rfl⟩

theorem bitAdj_edges {mask n u v : ℕ} (hu : u < n) (hv : v < n) :
    bitAdj mask u v = true ↔ edgeBit (bitEdges mask n) u v = true := by
  have member : edgeBit (bitEdges mask n) u v = true ↔
      (u,v) ∈ bitEdges mask n ∨ (v,u) ∈ bitEdges mask n := by simp [edgeBit]
  rw [member,mem_bitEdges,mem_bitEdges]
  rcases lt_trichotomy u v with lt | eq | gt
  · simp [bitAdj,edgeIndex,hu,hv,lt,lt.ne,lt.asymm,Nat.max_eq_right lt.le,Nat.min_eq_left lt.le]
  · subst v
    simp [bitAdj]
  · simp [bitAdj,edgeIndex,hu,hv,gt,gt.ne.symm,gt.asymm,Nat.max_eq_left gt.le,Nat.min_eq_right gt.le]

theorem index_eq_pairs {i j u v : ℕ} (hi : i < 32) (hj : j < 32)
    (hu : u < 32) (hv : v < 32) (eq : edgeIndex i j = edgeIndex u v) :
    (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  rcases Nat.le_total i j with ij | ji <;> rcases Nat.le_total u v with uv | vu
  · simp only [edgeIndex,Nat.max_eq_right ij,Nat.min_eq_left ij,
      Nat.max_eq_right uv,Nat.min_eq_left uv] at eq
    omega
  · simp only [edgeIndex,Nat.max_eq_right ij,Nat.min_eq_left ij,
      Nat.max_eq_left vu,Nat.min_eq_right vu] at eq
    omega
  · simp only [edgeIndex,Nat.max_eq_left ji,Nat.min_eq_right ji,
      Nat.max_eq_right uv,Nat.min_eq_left uv] at eq
    omega
  · simp only [edgeIndex,Nat.max_eq_left ji,Nat.min_eq_right ji,
      Nat.max_eq_left vu,Nat.min_eq_right vu] at eq
    omega

theorem bit_subset {child host : ℕ} (h : child &&& host = child) {i : ℕ}
    (yes : child.testBit i = true) : host.testBit i = true := by
  have eq := congrArg (fun x : ℕ => x.testBit i) h
  simpa only [Nat.testBit_and,yes,Bool.true_and] using eq

theorem augmented_edges {mask n p j u v : ℕ} (bound : n ≤ 32)
    (hp : p < n) (hj : j < n) (hu : u < n) (hv : v < n)
    (yes : bitAdj (mask ||| (2^edgeIndex p j)) u v = true) :
    edgeBit ((p,j)::bitEdges mask n) u v = true := by
  simp only [bitAdj,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_or,
    Bool.or_eq_true,Nat.testBit_two_pow] at yes
  have member : edgeBit ((p,j)::bitEdges mask n) u v = true ↔
      (u,v) ∈ (p,j)::bitEdges mask n ∨ (v,u) ∈ (p,j)::bitEdges mask n := by simp [edgeBit]
  rw [member]
  rcases yes.2 with initial | added
  · have base := (bitAdj_edges hu hv).mp (show bitAdj mask u v = true by simp [bitAdj,yes.1,initial])
    have alt : (u,v) ∈ bitEdges mask n ∨ (v,u) ∈ bitEdges mask n := by simpa [edgeBit] using base
    exact alt.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  · have eq : edgeIndex p j = edgeIndex u v := by simpa using added
    rcases index_eq_pairs (lt_of_lt_of_le hp bound) (lt_of_lt_of_le hj bound)
      (lt_of_lt_of_le hu bound) (lt_of_lt_of_le hv bound) eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_self ..)

end W402
