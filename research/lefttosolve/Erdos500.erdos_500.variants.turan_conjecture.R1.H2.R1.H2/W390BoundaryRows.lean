import W390AnchoredWitness

/-! Binary profiles and weighted edits on the one-light/two-heavy triples of the nine-point witness. -/
namespace W390WeightedBoundary

open W390AnchoredWitness

abbrev Signal := Vertex → Vertex → Vertex → Fin 2

def baseSize : Vertex → ℕ := ![564,1081,1081,690,237,237,395,120,288]
def boundaryWeight (t : Finset Vertex) : ℕ := ∏ v ∈ t, baseSize v
def boundaryEdits (H : Graph) := ((witness \ H) ∪ (H \ witness)).filter (fun t => (t ∩ heavy).card = 2)

def light (a : Fin 4) : Vertex := ⟨a.val, by omega⟩
def pairs : List (Vertex × Vertex) := [(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)]
def pairAt (j : Fin 10) : Vertex × Vertex := pairs[j.val]?.getD (4,5)
def indexEdge (p : Fin 4 × Fin 10) := triple (light p.1) (pairAt p.2).1 (pairAt p.2).2

def bit (m i : ℕ) : ℕ := (m >>> i) &&& 1
private def pack : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 2 * pack bs

private theorem pack_lt (l : List ℕ) (hl : ∀ b ∈ l, b ≤ 1) : pack l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have ha := hl a (by simp)
    have hr := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    simp only [pack, List.length_cons, pow_succ]
    omega

private theorem bit_succ (m i : ℕ) : bit m (i+1) = bit (m/2) i := by
  simp only [bit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ']

private theorem bit_pack (l : List ℕ) (hl : ∀ b ∈ l, b ≤ 1) (i : ℕ) :
    bit (pack l) i = l[i]?.getD 0 := by
  induction l generalizing i with
  | nil => simp [pack, bit, Nat.shiftRight_eq_div_pow]
  | cons a l ih =>
    have ha := hl a (by simp)
    have hr : ∀ b ∈ l, b ≤ 1 := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    cases i with
    | zero =>
      change bit (a + 2 * pack l) 0 = a
      simp only [bit, Nat.shiftRight_zero, Nat.and_one_is_mod]
      omega
    | succ i =>
      change bit (a + 2 * pack l) (i + 1) = l[i]?.getD 0
      rw [bit_succ, show (a + 2 * pack l) / 2 = pack l by omega]
      exact ih hr i

private def digits (e : Signal) (a : Fin 4) : List ℕ :=
  pairs.map (fun p => (e (light a) p.1 p.2 : ℕ))

private theorem binary (e : Signal) (a : Fin 4) : ∀ b ∈ digits e a, b ≤ 1 := by
  intro b hb
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb
  exact Nat.le_of_lt_succ (e (light a) p.1 p.2).isLt

def rowMask (e : Signal) (a : Fin 4) : Fin 1024 := ⟨pack (digits e a), by
  simpa only [digits, List.length_map, show pairs.length = 10 from rfl,
    show (2 : ℕ) ^ 10 = 1024 by decide] using pack_lt (digits e a) (binary e a)⟩

theorem row_bit (e : Signal) (a : Fin 4) (j : Fin 10) :
    bit (rowMask e a).val j.val = (e (light a) (pairAt j).1 (pairAt j).2 : ℕ) := by
  change bit (pack (digits e a)) j.val = _
  rw [bit_pack _ (binary e a)]
  have hj : j.val < pairs.length := j.isLt
  have lookup : pairs[j.val]? = some pairs[j.val] := List.getElem?_eq_some_iff.mpr ⟨hj, rfl⟩
  simp only [digits, List.getElem?_map, lookup, Option.map_some, Option.getD_some, pairAt]

def baseline : Fin 4 → ℕ := ![492,658,914,121]
def pairWeight : Fin 10 → ℕ := ![56169,93615,28440,68256,93615,28440,68256,47400,113760,34560]
def rowCost (a : Fin 4) (m : Fin 1024) : ℕ := ∑ j : Fin 10,
  if bit m.val j.val = bit (baseline a) j.val then 0 else baseSize (light a) * pairWeight j

abbrev HeavyFixed (H : Graph) := ∀ t ∈ (Finset.univ : Finset Vertex).powersetCard 3,
  t ⊆ heavy → (t ∈ H ↔ t ∈ witness)

theorem heavy_bit (H : Graph) (fixed : HeavyFixed H) (a b c : Vertex)
    (hs : (triple a b c).card = 3) (ht : triple a b c ⊆ heavy) :
    (W390FaceLaw.bit H a b c : ℕ) = (W390FaceLaw.bit witness a b c : ℕ) := by
  have mem := fixed (triple a b c) (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩) ht
  change (if triple a b c ∈ H then (1 : Fin 2) else 0).val =
    (if triple a b c ∈ witness then (1 : Fin 2) else 0).val
  simp only [mem]

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem enumeration :
    (Finset.univ : Finset (Fin 4 × Fin 10)).image indexEdge =
      ((Finset.univ : Finset Vertex).powersetCard 3).filter (fun t => (t ∩ heavy).card = 2) := by decide +kernel

private theorem index_injective : Function.Injective indexEdge := by
  have exhaustive : ∀ i j : Fin 4 × Fin 10, indexEdge i = indexEdge j → i = j := by decide +kernel
  exact fun i j h => exhaustive i j h

private theorem cell_data : ∀ a : Fin 4, ∀ j : Fin 10,
    bit (baseline a) j.val = (W390FaceLaw.bit witness (light a) (pairAt j).1 (pairAt j).2 : ℕ) ∧
    baseSize (light a) * pairWeight j = boundaryWeight (indexEdge (a,j)) := by decide +kernel

/-- The four row costs count exactly the weighted symmetric difference on unordered boundary triples. -/
theorem cost_eq_rows (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3) :
    (∑ t ∈ boundaryEdits H, boundaryWeight t) = ∑ a : Fin 4, rowCost a (rowMask (W390FaceLaw.bit H) a) := by
  classical
  let D := (witness \ H) ∪ (H \ witness)
  have subset : D ⊆ Finset.univ.powersetCard 3 := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact witness_uniform (Finset.mem_sdiff.mp ht).1
    · exact hH (Finset.mem_sdiff.mp ht).1
  have partition : boundaryEdits H = ((Finset.univ : Finset (Fin 4 × Fin 10)).image indexEdge).filter (· ∈ D) := by
    rw [enumeration]
    ext t
    change t ∈ D.filter _ ↔ _
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨⟨subset h.1,h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
  rw [partition, Finset.sum_filter, Finset.sum_image (fun _ _ _ _ h => index_injective h), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  unfold rowCost
  apply Finset.sum_congr rfl
  intro j _
  rw [row_bit, (cell_data a j).1, (cell_data a j).2]
  have val_as_mem (G : Graph) :
      (W390FaceLaw.bit G (light a) (pairAt j).1 (pairAt j).2 : ℕ) =
        if indexEdge (a,j) ∈ G then 1 else 0 := by
    change (if indexEdge (a,j) ∈ G then (1 : Fin 2) else 0).val = _
    by_cases h : indexEdge (a,j) ∈ G <;> simp [h]
  rw [val_as_mem H, val_as_mem witness]
  by_cases hw : indexEdge (a,j) ∈ witness <;> by_cases hh : indexEdge (a,j) ∈ H <;>
    simp [D, hw, hh]

end W390WeightedBoundary
