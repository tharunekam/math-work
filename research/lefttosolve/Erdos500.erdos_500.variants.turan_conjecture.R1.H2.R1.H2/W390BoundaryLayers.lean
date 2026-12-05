import W390BoundaryRows
import W390AnchoredCharges

/-! Weighted edit costs grouped by number of heavy vertices. -/
namespace W390WeightedBoundary

open W390AnchoredWitness

def layerEdits (H : Graph) (s : ℕ) :=
  ((witness \ H) ∪ (H \ witness)).filter (fun t => (t ∩ heavy).card = s)

def layerCost (H : Graph) (s : ℕ) := ∑ t ∈ layerEdits H s, boundaryWeight t

private theorem edits_uniform (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3) :
    (witness \ H) ∪ (H \ witness) ⊆ Finset.univ.powersetCard 3 := by
  intro t ht
  rcases Finset.mem_union.mp ht with ht | ht
  · exact witness_uniform (Finset.mem_sdiff.mp ht).1
  · exact hH (Finset.mem_sdiff.mp ht).1

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

/-- At least one light triple changes; the lightest possibilities are 013 and 023. -/
theorem inner_minimum (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3)
    (hc : W390Structure.Clean H) : 420681960 ≤ layerCost H 0 := by
  obtain ⟨t,ht,ht0⟩ := W390AnchoredCharges.zero_heavy_edit H hH hc
  have floor : ∀ t ∈ (Finset.univ : Finset Vertex).powersetCard 3, (t ∩ heavy).card = 0 →
      420681960 ≤ boundaryWeight t := by decide +kernel
  have mem : t ∈ layerEdits H 0 := Finset.mem_filter.mpr ⟨ht, ht0⟩
  exact (floor t (edits_uniform H hH ht) ht0).trans
    (Finset.single_le_sum (f := boundaryWeight) (fun _ _ => Nat.zero_le _) mem)

def lightPair : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def heavyVertex (j : Fin 5) : Vertex := ⟨j.val+4, by omega⟩
def middleEdge (p : Fin 6 × Fin 5) :=
  triple (light (lightPair p.1).1) (light (lightPair p.1).2) (heavyVertex p.2)

private def packFive (f : Fin 5 → Fin 2) : Fin 32 :=
  ⟨(f 0 : ℕ) + 2*((f 1 : ℕ) + 2*((f 2 : ℕ) + 2*((f 3 : ℕ) + 2*(f 4 : ℕ)))), by
    have h0 := (f 0).isLt; have h1 := (f 1).isLt; have h2 := (f 2).isLt
    have h3 := (f 3).isLt; have h4 := (f 4).isLt
    omega⟩

private theorem read_five (f : Fin 5 → Fin 2) (j : Fin 5) : bit (packFive f).val j.val = (f j : ℕ) := by
  have table : ∀ a b c d z : Fin 2, ∀ i : Fin 5,
      bit (packFive ![a,b,c,d,z]).val i.val = ((![a,b,c,d,z] i : Fin 2) : ℕ) := by decide +kernel
  have expansion : ![f 0,f 1,f 2,f 3,f 4] = f := by funext i; fin_cases i <;> rfl
  simpa only [expansion] using table (f 0) (f 1) (f 2) (f 3) (f 4) j

def middleMask (e : Signal) (p : Fin 6) : Fin 32 :=
  packFive (fun j => e (light (lightPair p).1) (light (lightPair p).2) (heavyVertex j))

theorem middle_bit (e : Signal) (p : Fin 6) (j : Fin 5) :
    bit (middleMask e p).val j.val = (e (light (lightPair p).1) (light (lightPair p).2) (heavyVertex j) : ℕ) :=
  read_five _ j

def originalMiddle : Fin 6 → ℕ := ![27,27,7,4,29,29]
def lightPairWeight : Fin 6 → ℕ := ![609684,609684,389160,1168561,745890,745890]
def middleCost (p : Fin 6) (m : Fin 32) : ℕ := ∑ j : Fin 5,
  if bit m.val j.val = bit (originalMiddle p) j.val then 0 else lightPairWeight p * baseSize (heavyVertex j)

private theorem enumeration :
    (Finset.univ : Finset (Fin 6 × Fin 5)).image middleEdge =
      ((Finset.univ : Finset Vertex).powersetCard 3).filter (fun t => (t ∩ heavy).card = 1) := by decide +kernel

private theorem middle_injective : Function.Injective middleEdge := by
  have h : ∀ i j : Fin 6 × Fin 5, middleEdge i = middleEdge j → i = j := by decide +kernel
  exact fun _ _ hij => h _ _ hij

private theorem cell_data : ∀ p : Fin 6, ∀ j : Fin 5,
    bit (originalMiddle p) j.val = (W390FaceLaw.bit witness (light (lightPair p).1)
      (light (lightPair p).2) (heavyVertex j) : ℕ) ∧
    lightPairWeight p * baseSize (heavyVertex j) = boundaryWeight (middleEdge (p,j)) := by decide +kernel

theorem middle_cost_eq_rows (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3) :
    layerCost H 1 = ∑ p : Fin 6, middleCost p (middleMask (W390FaceLaw.bit H) p) := by
  classical
  let D := (witness \ H) ∪ (H \ witness)
  have partition : layerEdits H 1 = ((Finset.univ : Finset (Fin 6 × Fin 5)).image middleEdge).filter (· ∈ D) := by
    rw [enumeration]
    ext t
    change t ∈ D.filter _ ↔ _
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨⟨edits_uniform H hH h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [layerCost, partition, Finset.sum_filter, Finset.sum_image (fun _ _ _ _ h => middle_injective h), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  unfold middleCost
  apply Finset.sum_congr rfl
  intro j _
  rw [middle_bit, (cell_data p j).1, (cell_data p j).2]
  have val_as_mem (G : Graph) : (W390FaceLaw.bit G (light (lightPair p).1) (light (lightPair p).2)
      (heavyVertex j) : ℕ) = if middleEdge (p,j) ∈ G then 1 else 0 := by
    change (if middleEdge (p,j) ∈ G then (1 : Fin 2) else 0).val = _
    by_cases h : middleEdge (p,j) ∈ G <;> simp [h]
  rw [val_as_mem H, val_as_mem witness]
  by_cases hw : middleEdge (p,j) ∈ witness <;> by_cases hh : middleEdge (p,j) ∈ H <;> simp [D,hw,hh]

theorem sum_six (f : Fin 6 → ℕ) : (∑ p : Fin 6, f p) = f 0+f 1+f 2+f 3+f 4+f 5 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_five]
  rfl

end W390WeightedBoundary
