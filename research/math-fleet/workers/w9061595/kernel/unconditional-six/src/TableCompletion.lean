import MaskBridge
import CodeImages
import RegisteredColoring

namespace EFL11.CodeBridge
open EFL11.Cyclic EFL11.PaletteCheck E19Enum

def listed (table : Nat → Array State) (P : Finset Block) : Prop :=
  ∃ (d j : Nat) (s : State), (table d)[j]? = some s ∧ (∀ i ∈ s, i < 165) ∧ decodeState s = P

theorem decode_cons (i : Nat) (s : State) :
    decodeState (i :: s) = insert (decodeBlock i) (decodeState s) := by
  simp [decodeState,system]

/-- The witnesses supplied for table rows are permutations of the points.
The two independent numerical obligations are closure under a permitted
one-triple extension and a verified palette for every stored row. -/
theorem complete_tables (table : Nat → Array State)
    (root : (table 0)[0]? = some [])
    (closure : ∀ (d j : Nat) (s : State), (table d)[j]? = some s →
      ∀ i, allowed s i = true → ∃ (p : List Nat) (t : Nat),
        permutationOK p = true ∧ (table (d+1))[t]? = some (orderedImage p (i::s)))
    (colors : ∀ (d j : Nat) (s : State), (table d)[j]? = some s → hasPalette (decodeState s))
    (P : Finset Block) (valid : packing P) : hasPalette P := by
  classical
  apply all_packed_palettes (listed table) _ _ _ P valid
  · exact ⟨0,0,[],root,by simp,by simp [decodeState,system]⟩
  · intro Q hQ E absent good
    obtain ⟨d,j,s,row,bounds,rfl⟩ := hQ
    have three : E.card = 3 := good.1 E (by simp)
    obtain ⟨i,hi,decode⟩ := encode_block three
    have compatible : ∀ F ∈ decodeState s, (F ∩ decodeBlock i).card ≤ 1 := by
      intro F hF
      rw [decode]
      exact good.2 F (Finset.mem_insert_of_mem hF) E (Finset.mem_insert_self E _)
        (fun eq => absent (eq ▸ hF))
    have ok := allowed_from_disjoint hi bounds compatible
    obtain ⟨p,t,per,hnext⟩ := closure d j s row i ok
    obtain ⟨e,he⟩ := permutation_exists p per
    have extended : ∀ l ∈ i::s, l < 165 := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | h
      · exact hi
      · exact bounds l h
    obtain ⟨bound',mapped⟩ := decode_list_image p e he (i::s) extended
    refine ⟨e,d+1,t,_,hnext,bound',?_⟩
    simpa only [decode_cons,decode] using mapped
  · rintro Q ⟨d,j,s,row,_,rfl⟩
    exact colors d j s row

theorem registered_from_tables (table : Nat → Array State)
    (root : (table 0)[0]? = some [])
    (closure : ∀ (d j : Nat) (s : State), (table d)[j]? = some s →
      ∀ i, allowed s i = true → ∃ (p : List Nat) (t : Nat),
        permutationOK p = true ∧ (table (d+1))[t]? = some (orderedImage p (i::s)))
    (colors : ∀ (d j : Nat) (s : State), (table d)[j]? = some s → hasPalette (decodeState s)) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1.H2 :=
  EFL11.Registered.of_packing_palettes (complete_tables table root closure colors)

#print axioms registered_from_tables
end EFL11.CodeBridge
