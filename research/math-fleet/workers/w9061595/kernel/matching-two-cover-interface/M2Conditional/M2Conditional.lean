import M2Semantics
import M2BitScan
import M2DirectMasks
import M2FullChecked

namespace E19MatchTwo
open E19Enum EFL11.Cyclic EFL11.PaletteCheck EFL11.CodeBridge

private theorem noThree_candidate {s : State} {t : Nat} (bounds : ∀ a ∈ s, a < 165)
    (ht : t < 165) (good : noThree (insert (decodeBlock t) (decodeState s))) :
    BitScan.candidate s t := by
  intro a ha b hb ab ta tb
  have member : ∀ x ∈ s, decodeBlock x ∈ decodeState s := by
    intro x hx
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  exact good ⟨_,Finset.mem_insert_self _ _,_,Finset.mem_insert_of_mem (member _ ha),_,
    Finset.mem_insert_of_mem (member _ hb),disjoint_of_apart ht (bounds _ ha) ta,
    disjoint_of_apart ht (bounds _ hb) tb,disjoint_of_apart (bounds _ ha) (bounds _ hb) ab⟩

abbrev CheckedEligibility : Prop := ∀ (d j : Nat) (s : State), (table d)[j]? = some s →
  (∀ a ∈ s, a < 165) → ∀ t, t < 165 → allowed s t = true → BitScan.candidate s t →
  (Direct.directMask d j).testBit t = true

abbrev CheckedDirect : Prop := ∀ (d j t : Nat) (s : State), (table d)[j]? = some s →
  (Direct.directMask d j).testBit t = true → ∃ w, accept (table (d+1)) s t w = true

theorem represent_noThree_if (eligible : CheckedEligibility) (direct : CheckedDirect) (P : Finset Block) (packed : packing P) (good : noThree P) :
    ∃ p : Point ≃ Point, listed table (relabel p P) := by
  classical
  apply EFL11.Intersecting.hereditary_cover noThree (fun h h' => noThree_mono h h')
    noThree_relabel (listed table) _ _ P packed good
  · exact ⟨0,0,[],by decide +kernel,by simp,by simp [decodeState,system]⟩
  · intro Q listedQ E absent packedChild goodChild
    obtain ⟨d,j,s,row,bounds,rfl⟩ := listedQ
    obtain ⟨i,hi,decoded⟩ := encode_block (packedChild.1 E (by simp))
    have compatible : ∀ F ∈ decodeState s, (F ∩ decodeBlock i).card ≤ 1 := by
      intro F hF
      rw [decoded]
      exact packedChild.2 F (Finset.mem_insert_of_mem hF) E (Finset.mem_insert_self E _)
        (fun eq => absent (eq ▸ hF))
    have legal := allowed_from_disjoint hi bounds compatible
    have child : noThree (insert (decodeBlock i) (decodeState s)) := by
      simpa only [decoded] using goodChild
    have allowedMove := eligible d j s row bounds i hi legal (noThree_candidate bounds hi child)
    obtain ⟨w,hw⟩ := direct d j i s row allowedMove
    obtain ⟨p,q,per,next⟩ := semanticImage bounds hi child hw
    obtain ⟨e,action⟩ := permutation_exists p per
    have extended : ∀ l ∈ i :: s, l < 165 := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | h
      · exact hi
      · exact bounds l h
    obtain ⟨newBounds,mapped⟩ := decode_list_image p e action (i::s) extended
    refine ⟨e,d+1,q,_,next,newBounds,?_⟩
    simpa only [decode_cons,decoded] using mapped

theorem all_no_three_have_palette_if (eligible : CheckedEligibility) (direct : CheckedDirect) (P : Finset Block) (packed : packing P) (good : noThree P) :
    hasPalette P := by
  obtain ⟨p,d,j,s,row,_,mapped⟩ := represent_noThree_if eligible direct P packed good
  apply palette_pullback p P
  rw [← mapped]
  exact colors d j s row

theorem color_all_families_if (eligible : CheckedEligibility) (direct : CheckedDirect) (L : Finset Block) (low : ∀ E ∈ L, 2 ≤ E.card)
    (linear : ∀ E ∈ L, ∀ B ∈ L, E ≠ B → (E ∩ B).card ≤ 1)
    (rank : ∀ E ∈ L, E.card ≤ 3) (good : noThree (triples L)) :
    ∃ c : L → Point, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  palette_completes L low linear (all_no_three_have_palette_if eligible direct _ (extracted_packing L linear rank) good)

#print axioms color_all_families_if
end E19MatchTwo
