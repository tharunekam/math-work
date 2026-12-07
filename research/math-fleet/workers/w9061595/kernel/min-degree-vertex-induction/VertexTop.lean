import VertexInduction

/-! Lift the computed last-vertex colors from the ten-point catalog to every
eleven-point partial Steiner triple system. -/
namespace EFL11.Cyclic.Vertex
theorem palette_of_vertex_tables (catalog : Nat → Family → Prop)
    (base : catalog 0 ∅)
    (step : ∀ n (hn : n < 10) (P : Family), on (n+1) P → packing P →
      least (n+1) P ⟨n,by omega⟩ → catalog n (avoid ⟨n,by omega⟩ P) →
      classified catalog (n+1) P)
    (top : ∀ P : Family, packing P → least 11 P 10 → catalog 10 (avoid 10 P) → hasPalette P)
    (P : Family) (pack : packing P) : hasPalette P := by
  have all : on 11 P := fun _ _ x _ => x.isLt
  obtain ⟨p,_,small,leastP⟩ := prepare_vertex 10 (by decide) P all
  let V := relabel p P
  have ok := packing_relabel p pack
  obtain ⟨q,qfix,qbase⟩ := classify_vertex catalog base step 10 (by decide)
    (avoid 10 V) small (packing_mono (Finset.filter_subset _ _) ok)
  have pivot : q 10 = 10 := qfix 10 (by decide)
  have leastQ : least 11 (relabel q V) 10 := by
    have eq := least_relabel leastP q (show fixes 11 q from fun x h => qfix x (by omega))
    simpa only [show (⟨10,by decide⟩ : Point) = 10 from rfl,pivot] using eq
  have parent : catalog 10 (avoid 10 (relabel q V)) := by
    rw [← pivot,relabel_avoid]
    exact qbase
  exact palette_pullback p P (palette_pullback q V (top _ (packing_relabel q ok) leastQ parent))
#print axioms palette_of_vertex_tables
end EFL11.Cyclic.Vertex
