import W57FaceIncidence
import W57ShortPlaneGraph
import W57NearUnitDegree
import W57NearUnitGraphAdapter

open Finset Set Metric
open scoped Classical
namespace W57.NearUnitTriangles

/-- Packing for any graph of the indicated short edges. -/
theorem graph_face_budget (X : Finset ℂ) (B : Finset (Sym2 ℂ)) (hne : X.Nonempty)
    {R : ℝ} (hR : R ≤ 21/20)
    (hsep : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 1 ≤ dist a b)
    (hedge : ∀ a b, s(a,b) ∈ B → a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ dist a b ≤ R) :
    ∃ ts : List (Finset ℂ), ts.Pairwise Disjoint ∧
      (∀ T ∈ ts, T ⊆ X ∧ Triple R T) ∧ 2*B.card+4 ≤ 4*X.card+14*ts.length := by
  classical
  let N (v : ℂ) := X.filter (fun z => z ≠ v ∧ dist z v ≤ R)
  have hdegree (v : ℂ) (hv : v ∈ X) : (N v).card ≤ 6 := by
    apply W57.NearUnitDegree.annulus_card_le_six (N v) id v
    · intro a ha b hb hab
      exact hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
    · intro a ha
      obtain ⟨haX,han,hda⟩ := Finset.mem_filter.mp ha
      exact ⟨hsep a haX v hv han,hda.trans hR⟩
  have hplane := W57.ShortEdges.isPlaneGraph_of_short hsep (E := B) (by
    intro a b hab
    obtain ⟨ha,hb,hn,hd⟩ := hedge a b hab
    have hsq := (sq_le_sq₀ dist_nonneg (by norm_num : 0 ≤ (21/20:ℝ))).mpr (hd.trans hR)
    exact ⟨ha,hb,hn,by linarith only [hsq]⟩)
  have hadj (a b : ℂ) (h : s(a,b) ∈ B) : b ∈ N a := by
    obtain ⟨_,hb,hn,hd⟩ := hedge a b h
    exact Finset.mem_filter.mpr ⟨hb,hn.symm,(dist_comm b a).trans_le hd⟩
  obtain ⟨ts,hp,ht,hsize⟩ := W57.FacePacking.planar_face_packing hplane hne N hdegree hadj
  refine ⟨ts,hp,?_,hsize⟩
  intro T hT
  obtain ⟨hTX,h3,hE⟩ := ht T hT
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp h3
  have ha : a ∈ ({a,b,c} : Finset ℂ) := by simp
  have hb : b ∈ ({a,b,c} : Finset ℂ) := by simp
  have hc : c ∈ ({a,b,c} : Finset ℂ) := by simp
  exact ⟨hTX,a,b,c,hab,hac,hbc,rfl,(hedge a b (hE _ ha _ hb hab)).2.2.2,
    (hedge a c (hE _ ha _ hc hac)).2.2.2,(hedge b c (hE _ hb _ hc hbc)).2.2.2⟩

/-- An edge density higher than 5/2 supplies more than one disjoint triple per fourteen sites. -/
theorem graph_face_family (X : Finset ℂ) (B : Finset (Sym2 ℂ)) (hne : X.Nonempty)
    {R : ℝ} (hR : R ≤ 21/20)
    (hsep : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 1 ≤ dist a b)
    (hedge : ∀ a b, s(a,b) ∈ B → a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ dist a b ≤ R)
    (hcount : 5*X.card < 2*B.card) :
    ∃ ts : List (Finset ℂ), ts.Pairwise Disjoint ∧
      (∀ T ∈ ts, T ⊆ X ∧ Triple R T) ∧ X.card < 14*ts.length := by
  obtain ⟨ts,hp,ht,hc⟩ := graph_face_budget X B hne hR hsep hedge
  exact ⟨ts,hp,ht,by omega⟩

#print axioms graph_face_budget
#print axioms graph_face_family

end W57.NearUnitTriangles
