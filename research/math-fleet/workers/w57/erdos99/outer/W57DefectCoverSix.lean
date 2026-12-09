import W57FaceIncidence
import W57ShortPlaneGraph
import W57NearUnitDegree

open Finset Set Metric EstablishedExternalResults
open scoped Classical BigOperators

namespace W57.FacePacking

/-- An indexed triangular face uses two neighbor incidences at each vertex.
This bound allows the same triangle to appear twice. -/
theorem vertex_faces_le_six {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset β) (U : β → Finset α) (N : α → Finset α)
    (hthree : ∀ f ∈ F, (U f).card = 3)
    (hadj : ∀ f ∈ F, ∀ v ∈ U f, ∀ w ∈ U f, v ≠ w → w ∈ N v)
    (hcap : ∀ a b : α, a ≠ b → (F.filter (fun f => a ∈ U f ∧ b ∈ U f)).card ≤ 2)
    (v : α) (hdeg : (N v).card ≤ 6) :
    (F.filter (fun f => v ∈ U f)).card ≤ 6 := by
  classical
  let G := F.filter (fun f => v ∈ U f)
  let S := (N v).erase v
  have hrow (f : β) (hf : f ∈ G) : (S.filter (fun w => w ∈ U f)).card = 2 := by
    obtain ⟨hfF,hfv⟩ := mem_filter.mp hf
    have he : S.filter (fun w => w ∈ U f) = (U f).erase v := by
      ext w
      constructor
      · intro hw
        obtain ⟨hwS,hwU⟩ := mem_filter.mp hw
        exact mem_erase.mpr ⟨(mem_erase.mp hwS).1,hwU⟩
      · intro hw
        obtain ⟨hn,hwU⟩ := mem_erase.mp hw
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hn,hadj f hfF v hfv w hwU hn.symm⟩,hwU⟩
    rw [he]
    have h := card_erase_add_one hfv
    rw [hthree f hfF] at h
    omega
  have hcol (w : α) (hw : w ∈ S) : (G.filter (fun f => w ∈ U f)).card ≤ 2 := by
    apply (card_le_card _).trans (hcap v w (mem_erase.mp hw).1.symm)
    intro f hf
    obtain ⟨hfG,hfw⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨(mem_filter.mp hfG).1,(mem_filter.mp hfG).2,hfw⟩
  have hsum : 2*G.card ≤ 2*S.card := calc
    2*G.card = ∑ _ ∈ G, 2 := by simp [mul_comm]
    _ = ∑ f ∈ G, (S.filter (fun w => w ∈ U f)).card :=
      sum_congr rfl (fun f hf => (hrow f hf).symm)
    _ = ∑ f ∈ G, ∑ w ∈ S, if w ∈ U f then 1 else 0 := by
      simp only [Finset.sum_boole,Nat.cast_id]
    _ = ∑ w ∈ S, ∑ f ∈ G, if w ∈ U f then 1 else 0 := Finset.sum_comm
    _ = ∑ w ∈ S, (G.filter (fun f => w ∈ U f)).card := by
      simp only [Finset.sum_boole,Nat.cast_id]
    _ ≤ ∑ _ ∈ S, 2 := sum_le_sum hcol
    _ = 2*S.card := by simp [mul_comm]
  have hs : S.card ≤ (N v).card := card_le_card (erase_subset _ _)
  change G.card ≤ 6
  omega

/-- A set meeting every indexed triangle is large if the indexed incidence supply is large. -/
theorem faces_le_six_cover {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset β) (U : β → Finset α) (N : α → Finset α) (B : Finset α)
    (hthree : ∀ f ∈ F, (U f).card = 3)
    (hadj : ∀ f ∈ F, ∀ v ∈ U f, ∀ w ∈ U f, v ≠ w → w ∈ N v)
    (hcap : ∀ a b : α, a ≠ b → (F.filter (fun f => a ∈ U f ∧ b ∈ U f)).card ≤ 2)
    (hdeg : ∀ v ∈ B, (N v).card ≤ 6)
    (hcover : ∀ f ∈ F, ¬Disjoint (U f) B) :
    F.card ≤ 6*B.card := by
  classical
  have hrow (f : β) (hf : f ∈ F) : 1 ≤ (B.filter (fun v => v ∈ U f)).card := by
    obtain ⟨v,hvU,hvB⟩ := Finset.not_disjoint_iff.mp (hcover f hf)
    exact card_pos.mpr ⟨v,mem_filter.mpr ⟨hvB,hvU⟩⟩
  calc
    F.card = ∑ _ ∈ F, 1 := by simp
    _ ≤ ∑ f ∈ F, (B.filter (fun v => v ∈ U f)).card := sum_le_sum hrow
    _ = ∑ f ∈ F, ∑ v ∈ B, if v ∈ U f then 1 else 0 := by
      simp only [Finset.sum_boole,Nat.cast_id]
    _ = ∑ v ∈ B, ∑ f ∈ F, if v ∈ U f then 1 else 0 := Finset.sum_comm
    _ = ∑ v ∈ B, (F.filter (fun f => v ∈ U f)).card := by
      simp only [Finset.sum_boole,Nat.cast_id]
    _ ≤ ∑ _ ∈ B, 6 := sum_le_sum fun v hv =>
      vertex_faces_le_six F U N hthree hadj hcap v (hdeg v hv)
    _ = 6*B.card := by simp [mul_comm]

/-- For a plane graph with degree at most six, every set hitting all graph
triangles covers enough vertices to account for the Euler face supply. -/
theorem planar_cover_budget {X : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : IsPlaneGraph X E) (hne : X.Nonempty)
    (N : ℂ → Finset ℂ) (B : Finset ℂ) (hBX : B ⊆ X)
    (hdegree : ∀ v ∈ X, (N v).card ≤ 6)
    (hadj : ∀ a b : ℂ, s(a,b) ∈ E → b ∈ N a)
    (hcover : ∀ T : Finset ℂ, T ⊆ X → T.card = 3 →
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → s(a,b) ∈ E) → ¬Disjoint T B) :
    2*E.card+4 ≤ 4*X.card+6*B.card := by
  classical
  obtain ⟨F,U,hsup,hs,hcap⟩ := face_supply hP hne
  have hb := faces_le_six_cover F U N B
    (fun f hf => (hs f hf).2.1)
    (fun f hf v hv w hw hn => hadj v w ((hs f hf).2.2 v hv w hw hn))
    hcap (fun v hv => hdegree v (hBX hv))
    (fun f hf => hcover (U f) (hs f hf).1 (hs f hf).2.1 (hs f hf).2.2)
  omega

/-- In a near-unit plane graph, a set outside which all graph edges are unit
must account for the triangular faces if there is no exact triangle. -/
theorem short_defect_cover_budget (X : Finset ℂ) (E : Finset (Sym2 ℂ))
    (hne : X.Nonempty) {R : ℝ} (hR : R ≤ 21/20)
    (hsep : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 1 ≤ dist a b)
    (hedge : ∀ a b, s(a,b) ∈ E → a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ dist a b ≤ R)
    (B : Finset ℂ) (hBX : B ⊆ X)
    (hunit : ∀ a b, s(a,b) ∈ E → a ∉ B → b ∉ B → dist a b = 1)
    (hnot : ¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, dist a b = 1 ∧ dist b c = 1 ∧ dist a c = 1) :
    2*E.card+4 ≤ 4*X.card+6*B.card := by
  classical
  let N (v : ℂ) := X.filter (fun z => z ≠ v ∧ dist z v ≤ R)
  have hdegree (v : ℂ) (hv : v ∈ X) : (N v).card ≤ 6 := by
    apply W57.NearUnitDegree.annulus_card_le_six (N v) id v
    · intro a ha b hb hab
      exact hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
    · intro a ha
      obtain ⟨haX,han,hda⟩ := Finset.mem_filter.mp ha
      exact ⟨hsep a haX v hv han,hda.trans hR⟩
  have hplane := W57.ShortEdges.isPlaneGraph_of_short hsep (E := E) (by
    intro a b hab
    obtain ⟨ha,hb,hn,hd⟩ := hedge a b hab
    have hsq := (sq_le_sq₀ dist_nonneg (by norm_num : 0 ≤ (21/20:ℝ))).mpr (hd.trans hR)
    exact ⟨ha,hb,hn,by linarith only [hsq]⟩)
  have hadj (a b : ℂ) (h : s(a,b) ∈ E) : b ∈ N a := by
    obtain ⟨_,hb,hn,hd⟩ := hedge a b h
    exact Finset.mem_filter.mpr ⟨hb,hn.symm,(dist_comm b a).trans_le hd⟩
  apply planar_cover_budget hplane hne N B hBX hdegree hadj
  intro T hTX h3 ht hdis
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp h3
  have ha : a ∈ ({a,b,c} : Finset ℂ) := by simp
  have hb : b ∈ ({a,b,c} : Finset ℂ) := by simp
  have hc : c ∈ ({a,b,c} : Finset ℂ) := by simp
  have good (v : ℂ) (hv : v ∈ ({a,b,c} : Finset ℂ)) : v ∉ B :=
    fun hvB => Finset.disjoint_left.mp hdis hv hvB
  exact hnot ⟨a,hTX ha,b,hTX hb,c,hTX hc,
    hunit a b (ht a ha b hb hab) (good a ha) (good b hb),
    hunit b c (ht b hb c hc hbc) (good b hb) (good c hc),
    hunit a c (ht a ha c hc hac) (good a ha) (good c hc)⟩

#print axioms vertex_faces_le_six
#print axioms faces_le_six_cover
#print axioms planar_cover_budget
#print axioms short_defect_cover_budget

end W57.FacePacking
