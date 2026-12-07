import W57FacePacking
import W57PlaneGirth

/-! The Euler inequality and face-boundary incidence theorem are from Naveen Stewart's
pinned Apache-2.0 Erdős 99 planar development. -/

open Set EstablishedExternalResults Finset
open scoped Classical BigOperators
namespace W57.FacePacking

/-- Faces with three distinct boundary edges supply an indexed family of triangular
vertex sets. The same triple may occur twice. Every side belongs to at most two labels. -/
theorem face_supply {X : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : IsPlaneGraph X E)
    (hne : X.Nonempty) :
    ∃ (F : Finset (Set ℂ)) (U : Set ℂ → Finset ℂ),
      2*E.card+4 ≤ 4*X.card+F.card ∧
      (∀ f ∈ F, U f ⊆ X ∧ (U f).card = 3 ∧
        ∀ a ∈ U f, ∀ b ∈ U f, a ≠ b → s(a,b) ∈ E) ∧
      (∀ a b : ℂ, a ≠ b → (F.filter (fun f => a ∈ U f ∧ b ∈ U f)).card ≤ 2) := by
  classical
  obtain ⟨p, hp⟩ := exists_not_mem_drawing X E
  have hfin := faces_finite hP
  set F := hfin.toFinset with hFdef
  set f0 := connectedComponentIn (drawing X E)ᶜ p with hf0def
  have hf0 : f0 ∈ F := hfin.mem_toFinset.2 (mem_faces_iff.2 ⟨p, hp, rfl⟩)
  set F' := F.erase f0 with hF'def
  have hfaces : ∀ f ∈ F', f ∈ faces X E := fun f hf =>
    hfin.mem_toFinset.1 (Finset.mem_of_mem_erase hf)
  have hpf : ∀ f ∈ F', p ∉ f := by
    intro f hf hpf
    obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 (hfaces f hf)
    exact (Finset.mem_erase.1 hf).1 (connectedComponentIn_eq hpf)
  have heul := euler_ineq _ rfl hP hne
  rw [hfin.encard_eq_coe_toFinset_card] at heul
  have heul' : E.card + 2 ≤ F.card + X.card := by exact_mod_cast heul
  have hF'c : F'.card + 1 = F.card := Finset.card_erase_add_one hf0

  have hsum : ∑ f ∈ F', (bdryEdges E f).card ≤ 2 * E.card := by
    calc ∑ f ∈ F', (bdryEdges E f).card
        = ∑ f ∈ F', ∑ e ∈ E, if e ∈ bdryEdges E f then 1 else 0 := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
          ext e
          simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨Finset.mem_of_mem_filter _ h, h⟩, fun h => h.2⟩
      _ = ∑ e ∈ E, (F'.filter (fun f => e ∈ bdryEdges E f)).card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
      _ ≤ ∑ e ∈ E, 2 := by
          refine Finset.sum_le_sum fun e he => ?_
          have h2 := encard_faces_bdry_le_two hP he
          have hsub : ((F'.filter (fun f => e ∈ bdryEdges E f) : Finset (Set ℂ)) : Set (Set ℂ)) ⊆
              {f ∈ faces X E | e ∈ bdryEdges E f} := by
            intro f hf
            rw [Finset.coe_filter] at hf
            exact ⟨hfaces f hf.1, hf.2⟩
          have := (encard_le_encard hsub).trans h2
          rw [Set.encard_coe_eq_coe_finsetCard] at this
          exact_mod_cast this
      _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]


  let G := F'.filter (fun f => (bdryEdges E f).card = 3)
  have hnforest (f : Set ℂ) (hf : f ∈ F') : ¬IsForestE (bdryEdges E f) :=
    not_forest_bdryEdges hP (hfaces f hf) hp (hpf f hf)
  have hshape (f : Set ℂ) (hf : f ∈ F') :=
    W57.PlaneGirth.nonforest_three_or_triangle
      (fun e (he : e ∈ bdryEdges E f) => hP.not_diag e (Finset.mem_of_mem_filter _ he)) (hnforest f hf)
  have lower (f : Set ℂ) (hf : f ∈ F') :
      4 ≤ (bdryEdges E f).card + if (bdryEdges E f).card=3 then 1 else 0 := by
    have hl := (hshape f hf).1
    split_ifs <;> omega
  have hsum' : 4*F'.card ≤ (∑ f ∈ F', (bdryEdges E f).card)+G.card := calc
    _ = ∑ _ ∈ F', 4 := by simp [mul_comm]
    _ ≤ ∑ f ∈ F', ((bdryEdges E f).card + if (bdryEdges E f).card=3 then 1 else 0) :=
      Finset.sum_le_sum lower
    _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id,G]
  have supply : 2*E.card+4 ≤ 4*X.card+G.card := by omega
  have get (f : Set ℂ) (hf : f ∈ G) :
      ∃ S : Finset ℂ, S ⊆ X ∧ S.card = 3 ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s(a,b) ∈ bdryEdges E f := by
    obtain ⟨hF,h3⟩ := Finset.mem_filter.mp hf
    obtain ⟨a,b,c,hab,hbc,hac⟩ := (hshape f hF).2 h3
    have hBE : bdryEdges E f ⊆ E := Finset.filter_subset _ _
    have hx {u v : ℂ} (h : s(u,v) ∈ bdryEdges E f) : u ∈ X :=
      hP.mem_V _ (hBE h) _ (Sym2.mem_iff.mpr (Or.inl rfl))
    have hnd {u v : ℂ} (h : s(u,v) ∈ bdryEdges E f) : u ≠ v := fun hu =>
      hP.not_diag _ (hBE h) (Sym2.mk_isDiag_iff.mpr hu)
    refine ⟨{a,b,c},?_,by simp [hnd hab,hnd hbc,hnd hac],?_⟩
    · intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact hx hab
      · exact hx hbc
      · exact hP.mem_V _ (hBE hac) _ (Sym2.mem_iff.mpr (Or.inr rfl))
    · intro u hu v hv huv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | assumption | contradiction | rw [Sym2.eq_swap]; assumption
  let U (f : Set ℂ) : Finset ℂ := if hf : f ∈ G then (get f hf).choose else ∅
  have hu (f : Set ℂ) (hf : f ∈ G) : U f ⊆ X ∧ (U f).card = 3 ∧
      ∀ a ∈ U f, ∀ b ∈ U f, a ≠ b → s(a,b) ∈ bdryEdges E f := by
    simpa only [U,dif_pos hf] using (get f hf).choose_spec
  refine ⟨G,U,supply,?_,?_⟩
  · intro f hf
    obtain ⟨hs,hc,hm⟩ := hu f hf
    exact ⟨hs,hc,fun a ha b hb hn => Finset.mem_of_mem_filter _ (hm a ha b hb hn)⟩
  · intro a b hab
    let H := G.filter (fun f => a ∈ U f ∧ b ∈ U f)
    by_cases hn : H.Nonempty
    · obtain ⟨f,hf⟩ := hn
      obtain ⟨hG,ha,hb⟩ := Finset.mem_filter.mp hf
      have he : s(a,b) ∈ E := Finset.mem_of_mem_filter _ ((hu f hG).2.2 _ ha _ hb hab)
      have hsub : (H : Set (Set ℂ)) ⊆
          {f ∈ faces X E | s(a,b) ∈ bdryEdges E f} := by
        intro g hg
        obtain ⟨hW,ha',hb'⟩ := Finset.mem_filter.mp hg
        exact ⟨hfaces g (Finset.mem_filter.mp hW).1,(hu g hW).2.2 _ ha' _ hb' hab⟩
      have hc := (Set.encard_le_encard hsub).trans (encard_faces_bdry_le_two hP he)
      rw [Set.encard_coe_eq_coe_finsetCard] at hc
      exact_mod_cast hc
    · change H.card ≤ 2
      rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      decide

/-- Any straight-line plane graph of maximum degree at most six, presented by
neighbor supersets, has disjoint triangles with 14t+4n ≥ 2e+4. -/
theorem planar_face_packing {X : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : IsPlaneGraph X E)
    (hne : X.Nonempty) (N : ℂ → Finset ℂ) (hdegree : ∀ v ∈ X, (N v).card ≤ 6)
    (hadj : ∀ a b : ℂ, s(a,b) ∈ E → b ∈ N a) :
    ∃ L : List (Finset ℂ), L.Pairwise Disjoint ∧
      (∀ T ∈ L, T ⊆ X ∧ T.card = 3 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → s(a,b) ∈ E) ∧
      2*E.card+4 ≤ 4*X.card+14*L.length := by
  classical
  obtain ⟨F,U,hsup,hs,hcap⟩ := face_supply hP hne
  have hh := touched_le_fourteen F U N (fun f hf => (hs f hf).2.1)
    (fun f hf v hv => hdegree v ((hs f hf).1 hv))
    (fun f hf v hv w hw hn => hadj _ _ ((hs f hf).2.2 _ hv _ hw hn)) hcap
  obtain ⟨L,hp,hL,hc⟩ := disjoint_of_touched F U F (by rfl)
    (fun f hf => Finset.card_pos.mp (by rw [(hs f hf).2.1]; decide)) hh
  refine ⟨L,hp,?_,by omega⟩
  intro T ht
  obtain ⟨f,hf,rfl⟩ := hL T ht
  exact hs _ hf

#print axioms face_supply
#print axioms planar_face_packing

end W57.FacePacking
