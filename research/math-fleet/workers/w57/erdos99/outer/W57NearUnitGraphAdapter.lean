import W57PlaneGirth
import W57ShortPlaneGraph
import W57NearUnitDegree
import W57TrianglePacking

open Finset Set Metric
open scoped Classical
namespace W57.NearUnitTriangles

open W57.TrianglePacking

/-- The three sites are distinct, with every side short enough for the prescribed scale. -/
def Triple {α : Type*} [MetricSpace α] (R : ℝ) (T : Finset α) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a,b,c} ∧
    dist a b ≤ R ∧ dist a c ≤ R ∧ dist b c ≤ R

private theorem support_inj {α : Type*} : Function.Injective (Sym2.toFinset (α := α)) := by
  intro e f h
  apply Sym2.ext
  intro p
  simp only [← Sym2.mem_toFinset,h]

private theorem support_pair {B : Finset (Sym2 ℂ)} {a b : ℂ} :
    {a,b} ∈ B.image Sym2.toFinset ↔ s(a,b) ∈ B := by
  rw [← Sym2.toFinset_mk_eq,Finset.mem_image]
  exact ⟨fun ⟨e,he,h⟩ => support_inj h ▸ he,fun h => ⟨_,h,rfl⟩⟩

theorem graph_family (X : Finset ℂ) (B : Finset (Sym2 ℂ)) {R : ℝ}
    (hR : R ≤ 21/20)
    (hsep : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 1 ≤ dist a b)
    (hedge : ∀ a b, s(a,b) ∈ B → a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ dist a b ≤ R)
    (hcount : 47*X.card < 19*B.card) :
    ∃ ts : List (Finset ℂ), ts.Pairwise Disjoint ∧
      (∀ T ∈ ts, T ⊆ X ∧ Triple R T) ∧ X.card < 19*ts.length := by
  classical
  let E := B.image Sym2.toFinset
  have edge (a b : ℂ) (h : ({a,b}:Finset ℂ) ∈ E) := hedge a b (support_pair.mp h)
  have hfull : internal E X = E := by
    ext T
    constructor
    · exact fun h => (mem_filter.mp h).1
    · intro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      refine mem_filter.mpr ⟨mem_image_of_mem _ he,?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨ha,hb,_⟩ := hedge a b he
        intro z hz
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hz) with rfl | rfl <;> assumption
  have hdeg (v : ℂ) : (E.filter (v ∈ ·)).card ≤ 6 := by
    let N := X.filter (fun z => z ≠ v ∧ dist z v ≤ R)
    have hN : ∀ z ∈ N, z ∈ X := fun z hz => (mem_filter.mp hz).1
    by_cases hvX : v ∈ X
    · have hnc := W57.NearUnitDegree.annulus_card_le_six N id v
        (fun i hi j hj h => hsep i (hN i hi) j (hN j hj) h)
        (fun i hi => ⟨hsep i (hN i hi) v hvX (mem_filter.mp hi).2.1, (mem_filter.mp hi).2.2.trans hR⟩)
      have hsub : E.filter (v ∈ ·) ⊆ N.image (fun z => ({v,z}:Finset ℂ)) := by
        intro T hT
        obtain ⟨ht,hv⟩ := mem_filter.mp hT
        obtain ⟨e,he,rfl⟩ := mem_image.mp ht
        induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨ha,hb,hab,hr⟩ := hedge a b he
          rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv) with h₁ | h₂
          · subst a
            exact Finset.mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hab.symm,(dist_comm b v).trans_le hr⟩,
              Sym2.toFinset_mk_eq.symm⟩
          · subst b
            exact Finset.mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hab,hr⟩,
              (Finset.pair_comm v a).trans Sym2.toFinset_mk_eq.symm⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hnc)
    · have hz : E.filter (v ∈ ·) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro T h
        obtain ⟨ht,hv⟩ := mem_filter.mp h
        have hT : T ∈ internal E X := by rw [hfull]; exact ht
        exact hvX ((mem_filter.mp hT).2 hv)
      simp [hz]
  have hsparse (V : Finset ℂ) (hV : V ⊆ X)
      (ht : ∀ T ⊆ V, ¬triangle E T) : (internal E V).card ≤ 2*V.card := by
    let B' := B.filter (fun e => e.toFinset ⊆ V)
    have hE' : internal E V = B'.image Sym2.toFinset := by
      ext T
      constructor
      · intro h
        obtain ⟨hE,hV'⟩ := mem_filter.mp h
        obtain ⟨e,he,rfl⟩ := mem_image.mp hE
        exact mem_image_of_mem _ (mem_filter.mpr ⟨he,hV'⟩)
      · intro h
        obtain ⟨e,he,rfl⟩ := mem_image.mp h
        obtain ⟨hb',hv⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_image_of_mem _ hb',hv⟩
    have hB' (a b : ℂ) (h : s(a,b) ∈ B') : a ∈ V ∧ b ∈ V ∧ a ≠ b ∧ dist a b^2 < 2 := by
      obtain ⟨hB,hV'⟩ := mem_filter.mp h
      obtain ⟨_,_,hne,hR'⟩ := hedge a b hB
      refine ⟨hV' (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)),
        hV' (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)),hne,?_⟩
      have hsq := (sq_le_sq₀ dist_nonneg (by norm_num : 0 ≤ (21/20 : ℝ))).mpr (hR'.trans hR)
      linarith
    rw [hE',Finset.card_image_of_injective _ support_inj]
    by_cases hvn : V.Nonempty
    · have hplane := W57.ShortEdges.isPlaneGraph_of_short
          (fun a ha b hb hne => hsep a (hV ha) b (hV hb) hne) hB'
      apply (W57.PlaneGirth.plane_edge_bounds hplane hvn).2
      intro a b c hab hbc hac
      obtain ⟨ha,hb,hab',_⟩ := hB' a b hab
      obtain ⟨_,hc,hbc',_⟩ := hB' b c hbc
      have hsub : ({a,b,c} : Finset ℂ) ⊆ V := by
        intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      exact ht _ hsub ⟨a,b,c,hab',(hB' a c hac).2.2.1,hbc',rfl,
        support_pair.mpr (mem_filter.mp hab).1,support_pair.mpr (mem_filter.mp hac).1,
        support_pair.mpr (mem_filter.mp hbc).1⟩
    · have hzero : B' = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        induction e using Sym2.ind with
        | _ a b => exact hvn ⟨a,(hB' a b he).1⟩
      simp [hzero]
  have hden : 47*X.card < 19*(internal E X).card := by
    rwa [hfull,show E.card = B.card from Finset.card_image_of_injective _ support_inj]
  obtain ⟨ts,hpair,htri,hlen⟩ := many_disjoint_triangles E X hdeg hsparse hden
  refine ⟨ts,hpair,?_,hlen⟩
  intro T hT
  obtain ⟨hs,a,b,c,hab,hac,hbc,hset,eab,eac,ebc⟩ := htri T hT
  exact ⟨hs,a,b,c,hab,hac,hbc,hset,(edge a b eab).2.2.2,(edge a c eac).2.2.2,(edge b c ebc).2.2.2⟩

#print axioms graph_family

end W57.NearUnitTriangles
