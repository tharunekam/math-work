import W57ContactExtension
import W57FreeFamily

/-! Integer intervals of unit-contact counts among triangle-free global minimizers. -/

open Set Metric EuclideanGeometry
open E99.ContactMinimal E99.Skeleton Erdos99
open scoped Classical

namespace W57.ContactExtension

set_option maxHeartbeats 1000000 in
/-- One slide creates exactly one new unordered unit pair and activates at most two sites. -/
theorem contact_count_step {A : Finset ℝ²} {n : ℕ} (hA : TriangleFreeMinimizer n A)
    {p : ℝ²} (hp : p ∈ A) (hfree : p ∉ skeleton A) :
    ∃ B : Finset ℝ², TriangleFreeMinimizer n B ∧
      Metric.diam (B : Set ℝ²) = Metric.diam (A : Set ℝ²) ∧ skeleton A ⊆ skeleton B ∧
      (unitEdges B).card = (unitEdges A).card + 1 ∧
      (skeleton B).card ≤ (skeleton A).card + 2 := by
  classical
  obtain ⟨B,hB,hD,hgrow,x,q,hform,hfresh,hq,hxq,hu⟩ := extend_isolated_data hA hp hfree
  have hxB : x ∈ B := hform ▸ Finset.mem_insert_self _ _
  have hqB : q ∈ B := hform ▸ Finset.mem_insert_of_mem hq
  have hold (r : ℝ²) (hr : r ∈ B) (hne : r ≠ x) : r ∈ A := by
    rw [hform] at hr
    exact (Finset.mem_erase.mp ((Finset.mem_insert.mp hr).resolve_left hne)).2
  have hnew (u v : ℝ²) (he : s(u,v) ∈ unitEdges B) :
      s(u,v) = s(x,q) ∨ s(u,v) ∈ unitEdges A := by
    obtain ⟨huB,hvB,hd⟩ := Erdos99.mem_unitEdges.mp he
    by_cases hux : u = x
    · exact Or.inl (Sym2.eq_iff.mpr (Or.inl ⟨hux,hu v hvB (hux ▸ hd)⟩))
    by_cases hvx : v = x
    · have hxv : dist x u = 1 := (dist_comm _ _).trans (hvx ▸ hd)
      exact Or.inl (Sym2.eq_iff.mpr (Or.inr ⟨hu u huB hxv,hvx⟩))
    · exact Or.inr (Erdos99.mem_unitEdges.mpr ⟨hold _ huB hux,hold _ hvB hvx,hd⟩)
  have hgraph : unitEdges B = insert s(x,q) (unitEdges A) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_insert]
      constructor
      · exact hnew u v
      · rintro (he | he)
        · rw [he]
          exact Erdos99.mem_unitEdges.mpr ⟨hxB,hqB,hxq⟩
        · obtain ⟨hau,hav,hd⟩ := Erdos99.mem_unitEdges.mp he
          obtain ⟨hus,hvs⟩ := mem_skeleton_of_dist_eq_one hau hav hd
          exact Erdos99.mem_unitEdges.mpr
            ⟨skeleton_subset B (hgrow.1 hus),skeleton_subset B (hgrow.1 hvs),hd⟩
  have hsk : skeleton B ⊆ insert x (insert q (skeleton A)) := by
    intro u huB
    obtain ⟨huB,v,hvB,hd⟩ := mem_skeleton.mp huB
    rcases hnew u v (Erdos99.mem_unitEdges.mpr ⟨huB,hvB,hd⟩) with he | he
    · rcases Sym2.eq_iff.mp he with he | he
      · exact Finset.mem_insert.mpr (Or.inl he.1)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl he.1))
    · obtain ⟨hau,hav,hunit⟩ := Erdos99.mem_unitEdges.mp he
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        ((mem_skeleton_of_dist_eq_one hau hav hunit).1))
  refine ⟨B,hB,hD,hgrow.1,?_,?_⟩
  · rw [hgraph,Finset.card_insert_of_notMem (fun he => hfresh (Erdos99.mem_unitEdges.mp he).1)]
  · have h₁ := Finset.card_le_card hsk
    have h₂ := Finset.card_insert_le x (insert q (skeleton A))
    have h₃ := Finset.card_insert_le q (skeleton A)
    omega

/-- From f initially isolated sites, every contact count from the starting count through
the starting count plus ceil(f/2) occurs, at the same diameter and cardinality. -/
theorem contact_count_interval {n : ℕ} {A : Finset ℝ²} (hA : TriangleFreeMinimizer n A)
    (j : ℕ) (hj : j ≤ (A.card - (skeleton A).card + 1) / 2) :
    ∃ B : Finset ℝ², TriangleFreeMinimizer n B ∧
      Metric.diam (B : Set ℝ²) = Metric.diam (A : Set ℝ²) ∧ skeleton A ⊆ skeleton B ∧
      (unitEdges B).card = (unitEdges A).card + j := by
  classical
  induction j generalizing A with
  | zero => exact ⟨A,hA,rfl,Finset.Subset.rfl,by omega⟩
  | succ j ih =>
    have hlt : (skeleton A).card < A.card := by omega
    obtain ⟨p,hp,hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨B,hB,hD,hkeep,hcount,hgrow⟩ := contact_count_step hA hp hf
    have hc : B.card = A.card := hB.1.trans hA.1.symm
    have hremain : j ≤ (B.card - (skeleton B).card + 1) / 2 := by omega
    obtain ⟨C,hC,hCD,hBC,hcountC⟩ := ih hB hremain
    exact ⟨C,hC,hCD.trans hD,hkeep.trans hBC,by omega⟩

/-- At every sufficiently large counterexample cardinality, a consecutive interval of
contact counts has length ell+1 with 2 ell > 19 D+1, all at the same global optimum. -/
theorem eventually_long_contact_interval :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², TriangleFreeMinimizer n A →
      ∃ m ℓ : ℕ, 19 * Metric.diam (A : Set ℝ²) + 1 < 2 * (ℓ : ℝ) ∧
        ∀ j ≤ ℓ, ∃ B : Finset ℝ², TriangleFreeMinimizer n B ∧
          Metric.diam (B : Set ℝ²) = Metric.diam (A : Set ℝ²) ∧
          (unitEdges B).card = m + j := by
  obtain ⟨N,hN⟩ := W57.FreeFamily.eventually_many_free_disks
  refine ⟨N,?_⟩
  intro n hn A hA
  obtain ⟨C,hC,hD,hfree,_⟩ := hN n hn A hA
  let f := C.card - (skeleton C).card
  let ℓ := (f+1)/2
  have hcast : (f : ℝ) ≤ 2 * (ℓ : ℝ) := by
    have h : f ≤ 2 * ℓ := by dsimp [ℓ]; omega
    exact_mod_cast h
  rw [Finset.card_sdiff_of_subset (skeleton_subset C)] at hfree
  refine ⟨(unitEdges C).card,ℓ,lt_of_lt_of_le hfree hcast,?_⟩
  intro j hj
  obtain ⟨B,hB,hBD,_,hc⟩ := contact_count_interval hC.1 j hj
  exact ⟨B,hB,hBD.trans hD,hc⟩

/-- Covering all realized contact counts at n by at most (19D+3)/2 integers
eventually is equivalent to the canonical triangle conclusion. -/
theorem target_iff_eventually_few_counts :
    (type_of% @Erdos99.erdos_99) ↔ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ A : Finset ℝ², TriangleFreeMinimizer n A →
        ∃ L : Finset ℕ, 2 * (L.card : ℝ) ≤ 19 * Metric.diam (A : Set ℝ²) + 3 ∧
          ∀ B : Finset ℝ², TriangleFreeMinimizer n B → (unitEdges B).card ∈ L := by
  constructor
  · intro htarget
    have hnone := no_isContactMinimal_iff.mpr htarget
    filter_upwards [hnone] with n hn
    intro A hA
    obtain ⟨B,hB⟩ := exists_isContactMinimal ⟨A,hA⟩
    exact (hn B hB).elim
  · intro hsmall
    apply no_isContactMinimal_iff.mp
    obtain ⟨N,hN⟩ := eventually_long_contact_interval
    filter_upwards [hsmall,Filter.eventually_ge_atTop N] with n hn hlarge
    intro A hA
    obtain ⟨m,ℓ,hℓ,hinterval⟩ := hN n hlarge A hA.1
    obtain ⟨L,hcap,hcover⟩ := hn A hA.1
    let I := (Finset.range (ℓ+1)).image (fun j => m+j)
    have hsub : I ⊆ L := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨B,hB,_,he⟩ := hinterval j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      exact he ▸ hcover B hB
    have hinj : Function.Injective (fun j : ℕ => m+j) := fun _ _ he => Nat.add_left_cancel he
    have hc := Finset.card_le_card hsub
    rw [show I = (Finset.range (ℓ+1)).image (fun j => m+j) from rfl,
      Finset.card_image_of_injective _ hinj,Finset.card_range] at hc
    have hcr : (ℓ : ℝ) + 1 ≤ (L.card : ℝ) := by exact_mod_cast hc
    linarith

#print axioms contact_count_step
#print axioms contact_count_interval
#print axioms eventually_long_contact_interval
#print axioms target_iff_eventually_few_counts

end W57.ContactExtension
