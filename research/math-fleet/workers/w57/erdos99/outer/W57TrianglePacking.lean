import Mathlib

open Finset
open scoped Classical
namespace W57.TrianglePacking

variable {α : Type*} [DecidableEq α]

/-- An edge is represented by its unordered set of endpoints. -/
def internal (E : Finset (Finset α)) (A : Finset α) := E.filter (· ⊆ A)

def triangle (E : Finset (Finset α)) (T : Finset α) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a,b,c} ∧ {a,b} ∈ E ∧ {a,c} ∈ E ∧ {b,c} ∈ E

/-- Deleting a triangle in a graph of maximum degree six removes at most
fifteen undirected edges. The three edges internal to the triangle each
contribute two to its degree sum. -/
theorem deletion_bound (E : Finset (Finset α)) (A T : Finset α)
    (ht : triangle E T) (hTA : T ⊆ A)
    (degree : ∀ v, (E.filter (v ∈ ·)).card ≤ 6) :
    (internal E A).card ≤ (internal E (A \ T)).card+15 := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,rfl,habE,hacE,hbcE⟩ := ht
  let I (v : α) := E.filter (v ∈ ·)
  have hba : ({a,b}:Finset α) ∈ I b := mem_filter.mpr ⟨habE,by simp⟩
  have hca : ({a,c}:Finset α) ∈ I c := mem_filter.mpr ⟨hacE,by simp⟩
  have hcb : ({b,c}:Finset α) ≠ {a,c} := by
    intro he
    have h : b ∈ ({a,c}:Finset α) := he ▸ (show b ∈ ({b,c}:Finset α) by simp)
    simp [hab.symm,hbc] at h
  have hcb' : ({b,c}:Finset α) ∈ (I c).erase {a,c} :=
    mem_erase.mpr ⟨hcb,mem_filter.mpr ⟨hbcE,by simp⟩⟩
  let B := A \ {a,b,c}
  let U := (I b).erase {a,b}
  let V := ((I c).erase {a,c}).erase {b,c}
  have cover : internal E A ⊆ ((internal E B ∪ I a) ∪ U) ∪ V := by
    intro e he
    obtain ⟨heE,hea⟩ := mem_filter.mp he
    by_cases ha : a ∈ e
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨heE,ha⟩)))
    by_cases hb : b ∈ e
    · apply mem_union_left _ (mem_union_right _ ?_)
      exact mem_erase.mpr ⟨fun eq => ha (eq ▸ (by simp)),mem_filter.mpr ⟨heE,hb⟩⟩
    by_cases hc : c ∈ e
    · apply mem_union_right
      exact mem_erase.mpr ⟨fun eq => hb (eq ▸ (by simp)),mem_erase.mpr
        ⟨fun eq => ha (eq ▸ (by simp)),mem_filter.mpr ⟨heE,hc⟩⟩⟩
    apply mem_union_left _ (mem_union_left _ (mem_union_left _ ?_))
    refine mem_filter.mpr ⟨heE,?_⟩
    intro v hv
    refine mem_sdiff.mpr ⟨hea hv,?_⟩
    intro heq
    simp only [mem_insert,mem_singleton] at heq
    rcases heq with rfl | rfl | rfl <;> contradiction
  have h₁ := Finset.card_le_card cover
  have h₂ := Finset.card_union_le (internal E B) (I a)
  have h₃ := Finset.card_union_le (internal E B ∪ I a) U
  have h₄ := Finset.card_union_le ((internal E B ∪ I a) ∪ U) V
  have h₅ := Finset.card_erase_add_one hba
  have h₆ := Finset.card_erase_add_one hca
  have h₇ := Finset.card_erase_add_one hcb'
  have da : (I a).card ≤ 6 := degree a
  have db : (I b).card ≤ 6 := degree b
  have dc : (I c).card ≤ 6 := degree c
  change (internal E A).card ≤ (internal E B).card + 15
  dsimp [U,V] at h₁ h₃ h₄
  omega

/-- A dense degree-six graph for which every triangle-free induced subgraph
has at most twice as many edges as vertices contains disjoint triangles. -/
theorem disjoint_triangles (E : Finset (Finset α)) (A : Finset α)
    (degree : ∀ v, (E.filter (v ∈ ·)).card ≤ 6)
    (sparse : ∀ V ⊆ A, (∀ T ⊆ V, ¬triangle E T) → (internal E V).card ≤ 2*V.card) :
    ∃ ts : List (Finset α), ts.Pairwise Disjoint ∧
      (∀ T ∈ ts, T ⊆ A ∧ triangle E T) ∧
      (internal E A).card ≤ 2*A.card+9*ts.length := by
  classical
  by_cases h : ∃ T ⊆ A, triangle E T
  · obtain ⟨T,hTA,ht⟩ := h
    let B := A \ T
    have hcard : T.card=3 := by
      obtain ⟨a,b,c,hab,hac,hbc,rfl,_⟩ := ht
      simp [hab,hac,hbc]
    have hcB : B.card+3=A.card := by
      have hh := Finset.card_sdiff_add_card_eq_card hTA
      simpa [B,hcard] using hh
    have hBA : B ⊆ A := Finset.sdiff_subset
    have hsmall : B.card < A.card := by omega
    obtain ⟨ts,hpair,hts,hcount⟩ := disjoint_triangles E B degree
      (fun V hv => sparse V (hv.trans hBA))
    refine ⟨T::ts,List.pairwise_cons.mpr ⟨?_,hpair⟩,?_,?_⟩
    · intro u hu
      exact Finset.disjoint_left.mpr fun v hv hu' => (Finset.mem_sdiff.mp ((hts u hu).1 hu')).2 hv
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hm
      · exact ⟨hTA,ht⟩
      · exact ⟨(hts u hm).1.trans hBA,(hts u hm).2⟩
    · have del := deletion_bound E A T ht hTA degree
      change (internal E A).card ≤ (internal E B).card+15 at del
      simp only [List.length_cons]
      omega
  · refine ⟨[],by simp,by simp,?_⟩
    simpa using sparse A (by rfl) (fun T hTA ht => h ⟨T,hTA,ht⟩)
termination_by A.card

/-- More than 47/19 edges per vertex guarantee strictly more than n/19
vertex-disjoint triangles. -/
theorem many_disjoint_triangles (E : Finset (Finset α)) (A : Finset α)
    (degree : ∀ v, (E.filter (v ∈ ·)).card ≤ 6)
    (sparse : ∀ V ⊆ A, (∀ T ⊆ V, ¬triangle E T) → (internal E V).card ≤ 2*V.card)
    (density : 47*A.card < 19*(internal E A).card) :
    ∃ ts : List (Finset α), ts.Pairwise Disjoint ∧ (∀ T ∈ ts, T ⊆ A ∧ triangle E T) ∧
      A.card < 19*ts.length := by
  obtain ⟨ts,hp,ht,he⟩ := disjoint_triangles E A degree sparse
  exact ⟨ts,hp,ht,by omega⟩

#print axioms deletion_bound
#print axioms disjoint_triangles
#print axioms many_disjoint_triangles

end W57.TrianglePacking
