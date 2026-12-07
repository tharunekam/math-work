import FleetHelpers.CodegreeSampling

namespace FleetHelpers.StarIncidence
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Possible leaves outside a given set of centres. -/
def leaves (F : Finset (Finset V)) (C : Finset V) : Finset V :=
  univ.filter fun z => z ∉ C ∧ insert z C ∈ F

def completions (F : Finset (Finset V)) (C : Finset V) (k : ℕ) : Finset (Finset V) :=
  ((leaves F C).powersetCard k).image (C ∪ ·)

def centres (F : Finset (Finset V)) (T : Finset V) (r k : ℕ) : Finset (Finset V) :=
  (univ.powersetCard r).filter fun C => T ∈ completions F C k

theorem separate {F : Finset (Finset V)} {C L : Finset V} (h : L ⊆ leaves F C) :
    Disjoint C L := by
  apply Finset.disjoint_left.mpr
  intro x hx hxy
  exact (Finset.mem_filter.mp (h hxy)).2.1 hx

theorem recover {F : Finset (Finset V)} {C L : Finset V} (h : L ⊆ leaves F C) :
    (C ∪ L) \ C = L := by
  ext x
  have away : x ∈ L → x ∉ C := fun hx => (Finset.mem_filter.mp (h hx)).2.1
  simp only [mem_sdiff,mem_union]
  aesop

theorem completion_count (F : Finset (Finset V)) (C : Finset V) (k : ℕ) :
    (completions F C k).card = (leaves F C).card.choose k := by
  unfold completions
  rw [Finset.card_image_of_injOn,card_powersetCard]
  intro X hX Y hY h
  have heq := congrArg (fun U : Finset V => U \ C) h
  simpa only [recover (mem_powersetCard.mp hX).1,recover (mem_powersetCard.mp hY).1] using heq

theorem completion_size {F : Finset (Finset V)} {T C : Finset V} {k : ℕ}
    (h : T ∈ completions F C k) : T.card = C.card + k := by
  obtain ⟨L,hL,rfl⟩ := mem_image.mp h
  obtain ⟨hsub,hsize⟩ := mem_powersetCard.mp hL
  exact (card_union_of_disjoint (separate hsub)).trans (by rw [hsize])

/-- Literal unlabelled central sets in actual induced vertex samples. -/
theorem incidence (F : Finset (Finset V)) (r k : ℕ) :
    (∑ T∈univ.powersetCard (r+k),(centres F T r k).card) =
    ∑ C∈univ.powersetCard r,(leaves F C).card.choose k := by
  classical
  have row (T : Finset V) : (centres F T r k).card =
      ∑ C∈univ.powersetCard r, if T ∈ completions F C k then 1 else 0 := by
    simp [centres]
  simp_rw [row]
  rw [sum_comm]
  apply sum_congr rfl
  intro C hC
  have cover : (univ.powersetCard (r+k)).filter (· ∈ completions F C k) = completions F C k := by
    ext T
    constructor
    · exact fun ht => (mem_filter.mp ht).2
    · intro ht
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        (completion_size ht).trans (by rw [(mem_powersetCard.mp hC).2])⟩,ht⟩
  rw [← sum_filter,cover]
  simpa using completion_count F C k

theorem literal {F : Finset (Finset V)} {T C : Finset V} {k : ℕ} :
    T ∈ completions F C k ↔
    C ⊆ T ∧ (T \ C).card = k ∧ ∀ z ∈ T \ C, insert z C ∈ F := by
  constructor
  · intro h
    obtain ⟨L,hL,rfl⟩ := mem_image.mp h
    obtain ⟨hsub,hsize⟩ := mem_powersetCard.mp hL
    rw [recover hsub]
    exact ⟨Finset.subset_union_left,hsize,fun z hz => (mem_filter.mp (hsub hz)).2.2⟩
  · rintro ⟨hsub,hsize,hf⟩
    apply mem_image.mpr
    refine ⟨T \ C,mem_powersetCard.mpr ⟨?_,hsize⟩,?_⟩
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hz).2,hf z hz⟩
    · ext z
      simp only [mem_union,mem_sdiff]
      by_cases h : z ∈ C
      · simp [h,hsub h]
      · simp [h]

end FleetHelpers.StarIncidence
