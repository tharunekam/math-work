import W57NearUnitArea

open Finset Set
open scoped Classical BigOperators

namespace W57.NearUnitLens

private noncomputable def indexPairs (n : ℕ) (p : ℕ → ℕ → Prop) : Finset (ℕ × ℕ) :=
  (Finset.range n).biUnion fun j => ((Finset.range j).filter (fun i => p i j)).image (fun i => (i,j))

private theorem mem_indexPairs {n i j : ℕ} {p : ℕ → ℕ → Prop} :
    (i,j) ∈ indexPairs n p ↔ j < n ∧ i < j ∧ p i j := by
  simp [indexPairs]

private theorem card_indexPairs (n : ℕ) (p : ℕ → ℕ → Prop) :
    ((indexPairs n p).card : ℝ) = pairCount n p := by
  classical
  let block (j : ℕ) := ((Finset.range j).filter (fun i => p i j)).image (fun i => (i,j))
  have hdis : (Finset.range n : Set ℕ).PairwiseDisjoint block := by
    intro j _ k _ hne
    apply Finset.disjoint_left.mpr
    intro z hz hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    obtain ⟨i',_,he⟩ := mem_image.mp hw
    exact hne (congrArg Prod.snd he).symm
  have hcard (j : ℕ) : ((block j).card : ℝ) = ∑ i ∈ Finset.range j, mark (p i j) := by
    rw [show (block j).card = ((Finset.range j).filter fun i => p i j).card from
      card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)]
    calc
      _ = ∑ _i ∈ (Finset.range j).filter (fun i => p i j), (1:ℝ) := by simp
      _ = _ := by rw [sum_filter]; rfl
  change (((Finset.range n).biUnion block).card : ℝ) = _
  rw [card_biUnion hdis,Nat.cast_sum]
  exact sum_congr rfl (fun j _ => hcard j)

/-- Unordered edges represented by their two-element vertex sets. -/
noncomputable def setEdges {α : Type*} (x : ℕ → α) (n : ℕ) (p : ℕ → ℕ → Prop) :
    Finset (Finset α) :=
  (indexPairs n p).image fun ij => {x ij.1, x ij.2}

/-- The same unordered edges with the representation used by the pinned plane graph. -/
noncomputable def symEdges {α : Type*} (x : ℕ → α) (n : ℕ) (p : ℕ → ℕ → Prop) :
    Finset (Sym2 α) :=
  (indexPairs n p).image fun ij => s(x ij.1, x ij.2)

theorem mem_setEdges {α : Type*} {x : ℕ → α} {n : ℕ} {p : ℕ → ℕ → Prop} {T : Finset α} :
    T ∈ setEdges x n p ↔ ∃ i j, j < n ∧ i < j ∧ p i j ∧ {x i,x j} = T := by
  constructor
  · rintro h
    change _ ∈ (indexPairs n p).image _ at h
    obtain ⟨⟨i,j⟩,hij,he⟩ := mem_image.mp h
    subst T
    obtain ⟨hj,hi,hp⟩ := (mem_indexPairs (n := n) (i := i) (j := j) (p := p)).mp hij
    exact ⟨i,j,hj,hi,hp,rfl⟩
  · rintro ⟨i,j,hj,hi,hp,rfl⟩
    exact mem_image_of_mem _ (mem_indexPairs.mpr ⟨hj,hi,hp⟩)

theorem mem_symEdges {α : Type*} {x : ℕ → α} {n : ℕ} {p : ℕ → ℕ → Prop} {T : Sym2 α} :
    T ∈ symEdges x n p ↔ ∃ i j, j < n ∧ i < j ∧ p i j ∧ s(x i,x j) = T := by
  constructor
  · rintro h
    change _ ∈ (indexPairs n p).image _ at h
    obtain ⟨⟨i,j⟩,hij,he⟩ := mem_image.mp h
    subst T
    obtain ⟨hj,hi,hp⟩ := (mem_indexPairs (n := n) (i := i) (j := j) (p := p)).mp hij
    exact ⟨i,j,hj,hi,hp,rfl⟩
  · rintro ⟨i,j,hj,hi,hp,rfl⟩
    exact mem_image_of_mem _ (mem_indexPairs.mpr ⟨hj,hi,hp⟩)

private theorem pair_inj {α : Type*} {x : ℕ → α} {n : ℕ} {p : ℕ → ℕ → Prop}
    (hx : ∀ i < n, ∀ j < n, x i = x j → i = j)
    {i j a b : ℕ} (hh : (i,j) ∈ indexPairs n p) (hh' : (a,b) ∈ indexPairs n p)
    (hi : x i = x a ∨ x i = x b) (hj : x j = x a ∨ x j = x b) : (i,j) = (a,b) := by
  obtain ⟨hjn,hij,_⟩ := mem_indexPairs.mp hh
  obtain ⟨hbn,hab,_⟩ := mem_indexPairs.mp hh'
  have hin := hij.trans hjn
  have han := hab.trans hbn
  rcases hi with h | h <;> rcases hj with h' | h'
  · have := hx i hin a han h
    have := hx j hjn a han h'
    omega
  · exact Prod.ext (hx i hin a han h) (hx j hjn b hbn h')
  · have := hx i hin b hbn h
    have := hx j hjn a han h'
    omega
  · have := hx i hin b hbn h
    have := hx j hjn b hbn h'
    omega

theorem card_setEdges {α : Type*} (x : ℕ → α) (n : ℕ) (p : ℕ → ℕ → Prop)
    (hx : ∀ i < n, ∀ j < n, x i = x j → i = j) :
    ((setEdges x n p).card : ℝ) = pairCount n p := by
  classical
  rw [setEdges,Finset.card_image_iff.mpr ?_,card_indexPairs]
  rintro ⟨i,j⟩ hij ⟨a,b⟩ hab (h : {x i,x j} = ({x a,x b} : Finset α))
  apply pair_inj hx hij hab
  · have hv : x i ∈ ({x a,x b} : Finset α) := h ▸ (by simp : x i ∈ ({x i,x j} : Finset α))
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hv
  · have hv : x j ∈ ({x a,x b} : Finset α) := h ▸ (by simp : x j ∈ ({x i,x j} : Finset α))
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hv

theorem card_symEdges {α : Type*} (x : ℕ → α) (n : ℕ) (p : ℕ → ℕ → Prop)
    (hx : ∀ i < n, ∀ j < n, x i = x j → i = j) :
    ((symEdges x n p).card : ℝ) = pairCount n p := by
  classical
  rw [symEdges,Finset.card_image_iff.mpr ?_,card_indexPairs]
  rintro ⟨i,j⟩ hij ⟨a,b⟩ hab (h : s(x i,x j) = s(x a,x b))
  apply pair_inj hx hij hab
  · exact Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left (x i) (x j))
  · exact Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_right (x i) (x j))

#print axioms card_setEdges
#print axioms card_symEdges

end W57.NearUnitLens
