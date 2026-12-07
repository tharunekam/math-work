import ProjectiveSeam

/-! Count distinct primitive projective edges on one actual affine
supporting line, including the edge through the point at infinity. -/
namespace OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveLineEdges
open OMA.P_Erdos101_erdos_101_R22_H1
open ProjectiveSeam
noncomputable section
open scoped Classical Finset

def marks (A : Finset Line) (l : Line) : Finset ℝ :=
  (A.erase l).image (interParam l)

def lowerCut (T : Finset ℝ) (u : ℝ) : Finset ℝ := T.filter (· < u)

private theorem reg_of_not_mem {A : Finset Line} {l : Line} {u : ℝ}
    (hu : u ∉ marks A l) {h : Line} (hh : h ∈ A.erase l) : u ≠ interParam l h :=
  fun eq => hu (Finset.mem_image.mpr ⟨h, hh, eq.symm⟩)

private theorem no_marks_iff {T : Finset ℝ} {a b : ℝ} (hab : a < b) (ha : a ∉ T) :
    (∀ v ∈ T, ¬ (a < v ∧ v < b)) ↔ lowerCut T a = lowerCut T b := by
  constructor
  · intro hn
    ext v
    simp only [lowerCut, Finset.mem_filter]
    constructor
    · rintro ⟨hv, hlt⟩
      exact ⟨hv, hlt.trans hab⟩
    · rintro ⟨hv, hlt⟩
      refine ⟨hv, ?_⟩
      have hne : a ≠ v := fun eq => ha (eq.symm ▸ hv)
      rcases lt_or_gt_of_ne hne with H | H
      · exact False.elim (hn v hv ⟨H,hlt⟩)
      · exact H
  · intro he v hv hbetween
    have hmem : v ∈ lowerCut T b := Finset.mem_filter.mpr ⟨hv, hbetween.2⟩
    rw [← he] at hmem
    exact (not_lt_of_gt hbetween.1) (Finset.mem_filter.mp hmem).2

private theorem all_marks_iff {T : Finset ℝ} {a b : ℝ} (ha : a ∉ T) :
    (∀ v ∈ T, a < v ∧ v < b) ↔ lowerCut T a = ∅ ∧ lowerCut T b = T := by
  constructor
  · intro h
    constructor
    · ext v
      simp only [lowerCut, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hv, hv'⟩
      exact (not_lt_of_gt (h v hv).1) hv'
    · ext v
      simp only [lowerCut, Finset.mem_filter]
      exact ⟨And.left, fun hv => ⟨hv,(h v hv).2⟩⟩
  · rintro ⟨lo, hi⟩ v hv
    have hB : v ∈ lowerCut T b := hi.symm ▸ hv
    have nA : v ∉ lowerCut T a := by rw [lo]; exact Finset.notMem_empty v
    have neq : a ≠ v := fun eq => ha (eq.symm ▸ hv)
    have hlt : ¬ v < a := fun h => nA (Finset.mem_filter.mpr ⟨hv,h⟩)
    exact ⟨lt_of_le_of_ne (le_of_not_gt hlt) neq, (Finset.mem_filter.mp hB).2⟩

/-- The ordered pair of empty and full affine cuts is the only extra
identification among projective edges. -/
theorem cut_classification {A : Finset Line} {l m : Line} (hm : m ∈ A)
    (hl : l ∈ A) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) {a b : ℝ} (hab : a < b)
    (ha : a ∉ marks A l) (hb : b ∉ marks A l) :
    edgePair A m l a = edgePair A m l b ↔
      lowerCut (marks A l) a = lowerCut (marks A l) b ∨
        lowerCut (marks A l) a = ∅ ∧ lowerCut (marks A l) b = marks A l := by
  rw [edgePair_eq_iff hm hl hn ht hab (fun _ hh => ⟨reg_of_not_mem ha hh, reg_of_not_mem hb hh⟩),
    ← no_marks_iff hab ha, ← all_marks_iff ha]
  simp only [marks, Finset.forall_mem_image]

private def witness (T I : Finset ℝ) : ℝ :=
  Classical.epsilon (fun u : ℝ => u ∉ T ∧ I = lowerCut T u)

private theorem witness_spec {T I : Finset ℝ} (hi : I ∈ cuts1D T) :
    witness T I ∉ T ∧ I = lowerCut T (witness T I) :=
  Classical.epsilon_spec (Finset.mem_filter.mp hi).2

private theorem cut_mem {T : Finset ℝ} {u : ℝ} (hu : u ∉ T) : lowerCut T u ∈ cuts1D T :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), u, hu, rfl⟩

private theorem top_mem (T : Finset ℝ) : T ∈ cuts1D T := by
  obtain ⟨u, hu, hcard⟩ := exists_cut1D_of_le T T.card le_rfl
  have e : T.filter (· < u) = T :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
  have hw := cut_mem hu
  change T.filter (· < u) ∈ cuts1D T at hw
  rwa [e] at hw

private theorem empty_mem (T : Finset ℝ) : ∅ ∈ cuts1D T := by
  obtain ⟨u, hu, hcard⟩ := exists_cut1D_of_le T 0 (Nat.zero_le _)
  have e : T.filter (· < u) = ∅ := Finset.card_eq_zero.mp hcard
  have hw := cut_mem hu
  change T.filter (· < u) ∈ cuts1D T at hw
  rwa [e] at hw

/-- Represent every cut except the full cut by its actual incident face pair. -/
def primitiveEdges (A : Finset Line) (m l : Line) : Finset (Finset (Finset Line)) :=
  let T := marks A l
  ((cuts1D T).erase T).image (fun I => edgePair A m l (witness T I))

private theorem cut_eq_of_proper {A : Finset Line} {l m : Line} (hm : m ∈ A)
    (hl : l ∈ A) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) {a b : ℝ}
    (ha : a ∉ marks A l) (hb : b ∉ marks A l)
    (pa : lowerCut (marks A l) a ≠ marks A l) (pb : lowerCut (marks A l) b ≠ marks A l)
    (he : edgePair A m l a = edgePair A m l b) :
    lowerCut (marks A l) a = lowerCut (marks A l) b := by
  rcases lt_trichotomy a b with hab | hab | hba
  · exact ((cut_classification hm hl hn ht hab ha hb).mp he).elim id (fun h => (pb h.2).elim)
  · rw [hab]
  · exact (((cut_classification hm hl hn ht hba hb ha).mp he.symm).elim id
      (fun h => (pa h.2).elim)).symm

theorem card_primitiveEdges {A : Finset Line} {m l : Line} (hm : m ∈ A)
    (hl : l ∈ A) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) :
    (primitiveEdges A m l).card = (marks A l).card := by
  let T := marks A l
  have inj : Set.InjOn (fun I => edgePair A m l (witness T I))
      (((cuts1D T).erase T) : Set (Finset ℝ)) := by
    intro I hI J hJ eq
    have Hi := witness_spec (Finset.mem_of_mem_erase hI)
    have Hj := witness_spec (Finset.mem_of_mem_erase hJ)
    have nI := Finset.ne_of_mem_erase hI
    have nJ := Finset.ne_of_mem_erase hJ
    rw [Hi.2] at nI
    rw [Hj.2] at nJ
    exact Hi.2.trans ((cut_eq_of_proper hm hl hn ht Hi.1 Hj.1 nI nJ eq).trans Hj.2.symm)
  change (Finset.image _ ((cuts1D T).erase T)).card = T.card
  rw [Finset.card_image_of_injOn inj, Finset.card_erase_of_mem (top_mem T), card_cuts1D]
  omega

private theorem edgePair_eq_of_cut_eq {A : Finset Line} {l m : Line} (hm : m ∈ A)
    (hl : l ∈ A) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) {a b : ℝ}
    (ha : a ∉ marks A l) (hb : b ∉ marks A l)
    (e : lowerCut (marks A l) a = lowerCut (marks A l) b) :
    edgePair A m l a = edgePair A m l b := by
  rcases lt_trichotomy a b with hab | hab | hba
  · exact (cut_classification hm hl hn ht hab ha hb).mpr (Or.inl e)
  · rw [hab]
  · exact ((cut_classification hm hl hn ht hba hb ha).mpr (Or.inl e.symm)).symm

/-- The finite list covers exactly the pairs belonging to all regular
points on the supporting line, including both affine outer rays. -/
theorem mem_primitiveEdges_iff {A : Finset Line} {m l : Line} (hm : m ∈ A)
    (hl : l ∈ A) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) (hne : (marks A l).Nonempty)
    (E : Finset (Finset Line)) :
    E ∈ primitiveEdges A m l ↔ ∃ u : ℝ, u ∉ marks A l ∧ E = edgePair A m l u := by
  let T := marks A l
  constructor
  · intro he
    obtain ⟨I, hi, eq⟩ := Finset.mem_image.mp he
    exact ⟨witness T I, (witness_spec (Finset.mem_of_mem_erase hi)).1, eq.symm⟩
  · rintro ⟨u, hu, rfl⟩
    let I := lowerCut T u
    have hi : I ∈ cuts1D T := cut_mem hu
    by_cases htop : I = T
    · have emp := empty_mem T
      have hw := witness_spec emp
      have hne' : (∅ : Finset ℝ) ≠ T := by
        intro e
        obtain ⟨r, hr⟩ := hne
        change r ∈ T at hr
        rw [← e] at hr
        exact Finset.notMem_empty r hr
      refine Finset.mem_image.mpr ⟨∅, Finset.mem_erase.mpr ⟨hne', emp⟩, ?_⟩
      obtain ⟨r, hr⟩ := hne
      have hT : r ∈ lowerCut T u := by
        change r ∈ I
        rw [htop]
        exact hr
      have hru := (Finset.mem_filter.mp hT).2
      have hnr : ¬ r < witness T ∅ := by
        intro H
        have h : r ∈ lowerCut T (witness T ∅) := Finset.mem_filter.mpr ⟨hr,H⟩
        rw [← hw.2] at h
        exact Finset.notMem_empty r h
      have hwu : witness T ∅ < u := lt_of_le_of_lt (le_of_not_gt hnr) hru
      exact (cut_classification hm hl hn ht hwu hw.1 hu).mpr (.inr ⟨hw.2.symm, htop⟩)
    · have hw := witness_spec hi
      exact Finset.mem_image.mpr ⟨I, Finset.mem_erase.mpr ⟨htop,hi⟩,
        edgePair_eq_of_cut_eq hm hl hn ht hw.1 hu hw.2.symm⟩

theorem card_marks {A : Finset Line} {l : Line} (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) :
    (marks A l).card = (lineVerts A l).card := by
  have eq : (marks A l).image (linePt l) = lineVerts A l := by
    ext p
    simp only [marks, lineVerts, Finset.mem_image]
    constructor
    · rintro ⟨u, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨h, hh, (linePt_interParam hn (ht h hh)).symm⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨interParam l h, ⟨h, hh, rfl⟩, linePt_interParam hn (ht h hh)⟩
  rw [← eq, Finset.card_image_of_injective _ (linePt_inj hn)]

theorem edge_count_eq_vertex_count {A : Finset Line} {m l : Line} (hm : m ∈ A)
    (hl : l ∈ A) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) :
    (primitiveEdges A m l).card = (lineVerts A l).card :=
  (card_primitiveEdges hm hl hn ht).trans (card_marks hn ht)

end
end OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveLineEdges
