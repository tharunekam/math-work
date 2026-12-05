import W390Representatives

/-! Refining an arbitrary vertex coloring into occupied blocks of controlled size. -/

namespace W390Blocks

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- Disjoint monochromatic blocks, all of the same prescribed size. -/
def Valid (c : V → I) (s : ℕ) (P : Finset (Finset V)) : Prop :=
  (∀ b ∈ P, b.card = s ∧ ∃ i, ∀ x ∈ b, c x = i) ∧
  ∀ b ∈ P, ∀ d ∈ P, b ≠ d → Disjoint b d

def remainder (P : Finset (Finset V)) : Finset V :=
  Finset.univ \ P.biUnion id

theorem mem_remainder (P : Finset (Finset V)) (v : V) :
    v ∈ remainder P ↔ ∀ b ∈ P, v ∉ b := by
  simp [remainder]

omit [Fintype I] [DecidableEq V] [DecidableEq I] in
theorem exists_maximal (c : V → I) (s : ℕ) :
    ∃ P : Finset (Finset V), Valid c s P ∧ ∀ Q, Valid c s Q → Q.card ≤ P.card := by
  classical
  let fam := (Finset.univ : Finset (Finset (Finset V))).filter (Valid c s)
  have empty : Valid c s ∅ := by simp [Valid]
  have hne : fam.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, empty⟩⟩
  obtain ⟨P, hp, heq⟩ := Finset.exists_mem_eq_sup fam hne Finset.card
  refine ⟨P, (Finset.mem_filter.mp hp).2, ?_⟩
  intro Q hQ
  have hQmem : Q ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩
  have hbound := Finset.le_sup (f := Finset.card) hQmem
  omega

omit [Fintype I] in
/-- In a maximum family, fewer than s unassigned vertices have any one old color. -/
theorem remainder_color_lt (c : V → I) {s : ℕ} (hs : 0 < s) (P : Finset (Finset V))
    (hv : Valid c s P) (hm : ∀ Q, Valid c s Q → Q.card ≤ P.card) (i : I) :
    ((remainder P).filter (fun x => c x = i)).card < s := by
  classical
  by_contra! h
  obtain ⟨b, hb, hsize⟩ := Finset.exists_subset_card_eq h
  have hdisj : ∀ d ∈ P, Disjoint b d := by
    intro d hd
    apply Finset.disjoint_left.mpr
    intro x hx
    exact (mem_remainder P x).mp (Finset.mem_filter.mp (hb hx)).1 d hd
  have hnew : b ∉ P := by
    intro hbp
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (hsize.symm ▸ hs)
    exact Finset.disjoint_left.mp (hdisj b hbp) hx hx
  have larger : Valid c s (insert b P) := by
    constructor
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl | inP
      · exact ⟨hsize, i, fun x hx => (Finset.mem_filter.mp (hb hx)).2⟩
      · exact hv.1 d inP
    · intro d hd e he hde
      rcases Finset.mem_insert.mp hd with hdNew | hdOld
      · rcases Finset.mem_insert.mp he with heNew | heOld
        · exact (hde (hdNew.trans heNew.symm)).elim
        · simpa only [hdNew] using hdisj e heOld
      · rcases Finset.mem_insert.mp he with heNew | heOld
        · simpa only [heNew] using (hdisj d hdOld).symm
        · exact hv.2 d hdOld e heOld hde
  have impossible := hm _ larger
  rw [Finset.card_insert_of_notMem hnew] at impossible
  omega

theorem remainder_card_le (c : V → I) {s : ℕ} (hs : 0 < s) (P : Finset (Finset V))
    (hv : Valid c s P) (hm : ∀ Q, Valid c s Q → Q.card ≤ P.card) :
    (remainder P).card ≤ Fintype.card I * s := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := remainder P)
    (t := (Finset.univ : Finset I)) (f := c) (fun x _ => Finset.mem_univ (c x))
  calc
    (remainder P).card = _ := h
    _ ≤ ∑ _i : I, s := Finset.sum_le_sum (fun i _ => (remainder_color_lt c hs P hv hm i).le)
    _ = _ := by simp

/-- Every unassigned vertex is sent to a single distinguished block. -/
noncomputable def label (P : Finset (Finset V)) (fallback : ↥P) (v : V) : ↥P := by
  classical
  exact if h : ∃ b : ↥P, v ∈ b.val then Classical.choose h else fallback

omit [Fintype V] [Fintype I] [DecidableEq I] in
private theorem label_of_mem {c : V → I} {s : ℕ} {P : Finset (Finset V)}
    (hv : Valid c s P) (fallback b : ↥P) {x : V} (hx : x ∈ b.val) :
    label P fallback x = b := by
  classical
  have h : ∃ d : ↥P, x ∈ d.val := ⟨b, hx⟩
  rw [label, dif_pos h]
  apply Subtype.ext
  by_contra ne
  exact Finset.disjoint_left.mp (hv.2 _ (Classical.choose h).property b.val b.property ne)
    (Classical.choose_spec h) hx

omit [Fintype I] [DecidableEq I] in
theorem fiber_bounds {c : V → I} {s : ℕ} {P : Finset (Finset V)} (hv : Valid c s P)
    (fallback b : ↥P) :
    s ≤ Fintype.card (W390Representatives.Fiber (label P fallback) b) ∧
    Fintype.card (W390Representatives.Fiber (label P fallback) b) ≤ s + (remainder P).card := by
  classical
  let A := (Finset.univ : Finset V).filter (fun x => label P fallback x = b)
  have count : Fintype.card (W390Representatives.Fiber (label P fallback) b) = A.card := by
    simp [W390Representatives.Fiber, A, Fintype.card_subtype]
  have lower : b.val ⊆ A := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, label_of_mem hv fallback b hx⟩
  have upper : A ⊆ b.val ∪ remainder P := by
    intro x hx
    by_cases exc : x ∈ remainder P
    · exact Finset.mem_union_right _ exc
    · have occupied : ∃ d ∈ P, x ∈ d := by
        by_contra! h
        exact exc ((mem_remainder P x).mpr h)
      obtain ⟨d, hd, hxd⟩ := occupied
      have hdlabel := label_of_mem hv fallback (⟨d, hd⟩ : ↥P) hxd
      have hblabel := (Finset.mem_filter.mp hx).2
      have eq : d = b.val := congrArg Subtype.val (hdlabel.symm.trans hblabel)
      exact Finset.mem_union_left _ (eq ▸ hxd)
  have card := (hv.1 b.val b.property).1
  rw [count, ← card]
  exact ⟨Finset.card_le_card lower, (Finset.card_le_card upper).trans (Finset.card_union_le _ _)⟩

omit [Fintype I] [DecidableEq I] in
/-- Every vertex outside the bounded remainder still has its original color. -/
theorem original_color {c : V → I} {s : ℕ} {P : Finset (Finset V)} (hv : Valid c s P)
    (fallback : ↥P) :
    ∃ color : ↥P → I, ∀ x, x ∉ remainder P → color (label P fallback x) = c x := by
  classical
  choose color hcolor using fun b : ↥P => (hv.1 b.val b.property).2
  refine ⟨color, ?_⟩
  intro x hx
  have occupied : ∃ d ∈ P, x ∈ d := by
    by_contra! h
    exact hx ((mem_remainder P x).mpr h)
  obtain ⟨d, hd, hxd⟩ := occupied
  rw [label_of_mem hv fallback (⟨d, hd⟩ : ↥P) hxd]
  exact (hcolor _ x hxd).symm

/-- A uniformly positive lower bound on block size, bounded exceptional set, and a
matching upper bound on all occupied fibers. -/
theorem balanced_refinement (c : V → I) (s : ℕ) (hs : 0 < s)
    (hsparse : Fintype.card I * s < Fintype.card V) :
    ∃ (P : Finset (Finset V)) (f : V → ↥P) (color : ↥P → I) (E : Finset V),
      E.card ≤ Fintype.card I * s ∧ (∀ x, x ∉ E → color (f x) = c x) ∧
      ∀ b : ↥P, s ≤ Fintype.card (W390Representatives.Fiber f b) ∧
        Fintype.card (W390Representatives.Fiber f b) ≤ s + Fintype.card I * s := by
  classical
  obtain ⟨P, hv, hm⟩ := exists_maximal c s
  have hE := remainder_card_le c hs P hv hm
  have hne : P.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hE
    simp [remainder] at hE
    omega
  obtain ⟨b, hb⟩ := hne
  let fallback : ↥P := ⟨b,hb⟩
  obtain ⟨color, hc⟩ := original_color hv fallback
  refine ⟨P, label P fallback, color, remainder P, hE, hc, ?_⟩
  intro d
  obtain ⟨lo, hi⟩ := fiber_bounds hv fallback d
  exact ⟨lo, hi.trans (Nat.add_le_add_left hE _)⟩

end W390Blocks
