import SingletonClasses

open Finset

namespace Erdos19Packing

/-- A covering by proper color classes chooses a total coloring, even if
some classes overlap or are empty. -/
private theorem color_from_cover {n : ℕ} (K : Finset (Finset (Fin n)))
    (C : Fin n → Finset (Finset (Fin n)))
    (cover : ∀ A ∈ K, ∃ i, A ∈ C i)
    (proper : ∀ i, ∀ A ∈ C i, ∀ B ∈ C i, A ≠ B → Disjoint A B) :
    ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  let d (A : K) := (cover A.val A.property).choose
  have member (A : K) : A.val ∈ C (d A) := (cover A.val A.property).choose_spec
  refine ⟨d, ?_⟩
  intro A B ne meet eqn
  have mb : B.val ∈ C (d A) := by rw [eqn]; exact member B
  have dis := proper (d A) A.val (member A) B.val mb (fun h => ne (Subtype.ext h))
  exact not_disjoint_iff_nonempty_inter.mpr meet dis

/-- Any deletion coloring with a singleton color extends to an n-coloring.
The provisional value c x is irrelevant. Singleton means that y is the only
remaining line of color c y. -/
theorem extend_singleton_deletion_coloring {n r : ℕ}
    (K : Finset (Finset (Fin n))) (x y : Finset (Fin n)) (c : Finset (Fin n) → Fin n)
    (hr : 3 ≤ r) (cutoff : 2 * ((r - 1) * (r - 1)) ≤ n)
    (uniform : ∀ A ∈ K, A.card = r)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hx : x ∈ K) (hy : y ∈ K) (xy : x ≠ y)
    (old : ∀ A ∈ K, ∀ B ∈ K, A ≠ x → B ≠ x → A ≠ B → c A = c B → Disjoint A B)
    (singleton : ∀ A ∈ K, A ≠ x → c A = c y → A = y) :
    ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  let F (i : Fin n) := (K.erase x).filter fun A => c A = i
  have entry {i : Fin n} {A : Finset (Fin n)} (h : A ∈ F i) :
      A ∈ K ∧ A ≠ x ∧ c A = i :=
    ⟨mem_of_mem_erase (mem_filter.mp h).1, (mem_erase.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
  have indexed (i) : ∀ A ∈ F i, ∀ B ∈ F i, A ≠ B → Disjoint A B := by
    intro A hA B hB ne
    exact old A (entry hA).1 B (entry hB).1 (entry hA).2.1 (entry hB).2.1 ne
      ((entry hA).2.2.trans (entry hB).2.2.symm)
  have oldMem (A) (hA : A ∈ K) (ne : A ≠ x) : A ∈ F (c A) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨ne, hA⟩, rfl⟩
  by_cases dis : Disjoint x y
  · let C (i : Fin n) := if i = c y then {x,y} else F i
    apply color_from_cover K C
    · intro A hA
      by_cases ax : A = x
      · subst A
        exact ⟨c y, by simp [C]⟩
      by_cases same : c A = c y
      · have ay := singleton A hA ax same
        subst A
        exact ⟨c y, by simp [C]⟩
      exact ⟨c A, by simpa only [C, if_neg same] using oldMem A hA ax⟩
    · intro i
      by_cases same : i = c y
      · subst i
        intro A hA B hB ne
        simp only [C, if_pos rfl, mem_insert, mem_singleton] at hA hB
        rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
        · exact (ne rfl).elim
        · exact dis
        · exact dis.symm
        · exact (ne rfl).elim
      simpa only [C, if_neg same] using indexed i
  have meet := not_disjoint_iff_nonempty_inter.mp dis
  let J := (univ : Finset (Fin n)).erase (c y)
  have selectClass : ∃ j ∈ J, ∀ A ∈ F j, Disjoint x A ∨ Disjoint y A := by
    by_contra! failed
    let G := J.image F
    have occupied (j) (hj : j ∈ J) : (F j).Nonempty := by
      obtain ⟨A, hA, _, _⟩ := failed j hj
      exact ⟨A, hA⟩
    have inj : Set.InjOn F J := by
      intro i hi j _ eqn
      obtain ⟨A,hA⟩ := occupied i hi
      have hB : A ∈ F j := eqn ▸ hA
      exact (entry hA).2.2.symm.trans (entry hB).2.2
    have howMany : n < G.card + 2 := by
      have eqn : G.card = n - 1 := by
        change (J.image F).card = n - 1
        rw [card_image_of_injOn inj]
        change ((univ : Finset (Fin n)).erase (c y)).card = n - 1
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    have inc : ∀ g ∈ G, g ⊆ K := by
      intro g hg
      obtain ⟨i, _, rfl⟩ := mem_image.mp hg
      intro A hA
      exact (entry hA).1
    have excluded : ∀ g ∈ G, x ∉ g ∧ y ∉ g := by
      intro g hg
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
      exact ⟨fun h => (entry h).2.1 rfl, fun h => (mem_erase.mp hi).1 (entry h).2.2.symm⟩
    have different : ∀ g ∈ G, ∀ h ∈ G, g ≠ h → Disjoint g h := by
      intro g hg h hh ne
      obtain ⟨i, _, rfl⟩ := mem_image.mp hg
      obtain ⟨j, _, rfl⟩ := mem_image.mp hh
      exact disjoint_left.mpr (fun A a b => ne (congrArg F ((entry a).2.2.symm.trans (entry b).2.2)))
    obtain ⟨g, hg, good⟩ := two_singletons_find_split K G x y hr cutoff uniform linear hx hy xy meet
      inc excluded different howMany
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hg
    obtain ⟨A, hA, xn, yn⟩ := failed j hj
    exact (good A hA).elim xn yn
  obtain ⟨j, hj, split⟩ := selectClass
  have different : j ≠ c y := (mem_erase.mp hj).1
  obtain ⟨p, q, union, goodP, goodQ⟩ := split_class_for_singletons Disjoint
    (fun _ _ h => h.symm) (F j) x y (indexed j) split
  let C (i : Fin n) := if i = c y then p else if i = j then q else F i
  apply color_from_cover K C
  · intro A hA
    have coverSpecial (h : A ∈ insert x (insert y (F j))) : ∃ i, A ∈ C i := by
      rw [← union] at h
      rcases mem_union.mp h with hp | hq
      · exact ⟨c y, by simpa only [C, if_pos rfl] using hp⟩
      · exact ⟨j, by simpa only [C, if_neg different, if_pos rfl] using hq⟩
    by_cases ax : A = x
    · apply coverSpecial
      simp [ax]
    have orig := oldMem A hA ax
    by_cases same : c A = c y
    · apply coverSpecial
      simp [singleton A hA ax same]
    by_cases chosen : c A = j
    · apply coverSpecial
      exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (chosen ▸ orig))))
    exact ⟨c A, by simpa only [C, if_neg same, if_neg chosen] using orig⟩
  · intro i
    by_cases same : i = c y
    · simpa only [C, if_pos same] using goodP
    by_cases chosen : i = j
    · simpa only [C, if_neg same, if_pos chosen] using goodQ
    simpa only [C, if_neg same, if_neg chosen] using indexed i

end Erdos19Packing
