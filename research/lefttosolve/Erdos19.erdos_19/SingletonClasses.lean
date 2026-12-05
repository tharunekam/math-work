import TwoUniversalLines

open Finset

namespace Erdos19Packing

/-- In a high-rank linear uniform family, two intersecting singleton colors
can be absorbed by splitting a third color if there are at least n-1 other
colors. No condition on the sizes of those other classes is required. -/
theorem two_singletons_find_split {n r : ℕ} (K : Finset (Finset (Fin n)))
    (G : Finset (Finset (Finset (Fin n)))) (x y : Finset (Fin n))
    (hr : 3 ≤ r) (cutoff : 2 * ((r - 1) * (r - 1)) ≤ n)
    (uniform : ∀ A ∈ K, A.card = r)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hx : x ∈ K) (hy : y ∈ K) (xy : x ≠ y) (hit : (x ∩ y).Nonempty)
    (covered : ∀ g ∈ G, g ⊆ K) (fresh : ∀ g ∈ G, x ∉ g ∧ y ∉ g)
    (apart : ∀ g ∈ G, ∀ h ∈ G, g ≠ h → Disjoint g h) (classes : n < G.card + 2) :
    ∃ g ∈ G, ∀ C ∈ g, Disjoint x C ∨ Disjoint y C := by
  classical
  by_contra! blocked
  let W := K.filter (fun A => (x ∩ A).Nonempty ∧ (y ∩ A).Nonempty)
  have xx : x.Nonempty := card_pos.mp (by rw [uniform x hx]; omega)
  have yy : y.Nonempty := card_pos.mp (by rw [uniform y hy]; omega)
  have xW : x ∈ W := mem_filter.mpr ⟨hx, by simpa using xx, by simpa [inter_comm] using hit⟩
  have yW : y ∈ W := mem_filter.mpr ⟨hy, hit, by simpa using yy⟩
  let S := (W.erase x).erase y
  have chooseRep (g) (hg : g ∈ G) : ∃ C ∈ g, C ∈ S := by
    obtain ⟨C, hC, hCx, hCy⟩ := blocked g hg
    have member : C ∈ W := mem_filter.mpr ⟨covered g hg hC,
      not_disjoint_iff_nonempty_inter.mp hCx, not_disjoint_iff_nonempty_inter.mp hCy⟩
    have nx : C ≠ x := fun e => (fresh g hg).1 (e ▸ hC)
    have ny : C ≠ y := fun e => (fresh g hg).2 (e ▸ hC)
    exact ⟨C, hC, mem_erase.mpr ⟨ny, mem_erase.mpr ⟨nx, member⟩⟩⟩
  let f : G → S := fun g =>
    ⟨(chooseRep g.val g.property).choose, (chooseRep g.val g.property).choose_spec.2⟩
  have inj : Function.Injective f := by
    intro g h eqn
    apply Subtype.ext
    by_contra ne
    have same : (chooseRep g.val g.property).choose = (chooseRep h.val h.property).choose :=
      congrArg Subtype.val eqn
    have shared : (chooseRep g.val g.property).choose ∈ h.val := by
      rw [same]
      exact (chooseRep h.val h.property).choose_spec.1
    exact disjoint_left.mp (apart g.val g.property h.val h.property ne)
      (chooseRep g.val g.property).choose_spec.1 shared
  have cardG : G.card ≤ S.card := by simpa using Fintype.card_le_of_injective f inj
  have yStill : y ∈ W.erase x := mem_erase.mpr ⟨xy.symm, yW⟩
  have sCard : S.card = W.card - 1 - 1 := by
    change ((W.erase x).erase y).card = W.card - 1 - 1
    rw [card_erase_of_mem yStill, card_erase_of_mem xW]
  have two : 2 ≤ W.card := by
    have sub : ({x, y} : Finset (Finset (Fin n))) ⊆ W := by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨xW, yW⟩
    simpa only [card_pair xy] using card_le_card sub
  have big : n < W.card := by omega
  have sub : ({x, y} : Finset (Finset (Fin n))) ⊆ W := by
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨xW, yW⟩
  have h := at_most_one_universal W {x, y} hr cutoff big
    (fun A hA => uniform A (mem_filter.mp hA).1)
    (fun A hA B hB => linear A (mem_filter.mp hA).1 B (mem_filter.mp hB).1)
    sub (by
      intro A hA B hB _
      rcases mem_insert.mp hA with rfl | h
      · exact (mem_filter.mp hB).2.1
      · obtain rfl := mem_singleton.mp h
        exact (mem_filter.mp hB).2.2)
  rw [card_pair xy] at h
  omega

/-- Split one independent color class, putting x into one part and y into
the other. The two resulting classes cover the former class and both holes. -/
theorem split_class_for_singletons {α : Type*} [DecidableEq α]
    (compatible : α → α → Prop) [DecidableRel compatible]
    (sym : ∀ a b, compatible a b → compatible b a) (g : Finset α) (x y : α)
    (proper : ∀ a ∈ g, ∀ b ∈ g, a ≠ b → compatible a b)
    (splittable : ∀ a ∈ g, compatible x a ∨ compatible y a) :
    ∃ p q : Finset α, p ∪ q = insert x (insert y g) ∧
      (∀ a ∈ p, ∀ b ∈ p, a ≠ b → compatible a b) ∧
      (∀ a ∈ q, ∀ b ∈ q, a ≠ b → compatible a b) := by
  classical
  let p := g.filter (compatible x)
  let q := g.filter (fun a => ¬ compatible x a)
  have add {z : α} {f : Finset α} (sub : f ⊆ g) (can : ∀ a ∈ f, compatible z a) :
      ∀ a ∈ insert z f, ∀ b ∈ insert z f, a ≠ b → compatible a b := by
    intro a ha b hb ne
    by_cases az : a = z
    · subst a
      exact can b ((mem_insert.mp hb).resolve_left ne.symm)
    by_cases bz : b = z
    · subst b
      exact sym z a (can a ((mem_insert.mp ha).resolve_left az))
    exact proper a (sub ((mem_insert.mp ha).resolve_left az)) b
      (sub ((mem_insert.mp hb).resolve_left bz)) ne
  refine ⟨insert x p, insert y q, ?_, add (filter_subset _ _) (fun _ h => (mem_filter.mp h).2),
    add (filter_subset _ _) (fun a h => (splittable a (mem_filter.mp h).1).resolve_left
      (mem_filter.mp h).2)⟩
  ext a
  simp only [p, q, mem_filter, mem_union, mem_insert]
  tauto

end Erdos19Packing
