import DisjointTransversals
import TwoUniversalLines

open Finset

namespace Erdos19Packing

/-- Each two-member color class meeting three possible uncovered lines
contains a member meeting two of the three. Different classes provide
different members. -/
private theorem charge_pairs {α : Type*} [DecidableEq α] (G : Finset (Finset α))
    (P Q R : α → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (S : Finset α) (covered : ∀ g ∈ G, g ⊆ S)
    (small : ∀ g ∈ G, g.card ≤ 2)
    (apart : ∀ g ∈ G, ∀ h ∈ G, g ≠ h → Disjoint g h)
    (allP : ∀ g ∈ G, ∃ a ∈ g, P a) (allQ : ∀ g ∈ G, ∃ a ∈ g, Q a)
    (allR : ∀ g ∈ G, ∃ a ∈ g, R a) :
    G.card ≤ (S.filter fun a => P a ∧ Q a).card +
      (S.filter fun a => P a ∧ R a).card + (S.filter fun a => Q a ∧ R a).card := by
  classical
  let T := (S.filter fun a => P a ∧ Q a) ∪ (S.filter fun a => P a ∧ R a) ∪
    (S.filter fun a => Q a ∧ R a)
  have eligible (g) (hg : g ∈ G) : ∃ a ∈ g, a ∈ T := by
    obtain ⟨a, ha, pa⟩ := allP g hg
    obtain ⟨b, hb, qb⟩ := allQ g hg
    obtain ⟨c, hc, rc⟩ := allR g hg
    by_cases ab : a = b
    · subst b
      exact ⟨a, ha, mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨covered g hg ha, pa, qb⟩))⟩
    by_cases ac : a = c
    · subst c
      exact ⟨a, ha, mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨covered g hg ha, pa, rc⟩))⟩
    by_cases bc : b = c
    · subst c
      exact ⟨b, hb, mem_union_right _ (mem_filter.mpr ⟨covered g hg hb, qb, rc⟩)⟩
    have sub : ({a, b, c} : Finset α) ⊆ g := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨ha, hb, hc⟩
    have impossible := (card_le_card sub).trans (small g hg)
    have fresh : a ∉ ({b,c} : Finset α) := by simp [ab, ac]
    rw [card_insert_of_notMem fresh, card_pair bc] at impossible
    omega
  let f : G → T := fun g =>
    ⟨(eligible g.val g.property).choose, (eligible g.val g.property).choose_spec.2⟩
  have inj : Function.Injective f := by
    intro g h eqn
    apply Subtype.ext
    by_contra ne
    have same : (eligible g.val g.property).choose = (eligible h.val h.property).choose :=
      congrArg Subtype.val eqn
    have hg := (eligible g.val g.property).choose_spec.1
    have hh := (eligible h.val h.property).choose_spec.1
    have transferred : (eligible g.val g.property).choose ∈ h.val := by rw [same]; exact hh
    exact disjoint_left.mp (apart g.val g.property h.val h.property ne) hg transferred
  have cnt : G.card ≤ T.card := by simpa using Fintype.card_le_of_injective f inj
  exact cnt.trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

/-- For disjoint mobile blockers y,z and their common initial hole x,
a sufficiently large collection of untouched two-member classes contains an
absorption site for at least one of the three possible holes. -/
theorem three_hole_absorption {n r : ℕ} (K : Finset (Finset (Fin n)))
    (G : Finset (Finset (Finset (Fin n)))) (x y z : Finset (Fin n))
    (hr : 2 ≤ r) (uniform : ∀ A ∈ K, A.card = r)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) (xy : x ≠ y) (xz : x ≠ z)
    (hxy : (x ∩ y).Nonempty) (hxz : (x ∩ z).Nonempty) (dyz : Disjoint y z)
    (covered : ∀ g ∈ G, g ⊆ K) (small : ∀ g ∈ G, g.card ≤ 2)
    (apart : ∀ g ∈ G, ∀ h ∈ G, g ≠ h → Disjoint g h)
    (many : 2 * ((n - 1) / (r - 1) + (r - 1) * (r - 1)) + r * r < G.card) :
    ∃ g ∈ G, (∀ A ∈ g, Disjoint x A) ∨ (∀ A ∈ g, Disjoint y A) ∨
      (∀ A ∈ g, Disjoint z A) := by
  classical
  by_contra! blocked
  have hit (a : Finset (Fin n)) (g : Finset (Finset (Fin n)))
      (h : ∃ A ∈ g, ¬ Disjoint a A) : ∃ A ∈ g, (a ∩ A).Nonempty := by
    obtain ⟨A, hA, hhit⟩ := h
    exact ⟨A, hA, not_disjoint_iff_nonempty_inter.mp hhit⟩
  have count := charge_pairs G (fun A => (x ∩ A).Nonempty) (fun A => (y ∩ A).Nonempty)
    (fun A => (z ∩ A).Nonempty) K covered small apart
    (fun g hg => hit x g (blocked g hg).1)
    (fun g hg => hit y g (blocked g hg).2.1)
    (fun g hg => hit z g (blocked g hg).2.2)
  have budget (a b : Finset (Fin n)) (ha : a ∈ K) (hb : b ∈ K) (ne : a ≠ b)
      (meet : (a ∩ b).Nonempty) :
      (K.filter fun C => (a ∩ C).Nonempty ∧ (b ∩ C).Nonempty).card ≤
        (n - 1) / (r - 1) + (r - 1) * (r - 1) := by
    let W := K.filter fun C => (a ∩ C).Nonempty ∧ (b ∩ C).Nonempty
    have aNe : a.Nonempty := card_pos.mp (by rw [uniform a ha]; omega)
    have bNe : b.Nonempty := card_pos.mp (by rw [uniform b hb]; omega)
    have aw : a ∈ W := mem_filter.mpr ⟨ha, by simpa using aNe, by simpa [inter_comm] using meet⟩
    have bw : b ∈ W := mem_filter.mpr ⟨hb, meet, by simpa using bNe⟩
    obtain ⟨v,hv⟩ := meet
    have cap := common_neighborhood_budget W hr (fun C hC => (uniform C (mem_filter.mp hC).1).ge)
      (fun C hC D hD => linear C (mem_filter.mp hC).1 D (mem_filter.mp hD).1)
      aw bw ne (mem_inter.mp hv).1 (mem_inter.mp hv).2
      (fun C hC => (mem_filter.mp hC).2.1) (fun C hC => (mem_filter.mp hC).2.2)
    simpa only [uniform a ha, uniform b hb] using cap
  let D := K.filter fun C => (y ∩ C).Nonempty ∧ (z ∩ C).Nonempty
  have cross := two_disjoint_transversals D y z dyz
    (fun A hA B hB => linear A (mem_filter.mp hA).1 B (mem_filter.mp hB).1)
    (fun A hA => (mem_filter.mp hA).2.1) (fun A hA => (mem_filter.mp hA).2.2)
  rw [uniform y hy, uniform z hz] at cross
  have bxy := budget x y hx hy xy hxy
  have bxz := budget x z hx hz xz hxz
  dsimp only [D] at cross
  omega

end Erdos19Packing
