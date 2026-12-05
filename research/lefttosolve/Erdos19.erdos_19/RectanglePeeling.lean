import RectangleLists
import PeelPairs

open Finset

namespace W64.PairPalette

/-- Color an exceptional rectangle from an induced four-cycle. Every proper
subfamily must be peelable, and each of the four edges must have two colors
left after excluding the colors at all of its external neighbors. -/
theorem color_around_rectangle {E K : Type*} [DecidableEq E] [DecidableEq K]
    (P : Finset E) (L : E → Finset K) (R : E → E → Prop) [DecidableRel R]
    (symm : ∀ ⦃a b⦄, R a b → R b a) (irr : ∀ a, ¬ R a a) (fallback : K)
    (edge : Fin 4 → E) (inj : Function.Injective edge) (atP : ∀ i, edge i ∈ P)
    (ac : ¬ R (edge 0) (edge 2)) (bd : ¬ R (edge 1) (edge 3))
    (peel : ∀ S ⊆ P, S ≠ P → S.Nonempty → ∃ e ∈ S, (S.filter (R e)).card < (L e).card)
    (slack : ∀ i, ((P \ univ.image edge).filter (R (edge i))).card + 2 ≤ (L (edge i)).card) :
    ∃ g : E → K, (∀ e ∈ P, g e ∈ L e) ∧
      ∀ a ∈ P, ∀ b ∈ P, R a b → g a ≠ g b := by
  classical
  let C := univ.image edge
  let S := P \ C
  have onC (i : Fin 4) : edge i ∈ C := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  obtain ⟨g,listed,good⟩ := color_of_peeling S L R symm irr fallback (by
    intro T sub occupied
    have proper : T ≠ P := by
      intro eqn
      have inside : edge 0 ∈ T := by rw [eqn]; exact atP 0
      exact (mem_sdiff.mp (sub inside)).2 (onC 0)
    exact peel T (sub.trans sdiff_subset) proper occupied)
  let used (i : Fin 4) := (S.filter (R (edge i))).image g
  let avail (i : Fin 4) := L (edge i) \ used i
  have room (i : Fin 4) : 2 ≤ (avail i).card := by
    have cap : (used i).card ≤ (S.filter (R (edge i))).card := card_image_le
    have diff : (L (edge i)).card ≤ (avail i).card + (used i).card := card_le_card_sdiff_add_card
    have bound : (S.filter (R (edge i))).card + 2 ≤ (L (edge i)).card := slack i
    omega
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,bc,cd,da⟩ := color_rectangle_lists
    (avail 0) (avail 1) (avail 2) (avail 3) (room _) (room _) (room _) (room _)
  let q : Fin 4 → K := ![a,b,c,d]
  have free (i : Fin 4) : q i ∈ avail i := by fin_cases i <;> assumption
  have square (i j : Fin 4) (hit : R (edge i) (edge j)) : q i ≠ q j := by
    fin_cases i <;> fin_cases j <;> first
      | exact (irr _ hit).elim
      | exact (ac hit).elim
      | exact (ac (symm hit)).elim
      | exact (bd hit).elim
      | exact (bd (symm hit)).elim
      | exact ab | exact ab.symm | exact bc | exact bc.symm
      | exact cd | exact cd.symm | exact da | exact da.symm
  have choice (e : E) (he : e ∈ C) : ∃ i, edge i = e := by
    obtain ⟨i,_,eqn⟩ := mem_image.mp he
    exact ⟨i,eqn⟩
  let color (e : E) := if he : e ∈ C then q (choice e he).choose else g e
  have original (e : E) (he : e ∈ S) : color e = g e := dif_neg (mem_sdiff.mp he).2
  have own (i : Fin 4) : color (edge i) = q i := by
    rw [show color (edge i) = q (choice _ (onC i)).choose from dif_pos (onC i)]
    exact congrArg q (inj (choice _ (onC i)).choose_spec)
  have cases' (e : E) (he : e ∈ P) : (∃ i, edge i = e) ∨ e ∈ S := by
    by_cases h : e ∈ C
    · exact Or.inl (choice e h)
    · exact Or.inr (mem_sdiff.mpr ⟨he,h⟩)
  have boundary (i) (e) (he : e ∈ S) (hit : R (edge i) e) : q i ≠ g e := by
    intro eqn
    exact (mem_sdiff.mp (free i)).2 (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hit⟩,eqn.symm⟩)
  refine ⟨color, ?_, ?_⟩
  · intro e he
    rcases cases' e he with ⟨i,rfl⟩ | outside
    · rw [own]
      exact (mem_sdiff.mp (free i)).1
    · rw [original e outside]
      exact listed e outside
  · intro x hx y hy hit
    rcases cases' x hx with ⟨i,rfl⟩ | xs <;> rcases cases' y hy with ⟨j,rfl⟩ | ys
    · rw [own,own]
      exact square i j hit
    · rw [own,original y ys]
      exact boundary i y ys hit
    · rw [original x xs,own]
      exact (boundary j x xs (symm hit)).symm
    · rw [original x xs,original y ys]
      exact good x xs y ys hit

end W64.PairPalette
