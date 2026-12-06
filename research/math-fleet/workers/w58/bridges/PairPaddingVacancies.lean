import CanonicalPairPadding
import ReplacementVacancies

/-! The switched matching fills every square using a new axis. An old square
has exactly the edge pattern of its own rail. Thus rooted ordered empty faces
are in bijection with those in the four input graphs, in every dimension. -/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace MathFleet.W58.PairPaddingVacancies

open CanonicalPairPadding
open PairPadding (Rail partner)
open RowReplacement (flag parallel directions)
open ReplacementVacancies (emptyFlags card_emptyFlags)

variable {n : ℕ}

private def fresh (n : ℕ) (p : Bool) : Fin (n+2) :=
  if p then (0 : Fin (n+1)).succ else 0

private theorem view_flip_fresh (v : Cube (n+2)) (p : Bool) :
    view (flip v (fresh n p)) = ((view v).1, partner p (view v).2) := by
  cases p
  · exact view_flip_first v
  · exact view_flip_second v

private theorem adj_old (H : Rail → SimpleGraph (Cube n)) (v : Cube (n+2)) (i : Fin n) :
    (graph H parity).Adj v (flip v i.succ.succ) ↔
      (H (view v).2).Adj (view v).1 (flip (view v).1 i) := by
  change (PairPadding.Horizontal H (view v) (view (flip v i.succ.succ)) ∨
    PairPadding.Vertical parity (view v) (view (flip v i.succ.succ))) ↔ _
  rw [view_flip_old]
  constructor
  · rintro (h | h)
    · exact h.2
    · exact (PairPadding.partner_ne _ _ h.2.symm).elim
  · exact fun h => Or.inl ⟨rfl, h⟩

private theorem adj_fresh (H : Rail → SimpleGraph (Cube n)) (v : Cube (n+2)) (p : Bool) :
    (graph H parity).Adj v (flip v (fresh n p)) ↔ parity (view v).1 = p := by
  change (PairPadding.Horizontal H (view v) (view (flip v (fresh n p))) ∨
    PairPadding.Vertical parity (view v) (view (flip v (fresh n p)))) ↔ _
  rw [view_flip_fresh]
  constructor
  · rintro (h | h)
    · exact (PairPadding.partner_ne _ _ h.1.symm).elim
    · exact (PairPadding.phase_of_partner _ h.2).symm
  · intro h
    exact Or.inr ⟨rfl, by simp only [h]⟩

/-- All four parallel-constant edge patterns read back on pairs of old axes. -/
theorem flag_old (H : Rail → SimpleGraph (Cube n)) (v : Cube (n+2))
    (i j : Fin n) (a b : Bool) :
    flag (graph H parity) v i.succ.succ j.succ.succ a b ↔
      flag (H (view v).2) (view v).1 i j a b := by
  simp only [flag, parallel, adj_old, view_flip_old]

private theorem no_fresh_old (H : Rail → SimpleGraph (Cube n)) (v : Cube (n+2))
    (p : Bool) (i : Fin n) :
    ¬ flag (graph H parity) v (fresh n p) i.succ.succ false false := by
  rintro ⟨⟨h₀,h₁⟩,_⟩
  have h : parity (view v).1 ≠ p := fun e =>
    (by decide : false ≠ true) (h₀.mp ((adj_fresh H v p).mpr e))
  have hflip := parity_flip (view v).1 i
  have other : parity (flip (view v).1 i) = p :=
    (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c) _ _ _ hflip h
  apply (by decide : false ≠ true)
  apply h₁.mp
  apply (adj_fresh H (flip v i.succ.succ) p).mpr
  simpa only [view_flip_old] using other

private theorem no_distinct_fresh (H : Rail → SimpleGraph (Cube n)) (v : Cube (n+2))
    {p q : Bool} (hpq : p ≠ q) :
    ¬ flag (graph H parity) v (fresh n p) (fresh n q) false false := by
  intro h
  have ep : parity (view v).1 ≠ p := fun e =>
    (by decide : false ≠ true) (h.1.1.mp ((adj_fresh H v p).mpr e))
  have eq : parity (view v).1 = q :=
    (by decide : ∀ a b c : Bool, b ≠ c → a ≠ b → a = c) _ _ _ hpq ep
  exact (by decide : false ≠ true) (h.2.1.mp ((adj_fresh H v q).mpr eq))

private noncomputable def entry (G : SimpleGraph (Cube n)) (v : Cube n) (i j : Fin n) : ℕ :=
  if i ≠ j ∧ flag G v i j false false then 1 else 0

/-- Number of ordered vacant direction pairs at this vertex. -/
noncomputable def rootVacancies (G : SimpleGraph (Cube n)) (v : Cube n) : ℕ :=
  ∑ i, ∑ j, entry G v i j

private theorem entry_comm (G : SimpleGraph (Cube n)) (v : Cube n) (i j : Fin n) :
    entry G v i j = entry G v j i := by
  have h : (i ≠ j ∧ flag G v i j false false) ↔ (j ≠ i ∧ flag G v j i false false) :=
    ⟨fun ⟨d,u,w⟩ => ⟨d.symm,w,u⟩, fun ⟨d,u,w⟩ => ⟨d.symm,w,u⟩⟩
  simp only [entry, h]

private theorem entry_fresh (H : Rail → SimpleGraph (Cube n)) (v : Cube (n+2))
    (p : Bool) (j : Fin (n+2)) : entry (graph H parity) v (fresh n p) j = 0 := by
  have hf (q : Bool) : entry (graph H parity) v (fresh n p) (fresh n q) = 0 := by
    by_cases e : p = q
    · subst q
      simp [entry]
    · simp [entry, no_distinct_fresh H v e]
  refine Fin.cases (hf false) (fun j => ?_) j
  refine Fin.cases (hf true) (fun i => ?_) j
  simp [entry, no_fresh_old H v p i]

theorem rootVacancies_graph (H : Rail → SimpleGraph (Cube n)) (v : Cube (n+2)) :
    rootVacancies (graph H parity) v = rootVacancies (H (view v).2) (view v).1 := by
  let G := graph H parity
  have l₀ (j) : entry G v 0 j = 0 := entry_fresh H v false j
  have l₁ (j) : entry G v (0 : Fin (n+1)).succ j = 0 := entry_fresh H v true j
  have r₀ (i) : entry G v i 0 = 0 := (entry_comm G v i 0).trans (l₀ i)
  have r₁ (i) : entry G v i (0 : Fin (n+1)).succ = 0 :=
    (entry_comm G v i _).trans (l₁ i)
  have old (i j : Fin n) : entry G v i.succ.succ j.succ.succ =
      entry (H (view v).2) (view v).1 i j := by
    have hn : i.succ.succ ≠ j.succ.succ ↔ i ≠ j := by
      constructor
      · intro h e
        exact h (congrArg (fun z : Fin n => z.succ.succ) e)
      · intro h e
        apply h
        apply Fin.ext
        have he := congrArg Fin.val e
        change i.val + 1 + 1 = j.val + 1 + 1 at he
        omega
    simp only [entry, G, flag_old, hn]
  change (∑ i, ∑ j, entry G v i j) = _
  simp only [rootVacancies, Fin.sum_univ_succ, l₀, l₁, r₀, r₁, old,
    Finset.sum_const_zero, zero_add]

theorem emptyCount_eq_sum (G : SimpleGraph (Cube n)) :
    EmptySquare.emptyCount G = ∑ v, rootVacancies G v := by
  classical
  rw [← card_emptyFlags, Finset.card_eq_sum_ones]
  simp only [emptyFlags, directions, Finset.sum_filter, Finset.sum_product, rootVacancies]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j <;> simp [entry, h]

/-- Exact unnormalized rooted, ordered empty-square count for arbitrary input layers. -/
theorem emptyCount_graph (H : Rail → SimpleGraph (Cube n)) :
    EmptySquare.emptyCount (graph H parity) = ∑ y : Rail, EmptySquare.emptyCount (H y) := by
  rw [emptyCount_eq_sum]
  simp_rw [rootVacancies_graph]
  let f (w : Cube n × Rail) := rootVacancies (H w.2) w.1
  change (∑ v, f (rails n v)) = _
  rw [Equiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _ => (emptyCount_eq_sum (H y)).symm)

/-- Four identical layers dilute the normalized vacancy by the squared ratio of dimensions. -/
theorem graph_vacancy_repeat (hn : 0 < n) (H : SimpleGraph (Cube n)) :
    VacancyPrice.vacancy (graph (fun _ => H) parity) =
      ((n : ℝ) / ((n : ℝ) + 2))^2 * VacancyPrice.vacancy H := by
  have cardRail : Fintype.card Rail = 4 := by decide
  have hs : (∑ _y : Rail, EmptySquare.emptyCount H) = 4 * EmptySquare.emptyCount H := by
    simp [cardRail]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hplus : (n : ℝ) + 2 ≠ 0 := by positivity
  have hpow : (2 : ℝ)^n ≠ 0 := by positivity
  unfold VacancyPrice.vacancy
  rw [emptyCount_graph, hs, pow_add]
  push_cast
  field_simp [ne_of_gt hnR, hplus, hpow] <;> ring

#print axioms flag_old
#print axioms rootVacancies_graph
#print axioms emptyCount_graph
#print axioms graph_vacancy_repeat

end MathFleet.W58.PairPaddingVacancies
