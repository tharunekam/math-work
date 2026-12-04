import GhostEdge

noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostDeletion

variable {R C : Type*}

def amount (w : R → C → ℝ) (x : C → ℝ) (s : Finset (Option R × C)) : ℝ :=
  ∑ e ∈ s, e.1.elim (x e.2) (fun r => w r e.2)

def enabled (S : Set C) (s : Finset (Option R × C)) : Prop :=
  ∀ c, (none,c) ∈ s → c ∈ S

def best (F : Set (Finset (Option R × C))) (w : R → C → ℝ) (x : C → ℝ)
    (s : Finset (Option R × C)) : Prop :=
  s ∈ F ∧ ∀ t ∈ F, amount w x s ≤ amount w x t

theorem ghostLe (w : R → C → ℝ) (x : C → ℝ) (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c)
    {s : Finset (Option R × C)} {c : C} (he : (none,c) ∈ s) : x c ≤ amount w x s := by
  classical
  have hn (e : Option R × C) : 0 ≤ e.1.elim (x e.2) (fun r => w r e.2) := by
    rcases e with ⟨o,c⟩
    cases o with
    | none => exact hx c
    | some r => exact hw r c
  exact Finset.single_le_sum (f := fun e : Option R × C => e.1.elim (x e.2) (fun r => w r e.2))
    (fun e _ => hn e) he

theorem cheapWhenBounded (w : R → C → ℝ) (x : C → ℝ) (hw : ∀ r c, 0 ≤ w r c)
    (hx : ∀ c, 0 ≤ x c) {B : ℝ} {s : Finset (Option R × C)} (hb : amount w x s ≤ B) :
    enabled {c | x c ≤ B} s :=
  fun _ he => (ghostLe w x hw hx he).trans hb

/-- The entire collection of optimal physical matchings is preserved by deleting
all expensive ghosts, provided one cheap feasible matching has cost at most B. -/
theorem deleteExpensive (F : Set (Finset (Option R × C))) (w : R → C → ℝ) (x : C → ℝ)
    (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c) (B : ℝ) (s : Finset (Option R × C))
    (hfeas : ∃ t ∈ F, amount w x t ≤ B) :
    best F w x s ↔ best (F ∩ {t | enabled {c | x c ≤ B} t}) w x s := by
  classical
  obtain ⟨base,hbase,hbound⟩ := hfeas
  have useBase := cheapWhenBounded w x hw hx hbound
  constructor
  · rintro ⟨hs,hop⟩
    exact ⟨⟨hs,cheapWhenBounded w x hw hx ((hop base hbase).trans hbound)⟩,
      fun t ht => hop t ht.1⟩
  · rintro ⟨hs,hop⟩
    have small := (hop base ⟨hbase,useBase⟩).trans hbound
    refine ⟨hs.1,fun t ht => ?_⟩
    by_cases h : enabled {c | x c ≤ B} t
    · exact hop t ⟨ht,h⟩
    · have hlarge : B < amount w x t :=
        lt_of_not_ge (fun h' => h (cheapWhenBounded w x hw hx h'))
      exact small.trans hlarge.le

theorem samePrice (S : Set C) (w : R → C → ℝ) (x y : C → ℝ)
    (hxy : ∀ c ∈ S, x c = y c) (s : Finset (Option R × C)) (hs : enabled S s) :
    amount w x s = amount w y s := by
  apply Finset.sum_congr rfl
  rintro ⟨o,c⟩ he
  cases o with
  | none => exact hxy c (hs c he)
  | some r => rfl

/-- An optimizer in a fixed cheap stratum depends only on its enabled costs. -/
theorem readStratum (F : Set (Finset (Option R × C))) (S : Set C)
    (w : R → C → ℝ) (x y : C → ℝ) (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c)
    (B : ℝ) (hS : {c | x c ≤ B} = S) (hxy : ∀ c ∈ S, x c = y c)
    (hfeas : ∃ t ∈ F, amount w x t ≤ B) (s : Finset (Option R × C)) :
    best F w x s ↔ best (F ∩ {t | enabled S t}) w y s := by
  rw [deleteExpensive F w x hw hx B s hfeas, hS]
  constructor
  · rintro ⟨hs,ho⟩
    refine ⟨hs,fun t ht => ?_⟩
    rw [← samePrice S w x y hxy s hs.2, ← samePrice S w x y hxy t ht.2]
    exact ho t ht
  · rintro ⟨hs,ho⟩
    refine ⟨hs,fun t ht => ?_⟩
    rw [samePrice S w x y hxy s hs.2, samePrice S w x y hxy t ht.2]
    exact ho t ht

def ghostColumns [Fintype C] (s : Finset (Option R × C)) : Finset C := by
  classical
  exact Finset.univ.filter fun c => (none,c) ∈ s

theorem ghostCountCutoff [Fintype C] (F : Set (Finset (Option R × C))) (w : R → C → ℝ)
    (x : C → ℝ) (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c) (B : ℝ)
    (hfeas : ∃ t ∈ F, amount w x t ≤ B) (s : Finset (Option R × C)) (hs : best F w x s) :
    (ghostColumns s).card ≤ (Finset.univ.filter fun c => x c ≤ B).card := by
  classical
  obtain ⟨t,ht,hb⟩ := hfeas
  have hen := cheapWhenBounded w x hw hx ((hs.2 t ht).trans hb)
  apply Finset.card_le_card
  intro c hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hen c (Finset.mem_filter.mp hc).2⟩

end WastlundGhostDeletion
