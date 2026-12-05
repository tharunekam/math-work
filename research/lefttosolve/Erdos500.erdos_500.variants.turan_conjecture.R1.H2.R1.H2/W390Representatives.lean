import Mathlib.Tactic

/-! Independent uniform representatives of finite vertex classes. -/

namespace W390Representatives

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

abbrev Fiber (c : V → I) (i : I) := {x : V // c x = i}
abbrev Choice (c : V → I) := (i : I) → Fiber c i

def value {c : V → I} (r : Choice c) (i : I) : V := (r i).1

def selected {c : V → I} (r : Choice c) : Finset V := Finset.univ.image (value r)

omit [Fintype V] [DecidableEq I] in
theorem mem_selected {c : V → I} (r : Choice c) (x : V) :
    x ∈ selected r ↔ value r (c x) = x := by
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact congrArg (value r) (r i).property
  · intro hx
    exact Finset.mem_image.mpr ⟨c x, Finset.mem_univ _, hx⟩

/-- Allowed choices in one fiber when the sample must contain all of S. -/
noncomputable def allowed (c : V → I) (S : Finset V) (i : I) : Finset (Fiber c i) := by
  classical
  exact Finset.univ.filter (fun x => ∀ v ∈ S, c v = i → x.1 = v)

omit [Fintype I] in
theorem mem_allowed (c : V → I) (S : Finset V) (i : I) (x : Fiber c i) :
    x ∈ allowed c S i ↔ ∀ v ∈ S, c v = i → x.1 = v := by
  classical
  simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and]

noncomputable def containing (c : V → I) (S : Finset V) : Finset (Choice c) := by
  classical
  exact Finset.univ.filter (fun r => ∀ i, r i ∈ allowed c S i)

theorem containing_iff_coordinates (c : V → I) (S : Finset V) (r : Choice c) :
    r ∈ containing c S ↔ ∀ i, r i ∈ allowed c S i := by
  classical
  simp only [containing, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_containing (c : V → I) (S : Finset V) (r : Choice c) :
    r ∈ containing c S ↔ S ⊆ selected r := by
  rw [containing_iff_coordinates]
  constructor
  · intro hall v hv
    exact (mem_selected r v).mpr ((mem_allowed c S (c v) _).mp (hall (c v)) v hv rfl)
  · intro h i
    apply (mem_allowed c S i _).mpr
    intro v hv hvi
    subst i
    exact (mem_selected r _).mp (h hv)

/-- The coordinate restrictions multiply, with no independence assumption left to prove. -/
theorem card_containing (c : V → I) (S : Finset V) :
    (containing c S).card = ∏ i, (allowed c S i).card := by
  classical
  let equiv : ↥(containing c S) ≃ ((i : I) → ↥(allowed c S i)) :=
    { toFun := fun r i => ⟨r.1 i, ((containing_iff_coordinates c S _).mp r.2) i⟩
      invFun := fun p => ⟨fun i => (p i).1, (containing_iff_coordinates c S _).mpr (fun i => (p i).2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    (containing c S).card = Fintype.card ↥(containing c S) := (Fintype.card_coe _).symm
    _ = Fintype.card ((i : I) → ↥(allowed c S i)) := Fintype.card_congr equiv
    _ = _ := by simp only [Fintype.card_pi, Fintype.card_coe]

omit [Fintype I] in
private theorem allowed_one (c : V → I) (S : Finset V) (hc : Set.InjOn c (↑S : Set V))
    {i : I} (hi : i ∈ S.image c) : (allowed c S i).card = 1 := by
  classical
  obtain ⟨v, hv, hvi⟩ := Finset.mem_image.mp hi
  let x : Fiber c i := ⟨v, hvi⟩
  have eq : allowed c S i = {x} := by
    ext y
    rw [mem_allowed, Finset.mem_singleton]
    constructor
    · intro hy
      exact Subtype.ext (hy v hv hvi)
    · rintro rfl w hw hwi
      exact hc hv hw (hvi.trans hwi.symm)
  rw [eq, Finset.card_singleton]

omit [Fintype I] in
private theorem allowed_all (c : V → I) (S : Finset V) {i : I} (hi : i ∉ S.image c) :
    allowed c S i = Finset.univ := by
  classical
  ext x
  simp only [Finset.mem_univ, iff_true, mem_allowed]
  intro v hv hvi
  exact (hi (Finset.mem_image.mpr ⟨v, hv, hvi⟩)).elim

/-- A set using distinct labels fixes exactly one choice in each label it uses. -/
theorem card_containing_mul_fibers (c : V → I) (S : Finset V)
    (hc : Set.InjOn c (↑S : Set V)) :
    (containing c S).card * (∏ i ∈ S.image c, Fintype.card (Fiber c i)) = Fintype.card (Choice c) := by
  classical
  rw [card_containing, ← Finset.prod_ite_mem_eq (S.image c) (fun i => Fintype.card (Fiber c i)),
    ← Finset.prod_mul_distrib]
  change _ = Fintype.card ((i : I) → Fiber c i)
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S.image c
  · simp only [if_pos hi, allowed_one c S hc hi, one_mul]
  · simp only [if_neg hi, allowed_all c S hi, Finset.card_univ, mul_one]

/-- Two different prescribed vertices in one fiber cannot both be selected. -/
theorem card_containing_of_collision (c : V → I) (S : Finset V)
    (hc : ¬ Set.InjOn c (↑S : Set V)) : (containing c S).card = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  have sub := (mem_containing c S r).mp hr
  apply hc
  intro x hx y hy eq
  exact ((mem_selected r x).mp (sub hx)).symm.trans
    ((congrArg (value r) eq).trans ((mem_selected r y).mp (sub hy)))

theorem card_containing_bound (c : V → I) (S : Finset V) (hS : S.card = 4)
    (m : ℕ) (hmin : ∀ i, m ≤ Fintype.card (Fiber c i)) :
    (containing c S).card * m ^ 4 ≤ Fintype.card (Choice c) := by
  classical
  by_cases hc : Set.InjOn c (↑S : Set V)
  · have lower (A : Finset I) : m ^ A.card ≤ ∏ i ∈ A, Fintype.card (Fiber c i) := by
      induction A using Finset.induction_on with
      | empty => simp
      | @insert i A hmem ih =>
        rw [Finset.card_insert_of_notMem hmem, pow_succ, Finset.prod_insert hmem]
        exact (Nat.mul_le_mul ih (hmin i)).trans_eq (mul_comm _ _)
    have hfour := (Finset.card_image_of_injOn hc).trans hS
    have hle := lower (S.image c)
    rw [hfour] at hle
    exact (Nat.mul_le_mul_left _ hle).trans_eq (card_containing_mul_fibers c S hc)
  · rw [card_containing_of_collision c S hc, zero_mul]
    exact Nat.zero_le _

/-- Selections containing at least one forbidden member of the family. -/
noncomputable def badChoices (c : V → I) (B : Finset (Finset V)) : Finset (Choice c) := by
  classical
  exact B.biUnion (containing c)

theorem mem_badChoices (c : V → I) (B : Finset (Finset V)) (r : Choice c) :
    r ∈ badChoices c B ↔ ∃ S ∈ B, S ⊆ selected r := by
  classical
  simp only [badChoices, Finset.mem_biUnion, mem_containing]

/-- Failure probability is at most the number of forbidden four-sets divided by
the fourth power of the minimum class size, in denominator-free form. -/
theorem badChoices_bound (c : V → I) (B : Finset (Finset V))
    (hB : ∀ S ∈ B, S.card = 4) (m : ℕ) (hmin : ∀ i, m ≤ Fintype.card (Fiber c i)) :
    (badChoices c B).card * m ^ 4 ≤ B.card * Fintype.card (Choice c) := by
  classical
  have union_bound : (badChoices c B).card ≤ ∑ S ∈ B, (containing c S).card :=
    Finset.card_biUnion_le
  calc
    (badChoices c B).card * m ^ 4 ≤ (∑ S ∈ B, (containing c S).card) * m ^ 4 :=
      Nat.mul_le_mul_right _ union_bound
    _ = ∑ S ∈ B, (containing c S).card * m ^ 4 := by rw [Finset.sum_mul]
    _ ≤ ∑ _S ∈ B, Fintype.card (Choice c) :=
      Finset.sum_le_sum (fun S hS => card_containing_bound c S (hB S hS) m hmin)
    _ = _ := by simp

omit [DecidableEq V] in
theorem card_choice_pos (c : V → I) (hpos : ∀ i, 0 < Fintype.card (Fiber c i)) :
    0 < Fintype.card (Choice c) := by
  classical
  exact Fintype.card_pos_iff.mpr
    ⟨fun i => Classical.choice (Fintype.card_pos_iff.mp (hpos i))⟩

/-- Exact probability in an independent uniform draw from each nonempty block. -/
theorem containing_probability (c : V → I) (S : Finset V) (hc : Set.InjOn c (↑S : Set V))
    (hpos : ∀ i, 0 < Fintype.card (Fiber c i)) :
    ((containing c S).card : ℝ) / Fintype.card (Choice c) =
      1 / (∏ i ∈ S.image c, (Fintype.card (Fiber c i) : ℝ)) := by
  classical
  have total : 0 < (Fintype.card (Choice c) : ℝ) := by exact_mod_cast card_choice_pos c hpos
  have weighted : 0 < ∏ i ∈ S.image c, (Fintype.card (Fiber c i) : ℝ) := by
    apply Finset.prod_pos
    intro i _
    exact_mod_cast hpos i
  apply (div_eq_div_iff total.ne' weighted.ne').2
  rw [one_mul]
  exact_mod_cast card_containing_mul_fibers c S hc

theorem badChoices_probability_le (c : V → I) (B : Finset (Finset V))
    (hB : ∀ S ∈ B, S.card = 4) (m : ℕ) (hm : 0 < m)
    (hmin : ∀ i, m ≤ Fintype.card (Fiber c i)) :
    ((badChoices c B).card : ℝ) / Fintype.card (Choice c) ≤ (B.card : ℝ) / (m : ℝ)^4 := by
  have hpos : ∀ i, 0 < Fintype.card (Fiber c i) := fun i => lt_of_lt_of_le hm (hmin i)
  have total : 0 < (Fintype.card (Choice c) : ℝ) := by exact_mod_cast card_choice_pos c hpos
  have mpos : (0 : ℝ) < m := by exact_mod_cast hm
  apply (div_le_div_iff₀ total (pow_pos mpos 4)).2
  exact_mod_cast badChoices_bound c B hB m hmin

/-- Restriction to occupied labels drops empty fibers of an arbitrary map. -/
abbrev Active (c : V → I) := ↥(Finset.univ.image c)

def activeLabel (c : V → I) (v : V) : Active c :=
  ⟨c v, Finset.mem_image_of_mem c (Finset.mem_univ v)⟩

omit [Fintype I] [DecidableEq V] in
theorem active_fiber_pos (c : V → I) (i : Active c) :
    0 < Fintype.card (Fiber (activeLabel c) i) := by
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp i.property
  exact Fintype.card_pos_iff.mpr ⟨⟨v, Subtype.ext hv⟩⟩

end W390Representatives
