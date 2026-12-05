import W390Representatives

namespace W390Representatives

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

abbrev Cell (c : V → I) (i j k : I) := Fiber c i × Fiber c j × Fiber c k

def cellPopulation (c : V → I) (i j k : I) : ℕ :=
  Fintype.card (Fiber c i) * (Fintype.card (Fiber c j) * Fintype.card (Fiber c k))

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
private theorem different_vertices {c : V → I} {i j : I} (a : Fiber c i) (b : Fiber c j)
    (h : i ≠ j) : a.1 ≠ b.1 :=
  fun e => h (a.property.symm.trans ((congrArg c e).trans b.property))

theorem card_fix_three (c : V → I) (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : Fiber c i) (b : Fiber c j) (d : Fiber c k) :
    ((Finset.univ : Finset (Choice c)).filter (fun r => (r i, r j, r k) = (a, b, d))).card *
      cellPopulation c i j k = Fintype.card (Choice c) := by
  classical
  let S : Finset V := {a.1, b.1, d.1}
  have images : S.image c = {i, j, k} := by simp [S, a.property, b.property, d.property]
  have hcard : S.card = 3 := Finset.card_triple_eq_three_iff.mpr
    ⟨different_vertices a b hij, different_vertices a d hik, different_vertices b d hjk⟩
  have inj : Set.InjOn c (↑S : Set V) := by
    apply Finset.card_image_iff.mp
    rw [images, hcard]
    exact Finset.card_triple_eq_three_iff.mpr ⟨hij, hik, hjk⟩
  have eq : (Finset.univ.filter (fun r : Choice c => (r i, r j, r k) = (a, b, d))) =
      containing c S := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_containing, S,
      Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_selected, a.property, b.property,
      d.property]
    constructor
    · intro h
      exact ⟨congrArg (fun p : Cell c i j k => p.1.1) h,
        congrArg (fun p : Cell c i j k => p.2.1.1) h,
        congrArg (fun p : Cell c i j k => p.2.2.1) h⟩
    · rintro ⟨ha, hb, hd⟩
      exact Prod.ext (Subtype.ext ha) (Prod.ext (Subtype.ext hb) (Subtype.ext hd))
  rw [eq]
  simpa [images, cellPopulation, hij, hik, hjk] using card_containing_mul_fibers c S inj

/-- Three distinct coordinates of a uniformly chosen representative assignment
have the uniform distribution on the product of their three fibers. -/
theorem three_marginal (c : V → I) (hpos : ∀ l, 0 < Fintype.card (Fiber c l))
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (w : Cell c i j k → ℝ) :
    (∑ r : Choice c, w (r i, r j, r k)) / (Fintype.card (Choice c) : ℝ) =
      (∑ p : Cell c i j k, w p) / (cellPopulation c i j k : ℝ) := by
  classical
  let evaluation : Choice c → Cell c i j k := fun r => (r i, r j, r k)
  let level := fun p : Cell c i j k => (Finset.univ : Finset (Choice c)).filter (fun r => evaluation r = p)
  have count (p : Cell c i j k) : ((level p).card : ℝ) * (cellPopulation c i j k : ℝ) =
      (Fintype.card (Choice c) : ℝ) := by
    obtain ⟨a, b, d⟩ := p
    exact_mod_cast card_fix_three c i j k hij hik hjk a b d
  have sum_levels : (∑ r : Choice c, w (evaluation r)) =
      ∑ p : Cell c i j k, ((level p).card : ℝ) * w p := by
    calc
      (∑ r : Choice c, w (evaluation r)) =
          ∑ r : Choice c, ∑ p : Cell c i j k, if evaluation r = p then w p else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        simp
      _ = ∑ p : Cell c i j k, ∑ r : Choice c, if evaluation r = p then w p else 0 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← Finset.sum_filter]
        simp [level]
  have total : (0 : ℝ) < Fintype.card (Choice c) := by exact_mod_cast card_choice_pos c hpos
  have pop_nat : 0 < cellPopulation c i j k :=
    Nat.mul_pos (hpos i) (Nat.mul_pos (hpos j) (hpos k))
  have pop : (0 : ℝ) < cellPopulation c i j k := by exact_mod_cast pop_nat
  apply (div_eq_div_iff total.ne' pop.ne').2
  change (∑ r : Choice c, w (evaluation r)) * (cellPopulation c i j k : ℝ) = _
  rw [sum_levels, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  calc
    ((level p).card : ℝ) * w p * (cellPopulation c i j k : ℝ) =
        w p * (((level p).card : ℝ) * (cellPopulation c i j k : ℝ)) := by ring
    _ = _ := by rw [count]

abbrev LabelTriple (I : Type*) := I × I × I

def distinctLabels (p : LabelTriple I) : Prop :=
  p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

/-- Mean absolute discrepancy from the table in a single ordered cell. -/
noncomputable def cellDiscrepancy (c : V → I) (signal : V → V → V → ℝ)
    (table : I → I → I → ℝ) (p : LabelTriple I) : ℝ :=
  (∑ t : Cell c p.1 p.2.1 p.2.2, |signal t.1.1 t.2.1.1 t.2.2.1 - table p.1 p.2.1 p.2.2|) /
    (cellPopulation c p.1 p.2.1 p.2.2 : ℝ)

/-- Weighted discrepancy observed on the representative assignment. -/
noncomputable def sampleDiscrepancy {c : V → I} (D : Finset (LabelTriple I))
    (weight : LabelTriple I → ℝ) (signal : V → V → V → ℝ) (table : I → I → I → ℝ)
    (r : Choice c) : ℝ :=
  ∑ p ∈ D, weight p * |signal (value r p.1) (value r p.2.1) (value r p.2.2) -
    table p.1 p.2.1 p.2.2|

/-- Arbitrary cell weights commute with representative sampling. In particular
a cell-population weight counts the discrepancy on ordered vertex triples. -/
theorem weighted_discrepancy_mean (c : V → I) (hpos : ∀ i, 0 < Fintype.card (Fiber c i))
    (D : Finset (LabelTriple I)) (hD : ∀ p ∈ D, distinctLabels p)
    (weight : LabelTriple I → ℝ) (signal : V → V → V → ℝ) (table : I → I → I → ℝ) :
    (∑ r : Choice c, sampleDiscrepancy D weight signal table r) / (Fintype.card (Choice c) : ℝ) =
      ∑ p ∈ D, weight p * cellDiscrepancy c signal table p := by
  classical
  unfold sampleDiscrepancy
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  unfold cellDiscrepancy
  rw [← Finset.mul_sum, mul_div_assoc]
  obtain ⟨hij, hik, hjk⟩ := hD p hp
  apply congrArg (fun z => weight p * z)
  exact three_marginal c hpos p.1 p.2.1 p.2.2 hij hik hjk
    (fun t => |signal t.1.1 t.2.1.1 t.2.2.1 - table p.1 p.2.1 p.2.2|)

end W390Representatives
