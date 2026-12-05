import OMAReductions.R_mo_364725_R2
import FiveFamilySelection

/-! Unit exchanges for the five index-five cores after an arbitrary increasing
embedding of their nine labels in a larger ordered vertex set. -/
namespace W112.EmbeddedFiveFamilies

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.FivePhysicalFamilies
open W112.SingleChamberExchange

variable {m k : ℕ}

def entry (r t : Finset (Fin m)) : ℤ := bd (fun s => if t = s then 1 else 0) r

private theorem shape {r t : Finset (Fin m)} (hn : entry r t ≠ 0) :
    ∃ u, u ∉ r ∧ t = insert u r := by
  classical
  by_contra! h
  apply hn
  unfold entry bd
  apply Finset.sum_eq_zero
  intro u hu
  simp [h u (Finset.mem_sdiff.mp hu).2]

theorem sgn_embedding (e : Fin k ↪o Fin m) (r : Finset (Fin k)) (v : Fin k) :
    sgn (r.map e.toEmbedding) (e v) = sgn r v := by
  have h : (r.map e.toEmbedding).filter (· < e v) = (r.filter (· < v)).map e.toEmbedding := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy, lt⟩ := Finset.mem_filter.mp hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, e.lt_iff_lt.mp lt⟩, rfl⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨hx, lt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, hx, rfl⟩, e.lt_iff_lt.mpr lt⟩
  simp only [sgn, h, Finset.card_map]

private theorem fresh_map (e : Fin k ↪o Fin m) {r : Finset (Fin k)} {v : Fin k} (hv : v ∉ r) :
    e v ∉ r.map e.toEmbedding := by
  intro h
  obtain ⟨u, hu, he⟩ := Finset.mem_map.mp h
  exact hv (e.injective he ▸ hu)

/-- The registered boundary coefficient is natural under increasing embeddings. -/
theorem entry_embedding (e : Fin k ↪o Fin m) (r t : Finset (Fin k)) :
    entry (r.map e.toEmbedding) (t.map e.toEmbedding) = entry r t := by
  by_cases hr : entry r t ≠ 0
  · obtain ⟨u, hu, rfl⟩ := shape hr
    rw [Finset.map_insert]
    change bd _ _ = bd _ _
    rw [bd_unit_insert _ (fresh_map e hu), bd_unit_insert _ hu, ← Finset.map_insert]
    exact sgn_embedding e _ _
  · have zero : entry (r.map e.toEmbedding) (t.map e.toEmbedding) = 0 := by
      by_contra hn
      obtain ⟨v, hv, he⟩ := shape hn
      have hm : v ∈ t.map e.toEmbedding := he ▸ Finset.mem_insert_self _ _
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hm
      have fresh : u ∉ r := fun h => hv (Finset.mem_map.mpr ⟨u, h, rfl⟩)
      have ht : t = insert u r := Finset.map_injective e.toEmbedding (he.trans (Finset.map_insert _ _ _).symm)
      apply hr
      subst t
      change bd _ _ ≠ 0
      rw [bd_unit_insert _ fresh]
      intro h
      have sq := sgn_square (insert u r) u
      rw [h] at sq
      norm_num at sq
    rw [zero, not_ne_iff.mp hr]

private theorem erase_of_outside {r t : Finset (Fin m)} {v : Fin m}
    (hv : v ∈ t) (fresh : v ∉ r) (nz : entry r t ≠ 0) : t.erase v = r := by
  obtain ⟨u, hu, rfl⟩ := shape nz
  have eq : v = u := (Finset.mem_insert.mp hv).resolve_right fresh
  subst u
  simp [fresh]

/-- A coface using an external vertex meets any family of distinct old ridges
in zero rows or in exactly one row with its actual orientation sign. -/
theorem outside_column {I : Type*} [DecidableEq I] (r : I ↪ Finset (Fin m))
    (t : Finset (Fin m)) (v : Fin m) (ht : v ∈ t) (fresh : ∀ i, v ∉ r i) :
    (∀ i, entry (r i) t = 0) ∨
      ∃ (i : I) (s : ℤ), (s = 1 ∨ s = -1) ∧
        ∀ j, entry (r j) t = if j = i then s else 0 := by
  classical
  by_cases existsHit : ∃ i, entry (r i) t ≠ 0
  · obtain ⟨i, hi⟩ := existsHit
    right
    refine ⟨i, entry (r i) t, ?_, ?_⟩
    · obtain ⟨u, hu, he⟩ := shape hi
      rw [he]
      change bd _ _ = 1 ∨ bd _ _ = -1
      rw [bd_unit_insert _ hu]
      have sq := sgn_square (insert u (r i)) u
      have z : (sgn (insert u (r i)) u - 1) * (sgn (insert u (r i)) u + 1) = 0 := by
        nlinarith only [sq]
      rcases mul_eq_zero.mp z with h | h <;> omega
    · intro j
      by_cases same : j = i
      · simp [same]
      · rw [if_neg same]
        by_contra hj
        exact same (r.injective ((erase_of_outside ht (fresh j) hj).symm.trans
          (erase_of_outside ht (fresh i) hi)))
  · exact Or.inl (fun i => by by_contra h; exact existsHit ⟨i, h⟩)

def embeddedColumn (e : Fin 9 ↪o Fin m) (p : Pattern) (t : Finset (Fin m)) : Index → ℤ :=
  fun i => entry ((rows p i).map e.toEmbedding) t

private theorem pull_face (e : Fin k ↪o Fin m) (t : Finset (Fin m))
    (inside : ∀ y ∈ t, ∃ x, e x = y) :
    ∃ s : Finset (Fin k), s.map e.toEmbedding = t := by
  classical
  refine ⟨Finset.univ.filter (fun x => e x ∈ t), ?_⟩
  ext y
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h
    exact (Finset.mem_filter.mp hx).2
  · intro hy
    obtain ⟨x, rfl⟩ := inside y hy
    exact Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩

private theorem column_map (e : Fin 9 ↪o Fin m) (p : Pattern) (s : Finset (Fin 9)) :
    embeddedColumn e p (s.map e.toEmbedding) = column p s := by
  funext i
  change entry _ _ = column p s i
  rw [entry_embedding]
  simp only [entry, column, eq_comm]

private theorem zero_replacement (B : Square) (j : Index) : (B.updateCol j 0).det = 0 := by
  simpa only [zero_smul, zero_mul] using
    (Matrix.det_updateCol_smul B j (0 : ℤ) (0 : Index → ℤ))

/-- Every actual additional chamber on an arbitrarily enlarged ground obeys
the five-or-unit replacement alternative for the embedded signed block. -/
theorem embedded_replacements (e : Fin 9 ↪o Fin m) (p : Pattern) (t : Finset (Fin m))
    (ht : t.card = 5) :
    (∀ j, (5 : ℤ) ∣ ((physical p).updateCol j (embeddedColumn e p t)).det) ∨
      ∃ j, ((physical p).updateCol j (embeddedColumn e p t)).det = 1 ∨
        ((physical p).updateCol j (embeddedColumn e p t)).det = -1 := by
  classical
  by_cases inside : ∀ y ∈ t, ∃ x, e x = y
  · obtain ⟨s, rfl⟩ := pull_face e t inside
    rw [column_map]
    exact all_physical_replacements p s (by simpa only [Finset.card_map] using ht)
  · push_neg at inside
    obtain ⟨v, hv, outside⟩ := inside
    let r : Index ↪ Finset (Fin m) := ⟨fun i => (rows p i).map e.toEmbedding,
      (Finset.map_injective e.toEmbedding).comp (distinct.1 p)⟩
    have fresh (i : Index) : v ∉ r i := by
      intro mem
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp mem
      exact outside x hx
    rcases outside_column r t v hv fresh with zero | ⟨i, s, sign, one⟩
    · have hz : embeddedColumn e p t = 0 := funext zero
      left
      intro j
      rw [hz, zero_replacement]
      exact dvd_zero _
    · have hs : embeddedColumn e p t = coordinate i s := funext one
      rw [hs]
      exact Or.inr (coordinate_column_unit p i s sign)

def embeddedRow (e : Fin 9 ↪o Fin m) (p : Pattern) (t : Finset (Fin m)) : Index → ℤ :=
  fun j => entry t ((chambers p j).map e.toEmbedding)

private theorem row_map (e : Fin 9 ↪o Fin m) (p : Pattern) (s : Finset (Fin 9)) :
    embeddedRow e p (s.map e.toEmbedding) = ridgeVector p s := by
  funext j
  change entry _ _ = ridgeVector p s j
  rw [entry_embedding]
  simp only [entry, ridgeVector, eq_comm]

theorem embedded_row_replacements (e : Fin 9 ↪o Fin m) (p : Pattern) (t : Finset (Fin m))
    (ht : t.card = 4) :
    (∀ j, (5 : ℤ) ∣ ((physical p).transpose.updateCol j (embeddedRow e p t)).det) ∨
      ∃ j, ((physical p).transpose.updateCol j (embeddedRow e p t)).det = 1 ∨
        ((physical p).transpose.updateCol j (embeddedRow e p t)).det = -1 := by
  classical
  by_cases inside : ∀ y ∈ t, ∃ x, e x = y
  · obtain ⟨s, rfl⟩ := pull_face e t inside
    rw [row_map]
    exact all_physical_row_replacements p s (by simpa only [Finset.card_map] using ht)
  · push_neg at inside
    obtain ⟨v, hv, outside⟩ := inside
    have hz : embeddedRow e p t = 0 := by
      funext j
      by_contra h
      have support := (bd_unit_support h).1
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp (support hv)
      exact outside x hx
    left
    intro j
    rw [hz, zero_replacement]
    exact dvd_zero _

/-- An independent choice of actual columns containing every physical column
in its integral span. This describes a basis of the matrix's own column image. -/
def OwnBasis {C : Type*} (A : Matrix Index C ℤ) (k : Index ↪ C) : Prop :=
  (A.submatrix id k).det ≠ 0 ∧ ∀ c, ∃ x, (A.submatrix id k).mulVec x = fun i => A i c

private theorem select_own_basis {C : Type*} (A : Matrix Index C ℤ)
    (k : Index ↪ C) (B : Square) (seed : A.submatrix id k = B)
    (five : B.det = 5 ∨ B.det = -5)
    (checks : ∀ c, (∀ j, (5 : ℤ) ∣ (B.updateCol j (fun i => A i c)).det) ∨
      ∃ j, (B.updateCol j (fun i => A i c)).det = 1 ∨
        (B.updateCol j (fun i => A i c)).det = -1) :
    ∃ u : Index ↪ C, OwnBasis A u := by
  classical
  have nz : B.det ≠ 0 := by omega
  by_cases spans : ∀ c, ∃ x, B.mulVec x = fun i => A i c
  · refine ⟨k, ?_⟩
    change (A.submatrix id k).det ≠ 0 ∧ _
    rw [seed]
    exact ⟨nz, spans⟩
  · push_neg at spans
    obtain ⟨c, out⟩ := spans
    rcases checks c with divides | ⟨j, pos | neg⟩
    · have yes := (cramer_image_iff B nz (fun i => A i c)).mpr (fun j => by
        rcases five with h | h
        · rw [h]
          exact divides j
        · rw [h]
          exact neg_dvd.mpr (divides j))
      obtain ⟨x, hx⟩ := yes
      exact (out x hx).elim
    all_goals
      have un : IsUnit ((A.submatrix id (Function.update (k : Index → C) j c)).det) := by
        rw [replacement_matrix, seed]
        first | rw [pos]; exact isUnit_one | rw [neg]; exact isUnit_one.neg
      let u : Index ↪ C := ⟨_, injective_of_selected_unit A _ un⟩
      refine ⟨u, un.ne_zero, ?_⟩
      intro d
      exact Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr un) (fun i => A i d)

/-- Every family containing the embedded columns has an integral basis of its
own image, regardless of its index in the ambient coordinate lattice. -/
theorem embedded_column_basis {C : Type*} (e : Fin 9 ↪o Fin m) (p : Pattern)
    (faces : C → Finset (Fin m)) (size : ∀ c, (faces c).card = 5) (k : Index ↪ C)
    (seed : ∀ j, faces (k j) = (chambers p j).map e.toEmbedding) :
    ∃ u, OwnBasis (fun i c => embeddedColumn e p (faces c) i) u := by
  refine select_own_basis _ k (physical p) ?_ (determinant_five p)
    (fun c => embedded_replacements e p (faces c) (size c))
  ext i j
  change embeddedColumn e p (faces (k j)) i = column p (chambers p j) i
  rw [seed, column_map]

/-- The same intrinsic-basis assertion for any enlarged family of actual rows. -/
theorem embedded_row_basis {C : Type*} (e : Fin 9 ↪o Fin m) (p : Pattern)
    (faces : C → Finset (Fin m)) (size : ∀ c, (faces c).card = 4) (k : Index ↪ C)
    (seed : ∀ j, faces (k j) = (rows p j).map e.toEmbedding) :
    ∃ u, OwnBasis (fun i c => embeddedRow e p (faces c) i) u := by
  refine select_own_basis _ k (physical p).transpose ?_
    (by simpa only [Matrix.det_transpose] using determinant_five p)
    (fun c => embedded_row_replacements e p (faces c) (size c))
  ext i j
  change embeddedRow e p (faces (k j)) i = column p (chambers p i) j
  rw [seed, row_map]
  rfl

end W112.EmbeddedFiveFamilies
