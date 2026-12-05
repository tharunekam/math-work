import FleetHelpers.Tripartite
import FleetHelpers.BlowupCount
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-! Counting cyclic triples by the sizes of their three vertex classes. -/

namespace FleetHelpers.CyclicBlocks

variable {A B C : Type*}

abbrev Vertices (A B C : Type*) := A ⊕ (B ⊕ C)

/-- Put the three subsets into disjoint vertex classes. -/
def assemble : (Finset A × Finset B × Finset C) ↪ Finset (Vertices A B C) where
  toFun t := t.1.disjSum (t.2.1.disjSum t.2.2)
  inj' := by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
    obtain ⟨rfl, h'⟩ := Finset.disjSum_inj.mp h
    obtain ⟨rfl, rfl⟩ := Finset.disjSum_inj.mp h'
    rfl

/-- The three numbers of selected vertices. -/
def profile (e : Finset (Vertices A B C)) : ℕ × ℕ × ℕ :=
  (e.toLeft.card, e.toRight.toLeft.card, e.toRight.toRight.card)

variable [Fintype A] [Fintype B] [Fintype C]

/-- All subsets with one specified size for each of the three classes. -/
def layer (A B C : Type*) [Fintype A] [Fintype B] [Fintype C]
    (i j k : ℕ) : Finset (Finset (Vertices A B C)) :=
  (((Finset.univ : Finset A).powersetCard i) ×ˢ
    (((Finset.univ : Finset B).powersetCard j) ×ˢ ((Finset.univ : Finset C).powersetCard k))).map assemble

theorem layer_card (i j k : ℕ) :
    (layer A B C i j k).card =
      (Fintype.card A).choose i * ((Fintype.card B).choose j * (Fintype.card C).choose k) := by
  simp [layer]

theorem profile_of_mem {i j k : ℕ} {e : Finset (Vertices A B C)}
    (he : e ∈ layer A B C i j k) : profile e = (i,j,k) := by
  obtain ⟨⟨a,b,c⟩, ht, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨ha, hbc⟩ := Finset.mem_product.mp ht
  obtain ⟨hb,hc⟩ := Finset.mem_product.mp hbc
  change profile (a.disjSum (b.disjSum c)) = _
  simp only [profile, Finset.toLeft_disjSum, Finset.toRight_disjSum, Prod.mk.injEq]
  exact ⟨(Finset.mem_powersetCard.mp ha).2, (Finset.mem_powersetCard.mp hb).2,
    (Finset.mem_powersetCard.mp hc).2⟩

theorem layers_disjoint {i j k i' j' k' : ℕ} (h : (i,j,k) ≠ (i',j',k')) :
    Disjoint (layer A B C i j k) (layer A B C i' j' k') := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  exact h ((profile_of_mem he).symm.trans (profile_of_mem he'))

/-- The four size patterns of an accepted cyclic triple. -/
noncomputable def family (A B C : Type*) [Fintype A] [Fintype B] [Fintype C] :
    Finset (Finset (Vertices A B C)) := by
  classical
  exact layer A B C 1 1 1 ∪ layer A B C 2 1 0 ∪ layer A B C 0 2 1 ∪ layer A B C 1 0 2

theorem family_card :
    (family A B C).card =
      Fintype.card A * (Fintype.card B * Fintype.card C) +
      (Fintype.card A).choose 2 * Fintype.card B +
      (Fintype.card B).choose 2 * Fintype.card C +
      Fintype.card A * (Fintype.card C).choose 2 := by
  classical
  have h₁ : Disjoint (layer A B C 1 1 1) (layer A B C 2 1 0) := layers_disjoint (by decide)
  have h₂ : Disjoint (layer A B C 1 1 1 ∪ layer A B C 2 1 0) (layer A B C 0 2 1) := by
    apply Finset.disjoint_union_left.mpr
    exact ⟨layers_disjoint (by decide), layers_disjoint (by decide)⟩
  have h₃ : Disjoint (layer A B C 1 1 1 ∪ layer A B C 2 1 0 ∪ layer A B C 0 2 1) (layer A B C 1 0 2) := by
    apply Finset.disjoint_union_left.mpr
    exact ⟨Finset.disjoint_union_left.mpr ⟨layers_disjoint (by decide), layers_disjoint (by decide)⟩,
      layers_disjoint (by decide)⟩
  rw [family, Finset.card_union_of_disjoint h₃, Finset.card_union_of_disjoint h₂,
      Finset.card_union_of_disjoint h₁]
  simp [layer_card]

/-- The colour of a vertex is its summand. -/
def colour : Vertices A B C → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

private def allowed (p : ℕ × ℕ × ℕ) : Prop :=
  p = (1,1,1) ∨ p = (2,1,0) ∨ p = (0,2,1) ∨ p = (1,0,2)

private theorem allowed_of_mem {e : Finset (Vertices A B C)} (he : e ∈ family A B C) :
    allowed (profile e) := by
  classical
  simp only [family, Finset.mem_union] at he
  rcases he with ((h | h) | h) | h
  · exact Or.inl (profile_of_mem h)
  · exact Or.inr (Or.inl (profile_of_mem h))
  · exact Or.inr (Or.inr (Or.inl (profile_of_mem h)))
  · exact Or.inr (Or.inr (Or.inr (profile_of_mem h)))

omit [Fintype A] [Fintype B] [Fintype C] in
private theorem allowed_three {e : Finset (Vertices A B C)} (he : allowed (profile e)) :
    e.card = 3 := by
  have hsum : e.toLeft.card + (e.toRight.toLeft.card + e.toRight.toRight.card) = e.card := by
    rw [Finset.card_toLeft_add_card_toRight, Finset.card_toLeft_add_card_toRight]
  rcases he with h | h | h | h <;> simp only [profile, Prod.mk.injEq] at h <;> omega


private theorem left_empty {X Y : Type*} : (∅ : Finset (X ⊕ Y)).toLeft = ∅ := by ext; simp
private theorem right_empty {X Y : Type*} : (∅ : Finset (X ⊕ Y)).toRight = ∅ := by ext; simp
private theorem left_inl {X Y : Type*} (x : X) : ({Sum.inl x} : Finset (X ⊕ Y)).toLeft = {x} := by ext; simp
private theorem left_inr {X Y : Type*} (y : Y) : ({Sum.inr y} : Finset (X ⊕ Y)).toLeft = ∅ := by ext; simp
private theorem right_inl {X Y : Type*} (x : X) : ({Sum.inl x} : Finset (X ⊕ Y)).toRight = ∅ := by ext; simp
private theorem right_inr {X Y : Type*} (y : Y) : ({Sum.inr y} : Finset (X ⊕ Y)).toRight = {y} := by ext; simp

attribute [local simp] left_empty right_empty left_inl left_inr right_inl right_inr

omit [Fintype A] [Fintype B] [Fintype C] in
private theorem accepts_three [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (x y z : Vertices A B C) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : allowed (profile ({x,y,z} : Finset (Vertices A B C)))) :
    FleetHelpers.Tripartite.cyclicTriple (colour x) (colour y) (colour z) = true := by
  rcases x with x | (x | x) <;> rcases y with y | (y | y) <;> rcases z with z | (z | z)
  all_goals first | rfl | simp_all [allowed, profile, Finset.card_insert_of_notMem]

theorem family_subset_cyclic [DecidableEq A] [DecidableEq B] [DecidableEq C] :
    family A B C ⊆ FleetHelpers.Tripartite.cyclicEdges colour := by
  intro e he
  have h := allowed_of_mem he
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp (allowed_three h)
  exact (FleetHelpers.Tripartite.triple_mem_iff colour hxy hxz hyz).mpr
    (accepts_three x y z hxy hxz hyz h)

private theorem mem_layer_of_profile {i j k : ℕ} {e : Finset (Vertices A B C)}
    (h : profile e = (i,j,k)) : e ∈ layer A B C i j k := by
  simp only [profile, Prod.mk.injEq] at h
  apply Finset.mem_map.mpr
  refine ⟨(e.toLeft, e.toRight.toLeft, e.toRight.toRight), ?_, ?_⟩
  · exact Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h.1⟩, Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h.2.1⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h.2.2⟩⟩⟩
  · change e.toLeft.disjSum (e.toRight.toLeft.disjSum e.toRight.toRight) = e
    rw [Finset.toLeft_disjSum_toRight, Finset.toLeft_disjSum_toRight]

omit [Fintype A] [Fintype B] [Fintype C] in
private theorem profile_of_accepted [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (x y z : Vertices A B C) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : FleetHelpers.Tripartite.cyclicTriple (colour x) (colour y) (colour z) = true) :
    allowed (profile ({x,y,z} : Finset (Vertices A B C))) := by
  rcases x with x | (x | x) <;> rcases y with y | (y | y) <;> rcases z with z | (z | z)
  all_goals first | (change false = true at h; contradiction)
                  | simp_all [allowed, profile, Finset.card_insert_of_notMem]

/-- The four disjoint profiles exhaust all edges admitted by the colour rule. -/
theorem family_eq_cyclic [DecidableEq A] [DecidableEq B] [DecidableEq C] :
    family A B C = FleetHelpers.Tripartite.cyclicEdges colour := by
  apply Finset.Subset.antisymm family_subset_cyclic
  intro e he
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ :=
    Finset.card_eq_three.mp (FleetHelpers.Tripartite.cyclicEdges_uniform colour e he)
  have h := profile_of_accepted x y z hxy hxz hyz
    ((FleetHelpers.Tripartite.triple_mem_iff colour hxy hxz hyz).mp he)
  classical
  simp only [family, Finset.mem_union]
  rcases h with h | h | h | h
  · exact Or.inl (Or.inl (Or.inl (mem_layer_of_profile h)))
  · exact Or.inl (Or.inl (Or.inr (mem_layer_of_profile h)))
  · exact Or.inl (Or.inr (mem_layer_of_profile h))
  · exact Or.inr (mem_layer_of_profile h)

/-- The exact number of edges in Turán's cyclic construction for any class sizes. -/
theorem cyclicEdges_card [DecidableEq A] [DecidableEq B] [DecidableEq C] :
    (FleetHelpers.Tripartite.cyclicEdges (colour : Vertices A B C → Fin 3)).card =
      Fintype.card A * (Fintype.card B * Fintype.card C) +
      (Fintype.card A).choose 2 * Fintype.card B +
      (Fintype.card B).choose 2 * Fintype.card C +
      Fintype.card A * (Fintype.card C).choose 2 := by
  rw [← family_eq_cyclic, family_card]

/-- The class sizes can be arbitrary, including zero. -/
theorem finite_bound (a b c : ℕ) :
    a * (b * c) + a.choose 2 * b + b.choose 2 * c + a * c.choose 2 ≤
      Hypergraph.cliqueExtremalNumber (a+b+c) 3 4 := by
  let V := Vertices (Fin a) (Fin b) (Fin c)
  let e : V ≃ Fin (a+b+c) := Fintype.equivFinOfCardEq (by simp [V, Vertices, Nat.add_assoc])
  have bound := FleetHelpers.Blowup.card_le_extremal_of_equiv e
    (FleetHelpers.Tripartite.cyclicEdges colour)
    (FleetHelpers.Tripartite.cyclicEdges_uniform colour)
    (FleetHelpers.Tripartite.cyclicEdges_tetrahedron_free colour)
  have h := (Finset.card_le_card (family_subset_cyclic (A := Fin a) (B := Fin b) (C := Fin c))).trans bound
  simpa only [family_card, Fintype.card_fin] using h

/-- For equal classes of size (m), the rainbow triples and the three double-colour
types have a particularly simple total. -/
theorem equal_class_bound (m : ℕ) :
    m ^ 3 + 3 * m.choose 2 * m ≤ Hypergraph.cliqueExtremalNumber (3*m) 3 4 := by
  rw [show 3*m = m+m+m by omega]
  calc
    _ = m * (m * m) + m.choose 2 * m + m.choose 2 * m + m * m.choose 2 := by ring
    _ ≤ _ := finite_bound m m m

/-- The balanced construction gains a quadratic number of weighted edges over
the plain five-ninths inequality on multiples of three. -/
theorem equal_class_gain (m : ℕ) :
    5 * (3*m).choose 3 + 9*m^2 ≤ 9 * Hypergraph.cliqueExtremalNumber (3*m) 3 4 + 5*m := by
  cases m with
  | zero => simp
  | succ m =>
    let u := m + 1
    have n₁ : 3*u - 1 = 3*m+2 := by dsimp [u]; omega
    have n₂ : 3*u - 2 = 3*m+1 := by dsimp [u]; omega
    have h₁ : u.choose 2 * 2 = u * m := by
      simpa [u] using Nat.choose_succ_right_eq u 1
    have h₂ : (3*u).choose 2 * 2 = (3*u) * (3*m+2) := by
      simpa only [Nat.choose_one_right, n₁] using Nat.choose_succ_right_eq (3*u) 1
    have h₃ : (3*u).choose 3 * 3 = (3*u).choose 2 * (3*m+1) := by
      simpa only [n₂] using Nat.choose_succ_right_eq (3*u) 2
    have h₄ := congrArg (fun t : ℕ => t*u) h₁
    have h₅ := congrArg (fun t : ℕ => t*(3*m+1)) h₂
    have h := equal_class_bound u
    dsimp [u] at h₃ h₄ h₅ h ⊢
    nlinarith

theorem order_ten_lower_from_classes : 75 ≤ Hypergraph.cliqueExtremalNumber 10 3 4 := by
  exact finite_bound 4 3 3

end FleetHelpers.CyclicBlocks
