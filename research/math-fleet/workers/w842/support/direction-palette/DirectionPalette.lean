import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H1_R1

/-! A finite pair-labeling of the right anchor class gives an exact coloring of
the countably infinite complete graph. This specializes the finite marked-pattern
transfer of i-qedaudit. The palette decomposition generalizes the W253/W842
cyclic-marker construction, whose selective direction incidences follow Ranđelović. -/

namespace Erickson.AffinePalette

open Finset

abbrev Vertex (a : ℕ) (B : Type) := Option (Fin a ⊕ B)
abbrev Shade (a : ℕ) (B : Type) (r : ℕ) := Option ((Fin a × B) ⊕ Fin r)

variable {a r : ℕ} {B : Type}

/-- A cross edge receives its ordered pair; a right-hand edge receives its
optional direction. All remaining edges use the shared background. -/
def edge (mark : B → B → Option (Fin r)) : Vertex a B → Vertex a B → Shade a B r
  | some (.inl i), some (.inr j) => some (.inl (i,j))
  | some (.inr j), some (.inl i) => some (.inl (i,j))
  | some (.inr x), some (.inr y) => (mark x y).map Sum.inr
  | _, _ => none

theorem edge_sym (mark : B → B → Option (Fin r))
    (sym : ∀ x y, mark x y = mark y x) (u v : Vertex a B) :
    edge mark u v = edge mark v u := by
  rcases u with _|(i|x) <;> rcases v with _|(j|y) <;>
    first | rfl | exact congrArg (Option.map Sum.inr) (sym _ _)

variable [DecidableEq B]

def markersSeen (mark : B → B → Option (Fin r)) (T : Finset B) : Finset (Fin r) :=
  (((T ×ˢ T).filter fun xy => xy.1 ≠ xy.2).image fun xy => mark xy.1 xy.2).eraseNone

theorem mem_markersSeen (mark : B → B → Option (Fin r)) (T : Finset B) (h : Fin r) :
    h ∈ markersSeen mark T ↔ ∃ x∈T, ∃ y∈T, x ≠ y ∧ mark x y = some h := by
  simp only [markersSeen, mem_eraseNone, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨x,y,⟨⟨hx,hy⟩,ne⟩,eq⟩
    exact ⟨x,hx,y,hy,ne,eq⟩
  · rintro ⟨x,hx,y,hy,ne,eq⟩
    exact ⟨x,y,⟨⟨hx,hy⟩,ne⟩,eq⟩

/-- A forced collision in each direction makes all direction colors visible. -/
theorem full_of_collision {q : ℕ} (mark : B → B → Option (Fin r))
    (label : Fin r → B → Fin q)
    (hit : ∀ h x y, x ≠ y → label h x = label h y → mark x y = some h)
    (T : Finset B) (large : q < T.card) : markersSeen mark T = univ := by
  classical
  apply eq_univ_of_forall
  intro h
  have size : (univ : Finset (Fin q)).card < T.card := by simpa using large
  obtain ⟨x,hx,y,hy,ne,same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to size
    (fun z (_ : z∈T) => mem_univ (label h z))
  exact (mem_markersSeen mark T h).mpr ⟨x,hx,y,hy,ne,hit h x y ne same⟩

def pal (mark : B → B → Option (Fin r)) (U : Finset (Vertex a B)) : Finset (Shade a B r) :=
  insert (edge mark none none) (((U ×ˢ U).filter fun xy => xy.1 ≠ xy.2).image fun xy => edge mark xy.1 xy.2)

variable [Fintype B]

def leftPart (U : Finset (Vertex a B)) : Finset (Fin a) :=
  univ.filter fun i => some (.inl i) ∈ U

def rightPart (U : Finset (Vertex a B)) : Finset B :=
  univ.filter fun j => some (.inr j) ∈ U

theorem pal_eq (mark : B → B → Option (Fin r)) (U : Finset (Vertex a B)) :
    pal mark U = ((leftPart U ×ˢ rightPart U).disjSum (markersSeen mark (rightPart U))).insertNone := by
  classical
  let S := leftPart U
  let T := rightPart U
  let G := ((S ×ˢ T).disjSum (markersSeen mark T)).insertNone
  have left_mem (k : Shade a B r) : k∈pal mark U ↔
      k=none ∨ ∃ x∈U, ∃ y∈U, x≠y ∧ edge mark x y=k :=
    OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1.pal_mem (edge mark) (edge mark none none) k U
  ext k
  change k∈pal mark U ↔ k∈G
  rw [left_mem]
  constructor
  · rintro (rfl | ⟨x,hx,y,hy,xy,rfl⟩)
    · exact none_mem_insertNone
    · have cross (i : Fin a) (b : B)
          (ha : some (.inl i : Fin a ⊕ B)∈U) (hb : some (.inr b : Fin a ⊕ B)∈U) :
          some (Sum.inl (i,b))∈G := by simp [G,S,T,leftPart,rightPart,ha,hb]
      have inside (u b : B) (ha : some (.inr u : Fin a ⊕ B)∈U)
          (hb : some (.inr b : Fin a ⊕ B)∈U) (ne : u≠b) :
          (mark u b).map Sum.inr∈G := by
        cases hm : mark u b with
        | none => exact none_mem_insertNone
        | some h =>
          simp only [Option.map_some,G,some_mem_insertNone,inr_mem_disjSum,mem_markersSeen]
          exact ⟨u,by simpa [T,rightPart] using ha,b,by simpa [T,rightPart] using hb,ne,hm⟩
      rcases x with _|(a|a) <;> rcases y with _|(b|b) <;>
        first | exact none_mem_insertNone | exact cross _ _ hx hy | exact cross _ _ hy hx
              | exact inside _ _ hx hy (fun eq => xy (by rw [eq]))
  · intro hk
    rcases k with _|(⟨i,b⟩|h)
    · exact Or.inl rfl
    · obtain ⟨ha,hb⟩ : some (.inl i : Fin a ⊕ B)∈U ∧ some (.inr b : Fin a ⊕ B)∈U := by
        simpa only [G,some_mem_insertNone,inl_mem_disjSum,mem_product,S,T,leftPart,rightPart,
          mem_filter,mem_univ,true_and] using hk
      exact Or.inr ⟨_,ha,_,hb,by simp,rfl⟩
    · simp only [G,some_mem_insertNone,inr_mem_disjSum,mem_markersSeen,T,rightPart,
        mem_filter,mem_univ,true_and] at hk
      obtain ⟨x,hx,y,hy,xy,hm⟩ := hk
      exact Or.inr ⟨_,hx,_,hy,by simpa using xy,by simp [edge,hm]⟩


theorem palette_card (mark : B → B → Option (Fin r)) (U : Finset (Vertex a B)) :
    (pal mark U).card = 1 + (leftPart U).card * (rightPart U).card +
      (markersSeen mark (rightPart U)).card := by
  rw [pal_eq]
  simp only [card_insertNone, card_disjSum, card_product]
  omega

/-- For a symmetric right-hand marker coloring satisfying the saturation
bound, an arithmetic exclusion on x, y, z suffices for the original infinite
Erickson predicate. The full set of anchors realizes every one of the c colors. -/
theorem avoid_of_marker {b q c m : ℕ}
    (hb : Fintype.card B = b) (budget : a+b ≤ 2*c) (colors : c = 1+a*b+r)
    (mark : B → B → Option (Fin r)) (sym : ∀ x y, mark x y = mark y x)
    (full : markersSeen mark univ = univ)
    (sat : ∀ T : Finset B, q < T.card → markersSeen mark T = univ)
    (avoid : ∀ x y z : ℕ, x ≤ a → y ≤ b → z ≤ r → (q < y → z = r) → 1+x*y+z ≠ m) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  classical
  apply OMA.R_opg_exact_colorings_of_graphs_R2.avoid_iff_finite.mpr
  refine OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1.transfer (V := Fin a ⊕ B)
    (C := Shade a B r) ?_ ?_ (edge mark) (edge_sym mark sym) ?_
  · simpa only [Fintype.card_sum, Fintype.card_fin, hb] using budget
  · simp only [Shade, Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hb]
    omega
  change pal mark (univ : Finset (Vertex a B)) = univ ∧
    ∀ U : Finset (Vertex a B), none ∈ U → (pal mark U).card ≠ m
  constructor
  · rw [pal_eq]
    have hl : leftPart (univ : Finset (Vertex a B)) = univ := by simp [leftPart]
    have hr : rightPart (univ : Finset (Vertex a B)) = univ := by simp [rightPart]
    rw [hl, hr, full]
    ext v
    rcases v with _|(⟨i,j⟩|h) <;> simp
  · intro U _
    rw [palette_card]
    apply avoid
    · simpa using (leftPart U).card_le_univ
    · exact ((rightPart U).card_le_univ).trans hb.le
    · simpa using (markersSeen mark (rightPart U)).card_le_univ
    · intro large
      rw [sat _ large]
      simp


/-- Assign a right-hand edge its unique colliding direction, with the
background assigned when no direction collides. Values on loops are immaterial. -/
noncomputable def direction {q : ℕ} (label : Fin r → B → Fin q) (x y : B) : Option (Fin r) :=
  open Classical in
  if same : ∃ h, label h x = label h y then some same.choose else none

theorem direction_hit {q : ℕ} (label : Fin r → B → Fin q)
    (unique : ∀ x y, x ≠ y → ∀ h k, label h x = label h y → label k x = label k y → h = k)
    (h : Fin r) (x y : B) (ne : x ≠ y) (same : label h x = label h y) :
    direction label x y = some h := by
  classical
  have ex : ∃ k, label k x = label k y := ⟨h, same⟩
  simp only [direction, dif_pos ex, Option.some.injEq]
  exact unique x y ne ex.choose h ex.choose_spec same

theorem direction_symm {q : ℕ} (label : Fin r → B → Fin q)
    (unique : ∀ x y, x ≠ y → ∀ h k, label h x = label h y → label k x = label k y → h = k)
    (x y : B) : direction label x y = direction label y x := by
  classical
  by_cases samePoint : x = y
  · subst y
    rfl
  by_cases ex : ∃ h, label h x = label h y
  · obtain ⟨h, eq⟩ := ex
    rw [direction_hit label unique h x y samePoint eq,
        direction_hit label unique h y x samePoint.symm eq.symm]
  · have rev : ¬ ∃ h, label h y = label h x := fun ⟨h, eq⟩ => ex ⟨h, eq.symm⟩
    simp only [direction, dif_neg ex, dif_neg rev]

/-- The geometry only has to supply q-valued labels such that two distinct
right anchors collide in at most one direction. The budget follows from the
positive sizes of both anchor classes. -/
theorem avoid_of_labels {b q c m : ℕ} (hb : Fintype.card B = b) (ha : 0 < a)
    (room : q < b) (colors : c = 1+a*b+r) (label : Fin r → B → Fin q)
    (unique : ∀ x y, x ≠ y → ∀ h k, label h x = label h y → label k x = label k y → h = k)
    (avoid : ∀ x y z : ℕ, x ≤ a → y ≤ b → z ≤ r → (q < y → z = r) → 1+x*y+z ≠ m) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  have budget : a+b ≤ 2*c := by
    have leftBound := Nat.le_mul_of_pos_right a (show 0 < b by omega)
    have rightBound := Nat.le_mul_of_pos_left b ha
    omega
  have saturation := full_of_collision (direction label) label (direction_hit label unique)
  apply avoid_of_marker hb budget colors (direction label) (direction_symm label unique) _ saturation avoid
  apply saturation
  simpa only [Finset.card_univ, hb] using room

/-- The total-shade interface used by the finite prime-plane construction.
Its full palette and its saturation witnesses translate directly to the infinite
coloring, including subsets with zero or one right anchor. -/
theorem avoid_of_shade {b q c m : ℕ} (ha : 0 < a) (room : q < b)
    (colors : c = 1+a*b+r) (shade : Fin b → Fin b → Fin r)
    (sym : ∀ x y, shade x y = shade y x)
    (onto : ∀ h, ∃ x y, x ≠ y ∧ shade x y = h)
    (saturation : ∀ T : Finset (Fin b), q < T.card → ∀ h,
      ∃ x∈T, ∃ y∈T, x ≠ y ∧ shade x y = h)
    (avoid : ∀ x y z : ℕ, x ≤ a → y ≤ b → z ≤ r → (q < y → z = r) → 1+x*y+z ≠ m) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  classical
  let mark (x y : Fin b) := some (shade x y)
  have budget : a+b ≤ 2*c := by
    have leftBound := Nat.le_mul_of_pos_right a (show 0 < b by omega)
    have rightBound := Nat.le_mul_of_pos_left b ha
    omega
  apply avoid_of_marker (B := Fin b) (Fintype.card_fin b) budget colors mark
    (fun x y => congrArg some (sym x y)) _ _ avoid
  · apply eq_univ_of_forall
    intro h
    obtain ⟨x,y,ne,hit⟩ := onto h
    exact (mem_markersSeen mark univ h).mpr ⟨x,mem_univ _,y,mem_univ _,ne,congrArg some hit⟩
  · intro T large
    apply eq_univ_of_forall
    intro h
    obtain ⟨x,hx,y,hy,ne,hit⟩ := saturation T large h
    exact (mem_markersSeen mark T h).mpr ⟨x,hx,y,hy,ne,congrArg some hit⟩

end Erickson.AffinePalette
