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

end Erickson.AffinePalette
