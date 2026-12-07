import W868Draft.JohnsonEightLocal

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

namespace W868.JohnsonEight
universe u
variable {V : Type u}

/-- An ordered triple of edge vectors is the boundary of an actual graph triangle. -/
def Triangle (G : SimpleGraph V) (A B C : V → Bool) : Prop :=
  ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
    A = edgePair x y ∧ B = edgePair y z ∧ C = edgePair x z

/-- Vertices of the pattern are the increasing quadruples of Fin n.
On each increasing quintuple, delete positions 0, 2, and 4. -/
def Realises (n : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ E : Fin n → Fin n → Fin n → Fin n → V → Bool,
    (∀ a b c d, a < b → b < c → c < d → EdgeVec G (E a b c d)) ∧
    ∀ a b c d e, a < b → b < c → c < d → d < e →
      Triangle G (E b c d e) (E a b d e) (E a b c d)

private theorem parity_triangle (G : SimpleGraph V) {A B C : V → Bool}
    (tri : Triangle G A B C) (w : V) : xor (xor (A w) (B w)) (C w) = false := by
  classical
  obtain ⟨x,y,z,_,_,_,rfl,rfl,rfl⟩ := tri
  simp only [edgePair, add]
  cases atom x w <;> cases atom y w <;> cases atom z w <;> decide

private theorem parity_eq {A B C : V → Bool}
    (h : ∀ x, xor (xor (A x) (B x)) (C x) = false) : add A B = C := by
  funext x
  have p := h x
  change xor (A x) (B x) = C x
  exact (show ∀ a b c : Bool, xor (xor a b) c = false → xor a b = c by decide) _ _ _ p

private theorem cancel_nine : ∀ b0123 b0124 b0134 b0135 b0145 b0156 b1234 b1235 b1245 b1256 b1345 b1356 b2345 b2356 b3456 : Bool,
  xor (xor b1234 b0134) b0123 = false →
  xor (xor b1235 b0135) b0123 = false →
  xor (xor b1245 b0145) b0124 = false →
  xor (xor b1345 b0145) b0134 = false →
  xor (xor b1356 b0156) b0135 = false →
  xor (xor b2345 b1245) b1234 = false →
  xor (xor b2356 b1256) b1235 = false →
  xor (xor b3456 b1356) b1345 = false →
  xor (xor b3456 b2356) b2345 = false →
  xor (xor b0124 b0156) b1256 = false := by decide


private theorem seven_forces {n : ℕ} (G : SimpleGraph V) (free : G.CliqueFree 4)
    (E : Fin n → Fin n → Fin n → Fin n → V → Bool)
    (edges : ∀ a b c d, a < b → b < c → c < d → EdgeVec G (E a b c d))
    (tri : ∀ a b c d e, a < b → b < c → c < d → d < e →
      Triangle G (E b c d e) (E a b d e) (E a b c d))
    (a b c d e f g : Fin n) (ab : a < b) (bc : b < c) (cd : c < d)
    (de : d < e) (ef : e < f) (fg : f < g) :
    add (add (E a b c e) (E a b e f)) (E a b f g) = fun _ => false := by
  have t (i j k l m : Fin n) (h₁ : i < j) (h₂ : j < k) (h₃ : k < l) (h₄ : l < m) :=
    parity_triangle G (tri i j k l m h₁ h₂ h₃ h₄)
  have pxy : add (E a b c e) (E a b e f) = E b c e f := by
    apply parity_eq
    intro w
    have h := t a b c e f ab bc (cd.trans de) ef w
    exact (show ∀ A B C : Bool, xor (xor C B) A = false → xor (xor A B) C = false by decide) _ _ _ h
  have pxz : add (E a b c e) (E a b f g) = E b c f g := by
    apply parity_eq
    intro w
    exact cancel_nine (E a b c d w) (E a b c e w) (E a b d e w) (E a b d f w) (E a b e f w) (E a b f g w) (E b c d e w) (E b c d f w) (E b c e f w) (E b c f g w) (E b d e f w) (E b d f g w) (E c d e f w) (E c d f g w) (E d e f g w)
      (t a b c d e (ab) (bc) (cd) (de) w)
      (t a b c d f (ab) (bc) (cd) ((de).trans ef) w)
      (t a b c e f (ab) (bc) ((cd).trans de) (ef) w)
      (t a b d e f (ab) ((bc).trans cd) (de) (ef) w)
      (t a b d f g (ab) ((bc).trans cd) ((de).trans ef) (fg) w)
      (t b c d e f (bc) (cd) (de) (ef) w)
      (t b c d f g (bc) (cd) ((de).trans ef) (fg) w)
      (t b d e f g ((bc).trans cd) (de) (ef) (fg) w)
      (t c d e f g (cd) (de) (ef) (fg) w)
  have pyz : add (E a b e f) (E a b f g) = E b e f g := by
    apply parity_eq
    intro w
    have h := t a b e f g ab (bc.trans (cd.trans de)) ef fg w
    exact (show ∀ A B C : Bool, xor (xor C B) A = false → xor (xor A B) C = false by decide) _ _ _ h
  apply star_collapse free
  · exact edges a b c e (ab) (bc) ((cd).trans de)
  · exact edges a b e f (ab) (((bc).trans cd).trans de) (ef)
  · exact edges a b f g (ab) ((((bc).trans cd).trans de).trans ef) (fg)
  · rw [pxy]; exact edges b c e f (bc) ((cd).trans de) (ef)
  · rw [pxz]; exact edges b c f g (bc) (((cd).trans de).trans ef) (fg)
  · rw [pyz]; exact edges b e f g (((bc).trans cd).trans de) (ef) (fg)

private theorem final_cancel : ∀ a b c d e f g h : Bool,
    xor (xor a b) c = false → xor (xor a d) e = false →
    xor (xor f c) b = false → xor (xor g e) d = false →
    xor (xor h g) f = false → h = false := by decide

theorem impossible_eight (G : SimpleGraph V) (free : G.CliqueFree 4) : ¬ Realises 8 G := by
  rintro ⟨E, edges,tri⟩
  have first := seven_forces G free E edges tri 0 1 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have second := seven_forces G free E edges tri 0 1 2 3 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r₁ := parity_triangle G (tri 0 1 4 5 6 (by decide) (by decide) (by decide) (by decide))
  have r₂ := parity_triangle G (tri 0 1 4 6 7 (by decide) (by decide) (by decide) (by decide))
  have r₃ := parity_triangle G (tri 1 4 5 6 7 (by decide) (by decide) (by decide) (by decide))
  obtain ⟨x,y,hxy,xy⟩ := edges 4 5 6 7 (by decide) (by decide) (by decide)
  have bad := final_cancel _ _ _ _ _ _ _ _ (congrFun first x) (congrFun second x) (r₁ x) (r₂ x) (r₃ x)
  rw [xy] at bad
  classical
  simp [edgePair, add, atom, hxy.ne] at bad

/-- The colour names label the missing vertex of the corresponding edge of K₃.
The list entries are the binary masks of the increasing quadruples. -/
private def sevenColour (a b c d : Fin 7) : Fin 3 :=
  let mask := 2 ^ a.val + 2 ^ b.val + 2 ^ c.val + 2 ^ d.val
  if [15,51,57,60,71,77,83,89,92,101,102,106,113].contains mask then 0
  else if [27,45,46,53,54,75,85,86,99,120].contains mask then 1
  else 2

private def opposite (i : Fin 3) : Fin 3 → Bool := fun w => decide (w ≠ i)

private theorem opposite_eq (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    opposite i = edgePair j k := by
  classical
  funext w
  have cover := (show ∀ w i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    w = i ∨ w = j ∨ w = k by decide) w i j k ij ik jk
  rcases cover with hi | hj | hk
  · subst w
    simp [opposite, edgePair, add, atom, ij, ik]
  · subst w
    simp [opposite, edgePair, add, atom, Ne.symm ij, jk]
  · subst w
    simp [opposite, edgePair, add, atom, Ne.symm ik, Ne.symm jk]

private theorem seven_rainbow : ∀ (a b c d e : Fin 7), a < b → b < c → c < d → d < e →
    sevenColour b c d e ≠ sevenColour a b d e ∧
    sevenColour b c d e ≠ sevenColour a b c d ∧
    sevenColour a b d e ≠ sevenColour a b c d := by decide

theorem realises_seven : Realises 7 (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨fun a b c d => opposite (sevenColour a b c d), ?_, ?_⟩
  · intro a b c d _ _ _
    let i := sevenColour a b c d
    obtain ⟨j,k,ij,ik,jk⟩ := (show ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k by decide) i
    exact ⟨j,k,jk,opposite_eq i j k ij ik jk⟩
  · intro a b c d e ab bc cd de
    let i := sevenColour b c d e
    let j := sevenColour a b d e
    let k := sevenColour a b c d
    obtain ⟨ij,ik,jk⟩ := seven_rainbow a b c d e ab bc cd de
    exact ⟨j,k,i,jk,ik.symm,ij.symm,opposite_eq i j k ij ik jk,
      opposite_eq j k i jk ij.symm ik.symm, opposite_eq k j i jk.symm ik.symm ij.symm⟩

private theorem restrict {m n : ℕ} {G : SimpleGraph V} (h : n ≤ m) (yes : Realises m G) :
    Realises n G := by
  obtain ⟨E, edges, tri⟩ := yes
  let f : Fin n → Fin m := Fin.castLE h
  refine ⟨fun a b c d => E (f a) (f b) (f c) (f d), ?_, ?_⟩
  · intro a b c d ab bc cd
    exact edges _ _ _ _ ab bc cd
  · intro a b c d e ab bc cd de
    exact tri _ _ _ _ _ ab bc cd de

/-- The even-role single-deletion triangle pattern has sharp threshold eight
when its target is an arbitrary K4-free graph. -/
theorem sharp (n : ℕ) :
    (∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧ Realises n G) ↔ n ≤ 7 := by
  constructor
  · rintro ⟨V,G,free,yes⟩
    by_contra h
    exact impossible_eight G free (restrict (by omega) yes)
  · intro h
    refine ⟨Fin 3, ⊤, ?_, restrict h realises_seven⟩
    exact SimpleGraph.cliqueFree_of_card_lt (by decide)

end W868.JohnsonEight
#print axioms W868.JohnsonEight.impossible_eight
#print axioms W868.JohnsonEight.realises_seven
#print axioms W868.JohnsonEight.sharp
