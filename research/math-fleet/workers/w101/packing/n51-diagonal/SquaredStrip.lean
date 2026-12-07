import Init

/-! A dissection of a 2s by s strip into squares gives an oblong square after
stretching. The multiplier can be odd. The two lengths arising from a source
square of side k are kg-1 and kg. -/

namespace W101SquaredStrip

structure Square where
  side : Nat
  x : Nat
  y : Nat

structure Rectangle where
  label : Nat
  x : Nat
  y : Nat
  w : Nat
  h : Nat

def Square.covers (p : Square) (i j : Nat) : Prop :=
  p.x ≤ i ∧ i < p.x + p.side ∧ p.y ≤ j ∧ j < p.y + p.side

def Rectangle.covers (p : Rectangle) (i j : Nat) : Prop :=
  p.x ≤ i ∧ i < p.x + p.w ∧ p.y ≤ j ∧ j < p.y + p.h

def piece (p : Square) (g : Nat) : Bool → Rectangle
  | false => ⟨p.side*g - 1, p.x*g, p.y*(g+g), p.side*g, p.side*g - 1⟩
  | true  => ⟨p.side*g, p.x*g, p.y*(g+g) + (p.side*g - 1), p.side*g, p.side*g + 1⟩

theorem dimensions (p : Square) (g : Nat) (hq : 2 ≤ p.side*g) (b : Bool) :
    let r := piece p g b
    r.label > 0 ∧ ((r.w = r.label ∧ r.h = r.label+1) ∨
                    (r.h = r.label ∧ r.w = r.label+1)) := by
  cases b with
  | false =>
    refine ⟨?_, Or.inr ⟨rfl, ?_⟩⟩
    · change 0 < p.side*g - 1
      omega
    · change p.side*g = (p.side*g - 1) + 1
      omega
  | true =>
    refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
    change 0 < p.side*g
    omega

theorem split_cover (p : Square) (g : Nat) (hg : 0 < g) (hq : 2 ≤ p.side*g)
    (i j : Nat) :
    p.covers (i/g) (j/(g+g)) ↔
      (piece p g false).covers i j ∨ (piece p g true).covers i j := by
  have hgg : 0 < g+g := by omega
  simp only [Square.covers, Rectangle.covers, piece,
    Nat.le_div_iff_mul_le hg, Nat.div_lt_iff_lt_mul hg,
    Nat.le_div_iff_mul_le hgg, Nat.div_lt_iff_lt_mul hgg,
    Nat.add_mul, Nat.mul_add]
  omega

private theorem exclusive (p : Square) (g i j : Nat) :
    ¬ ((piece p g false).covers i j ∧ (piece p g true).covers i j) := by
  simp only [Rectangle.covers, piece]
  omega

theorem unique_lift {T : Type} (tile : T → Square) (s g : Nat)
    (hg : 0 < g) (hp : ∀ t, 2 ≤ (tile t).side*g)
    (cover : ∀ i, i < s+s → ∀ j, j < s →
      ∃ t, (tile t).covers i j ∧ ∀ u, (tile u).covers i j → u = t) :
    ∀ i, i < (s+s)*g → ∀ j, j < (s+s)*g →
      ∃ t : T × Bool, (piece (tile t.1) g t.2).covers i j ∧
        ∀ u : T × Bool, (piece (tile u.1) g u.2).covers i j → u = t := by
  intro i hi j hj
  have hgg : 0 < g+g := by omega
  have hi' : i/g < s+s := (Nat.div_lt_iff_lt_mul hg).mpr hi
  have hj' : j/(g+g) < s := (Nat.div_lt_iff_lt_mul hgg).mpr (by
    simpa only [Nat.add_mul, Nat.mul_add] using hj)
  obtain ⟨t, ht, unique⟩ := cover _ hi' _ hj'
  have existsFlag : ∃ b, (piece (tile t) g b).covers i j ∧
      ∀ c, (piece (tile t) g c).covers i j → c = b := by
    rcases (split_cover (tile t) g hg (hp t) i j).mp ht with h | h
    · refine ⟨false, h, ?_⟩
      intro c hc
      cases c with
      | false => rfl
      | true => exact False.elim (exclusive (tile t) g i j ⟨h, hc⟩)
    · refine ⟨true, h, ?_⟩
      intro c hc
      cases c with
      | false => exact False.elim (exclusive (tile t) g i j ⟨hc, h⟩)
      | true => rfl
  obtain ⟨b, hb, ub⟩ := existsFlag
  refine ⟨(t,b), hb, ?_⟩
  rintro ⟨u,c⟩ hc
  have hu : (tile u).covers (i/g) (j/(g+g)) := by
    apply (split_cover (tile u) g hg (hp u) i j).mpr
    cases c with
    | false => exact Or.inl hc
    | true => exact Or.inr hc
  have eq : u = t := unique u hu
  subst u
  exact congrArg (fun v => (t,v)) (ub c hc)

theorem distinct_labels {T : Type} (tile : T → Square) (g : Nat) (hg : 2 ≤ g)
    (hp : ∀ t, 0 < (tile t).side)
    (hinj : ∀ u v, (tile u).side = (tile v).side → u = v)
    (u v : T) (b c : Bool)
    (h : (piece (tile u) g b).label = (piece (tile v) g c).label) :
    (u,b) = (v,c) := by
  have lower (x : T) : 2 ≤ (tile x).side*g := by
    have h' := Nat.mul_le_mul_right g (hp x)
    simp only [Nat.one_mul] at h'
    omega
  have apart (a d : T) (lt : (tile a).side < (tile d).side) :
      (tile a).side*g+2 ≤ (tile d).side*g := by
    have h' := Nat.mul_le_mul_right g lt
    simp only [Nat.succ_mul] at h'
    omega
  have eq : (tile u).side = (tile v).side := by
    by_cases e : (tile u).side = (tile v).side
    · exact e
    · have hlt : (tile u).side < (tile v).side ∨ (tile v).side < (tile u).side := by omega
      rcases hlt with a | a
      · have sep := apart u v a
        cases b <;> cases c <;> simp only [piece] at h <;> omega
      · have sep := apart v u a
        cases b <;> cases c <;> simp only [piece] at h <;> omega
  have uv := hinj u v eq
  subst v
  have pos := lower u
  cases b <;> cases c <;> simp only [piece] at h <;> first | rfl | omega

#print axioms dimensions
#print axioms split_cover
#print axioms unique_lift
#print axioms distinct_labels
end W101SquaredStrip
