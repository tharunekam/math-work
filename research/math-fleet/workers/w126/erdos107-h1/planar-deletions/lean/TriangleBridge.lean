import Lean

/-! Strictly positive triangle areas give a convex combination with all
three integer coefficients positive. This checks geometric interior
at the level of coordinates. -/

namespace W126Triangle
abbrev Point := Int × Int

def area (a b c : Point) : Int :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def inside (a b c x : Point) : Prop :=
  a ≠ x ∧ b ≠ x ∧ c ≠ x ∧ area a b c ≠ 0 ∧
  ∃ u v w : Int, 0 < u ∧ 0 < v ∧ 0 < w ∧
    (u+v+w)*x.1 = u*a.1+v*b.1+w*c.1 ∧
    (u+v+w)*x.2 = u*a.2+v*b.2+w*c.2

theorem insideOfAreas {a b c x : Point}
    (h₁ : 0 < area b c x) (h₂ : 0 < area c a x) (h₃ : 0 < area a b x) :
    inside a b c x := by
  have total : area a b c = area b c x + area c a x + area a b x := by
    simp only [area]; grind
  refine ⟨?_, ?_, ?_, by omega, area b c x, area c a x, area a b x,
    h₁, h₂, h₃, ?_, ?_⟩
  · intro h; subst x; simp [area] at h₃
  · intro h; subst x; simp [area] at h₁
  · intro h; subst x; simp [area] at h₂
  · simp only [area]; grind
  · simp only [area]; grind

abbrev Vertex := Fin 15
abbrev Points := Vertex → Point
abbrev Sign := Vertex → Vertex → Vertex → Bool

def orient (p : Points) (a b c : Vertex) : Bool := decide (0 < area (p a) (p b) (p c))

def HasInterior (p : Points) (xs : List Vertex) : Prop :=
  ∃ a ∈ xs, ∃ b ∈ xs, ∃ c ∈ xs, ∃ x ∈ xs, inside (p a) (p b) (p c) (p x)

def orientedInterior (g : Sign) (a b c x : Vertex) : Bool := g b c x && g c a x && g a b x

theorem orientedInside (p : Points) {xs : List Vertex} {a b c x : Vertex}
    (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs) (hx : x ∈ xs)
    (h : orientedInterior (orient p) a b c x = true) : HasInterior p xs := by
  simp only [orientedInterior, orient, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨a, ha, b, hb, c, hc, x, hx, insideOfAreas h.1.1 h.1.2 h.2⟩

/-- For increasing abscissae only the second or third point can be interior. -/
def detectsFour (g : Sign) : List Vertex → Bool
  | [a,b,c,d] =>
      orientedInterior g a c d b || orientedInterior g a d c b ||
      orientedInterior g a b d c || orientedInterior g a d b c
  | _ => false

theorem detectsFour_sound (p : Points) {ys xs : List Vertex}
    (sub : ys.Sublist xs) (h : detectsFour (orient p) ys = true) : HasInterior p xs := by
  cases ys with
  | nil => simp [detectsFour] at h
  | cons a t =>
    cases t with
    | nil => simp [detectsFour] at h
    | cons b t =>
      cases t with
      | nil => simp [detectsFour] at h
      | cons c t =>
        cases t with
        | nil => simp [detectsFour] at h
        | cons d t =>
          cases t with
          | nil =>
            have ha : a ∈ xs := sub.subset (by simp)
            have hb : b ∈ xs := sub.subset (by simp)
            have hc : c ∈ xs := sub.subset (by simp)
            have hd : d ∈ xs := sub.subset (by simp)
            simp only [detectsFour, Bool.or_eq_true] at h
            rcases h with ((q | q) | q) | q
            · exact orientedInside p ha hc hd hb q
            · exact orientedInside p ha hd hc hb q
            · exact orientedInside p ha hb hd hc q
            · exact orientedInside p ha hd hb hc q
          | cons e t => simp [detectsFour] at h

#print axioms detectsFour_sound
end W126Triangle
