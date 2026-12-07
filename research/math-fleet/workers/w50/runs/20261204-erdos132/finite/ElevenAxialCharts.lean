import TwelveAxialMetric
import TwelveTriangularTable
import SparseCircleRestriction

namespace Erdos132.ElevenAxialCharts
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.TwelveAxial (Coord level put put_distance)
open Erdos132.TwelveTriangular (Code palette)
abbrev Vertex := Fin 11
abbrev Hue := Fin 5

/-- The colour of an unordered edge, using the same packed upper triangle
as the finite deletion catalogues. -/
def hue {n : Nat} (word : Nat) (i j : Fin n) : Hue :=
  let a := min i.val j.val
  let b := max i.val j.val
  ⟨word / 5^(a*(2*n-a-1)/2+(b-a-1)) % 5, Nat.mod_lt _ (by decide)⟩

structure Configuration (n word : Nat) where
  point : Fin n → Plane
  value : Hue → ℝ
  injective : Function.Injective point
  edge : ∀ i j, i≠j → sqDist (point i) (point j)=value (hue word i j)

abbrev Realization (word : Nat) := Configuration 11 word

def Framed {n word : Nat} (r : Configuration n word) : Prop :=
  ∃ a b c : Fin n, ∃ L : ℝ, 0<L ∧
    sqDist (r.point a) (r.point b)=L ∧ sqDist (r.point a) (r.point c)=L ∧
    sqDist (r.point b) (r.point c)=L ∧
    ∀ h : Hue, ∃ k : Code, r.value h=L*(palette k : ℝ)

structure Model {n word : Nat} (r : Configuration n word) where
  a : Fin n
  b : Fin n
  c : Fin n
  L : ℝ
  positive : 0<L
  ab : sqDist (r.point a) (r.point b)=L
  ac : sqDist (r.point a) (r.point c)=L
  bc : sqDist (r.point b) (r.point c)=L

namespace Model
variable {n word : Nat} {r : Configuration n word}
noncomputable section

def start (r : Configuration n word) (a b c : Fin n)
    (data : a≠b ∧ a≠c ∧ b≠c ∧ hue word a c=hue word a b ∧ hue word b c=hue word a b) : Model r where
  a := a
  b := b
  c := c
  L := sqDist (r.point a) (r.point b)
  positive := Erdos132.PlanarGram.sqDist_pos (r.injective.ne data.1)
  ab := rfl
  ac := (r.edge a c data.2.1).trans ((congrArg r.value data.2.2.2.1).trans (r.edge a b data.1).symm)
  bc := (r.edge b c data.2.2.1).trans ((congrArg r.value data.2.2.2.2).trans (r.edge a b data.1).symm)

def image (m : Model r) (z : Coord) : Plane := put (r.point m.a) (r.point m.b) (r.point m.c) z
def Loc (m : Model r) (i : Fin n) (z : Coord) : Prop := r.point i=m.image z

theorem first (m : Model r) : m.Loc m.a (0,0) := by simp [Loc,image]
theorem second (m : Model r) : m.Loc m.b (1,0) := by simp [Loc,image]
theorem third (m : Model r) : m.Loc m.c (0,1) := by simp [Loc,image]

theorem measured (m : Model r) (p q : Coord) :
    sqDist (m.image p) (m.image q)=m.L*(level p q : ℝ) :=
  put_distance _ _ _ m.ab m.ac m.bc p q

private theorem ordinary {x y z : Plane} (e : sqDist x z=sqDist y z) : dist x z=dist y z :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp e

/-- Equal pairs of radii force the second common point of two circles.
All numerical inputs to the step concern vertex indices or lattice integers. -/
theorem reflect_at (m : Model r) {v a b w : Fin n} {av bv wv vv : Coord}
    (ha : m.Loc a av) (hb : m.Loc b bv) (hw : m.Loc w wv)
    (check : a≠b ∧ v≠w ∧ v≠a ∧ v≠b ∧ w≠a ∧ w≠b ∧
      hue word v a=hue word w a ∧ hue word v b=hue word w b ∧
      level vv av=level wv av ∧ level vv bv=level wv bv ∧ 0<level wv vv) :
    m.Loc v vv := by
  obtain ⟨ab,vw,va,vb,wa,wb,ca,cb,la,lb,positive⟩ := check
  have avalue := (r.edge v a va).trans ((congrArg r.value ca).trans (r.edge w a wa).symm)
  have bvalue := (r.edge v b vb).trans ((congrArg r.value cb).trans (r.edge w b wb).symm)
  have expectedA : sqDist (m.image vv) (r.point a)=sqDist (r.point w) (r.point a) := by
    rw [ha,hw,m.measured,m.measured,la]
  have expectedB : sqDist (m.image vv) (r.point b)=sqDist (r.point w) (r.point b) := by
    rw [hb,hw,m.measured,m.measured,lb]
  have separated : r.point w≠m.image vv := by
    have h : 0<sqDist (r.point w) (m.image vv) := by
      rw [hw,m.measured]
      exact mul_pos m.positive (by exact_mod_cast positive)
    intro eq
    rw [eq] at h
    simpa [sqDist] using h
  change r.point v=m.image vv
  by_contra wrong
  exact Erdos132.SparseCircleRestriction.no_three (r.point a) (r.point b)
    (r.point w) (m.image vv) (r.point v) (r.injective.ne ab) separated (r.injective.ne vw)
    wrong (ordinary expectedA) (ordinary avalue) (ordinary expectedB) (ordinary bvalue)

theorem seen_colour (m : Model r) {a b : Fin n} {av bv : Coord} {h : Hue} {k : Code}
    (ha : m.Loc a av) (hb : m.Loc b bv)
    (test : a≠b ∧ hue word a b=h ∧ level av bv=palette k) :
    r.value h=m.L*(palette k : ℝ) := by
  obtain ⟨ne,hue_eq,lv⟩ := test
  have e := r.edge a b ne
  rw [hue_eq,ha,hb,m.measured,lv] at e
  exact e.symm

theorem finish (m : Model r) (all : ∀ h : Hue, ∃ k : Code, r.value h=m.L*(palette k : ℝ)) :
    Framed r := ⟨m.a,m.b,m.c,m.L,m.positive,m.ab,m.ac,m.bc,all⟩

end
end Model
end Erdos132.ElevenAxialCharts

#print axioms Erdos132.ElevenAxialCharts.Model.reflect_at
#print axioms Erdos132.ElevenAxialCharts.Model.seen_colour
