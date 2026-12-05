import Mathlib

namespace GranvikReduced

/-- The middle coordinate is half the absolute middle coefficient of a binary form. -/
@[ext] structure Form (n : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  reduced : 2 * b ≤ a
  ordered : a ≤ c
  equation : a * c = n + b ^ 2

@[ext] structure Triple (n : ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  left : x ≤ y
  right : y ≤ z
  equation : n = x * y + y * z + z * x

def toForm {n : ℕ} (t : Triple n) : Form n where
  a := t.x + t.y
  b := t.x
  c := t.x + t.z
  reduced := by have := t.left; omega
  ordered := Nat.add_le_add_left t.right _
  equation := by
    calc
      (t.x+t.y)*(t.x+t.z) = (t.x*t.y+t.y*t.z+t.z*t.x)+t.x^2 := by ring
      _ = n+t.x^2 := congrArg (fun m => m+t.x^2) t.equation.symm

def toTriple {n : ℕ} (f : Form n) : Triple n where
  x := f.b
  y := f.a - f.b
  z := f.c - f.b
  left := by have := f.reduced; omega
  right := Nat.sub_le_sub_right f.ordered _
  equation := by
    let y := f.a - f.b
    let z := f.c - f.b
    have ha : f.b + y = f.a := by dsimp [y]; have := f.reduced; omega
    have hc : f.b + z = f.c := by dsimp [z]; have := f.reduced; have := f.ordered; omega
    have h := f.equation
    rw [← ha, ← hc] at h
    change n = f.b*y + y*z + z*f.b
    nlinarith

/-- Gauss reduction in nonnegative coordinates, before identifying middle-coefficient signs. -/
def equiv (n : ℕ) : Form n ≃ Triple n where
  toFun := toTriple
  invFun := toForm
  left_inv f := by
    apply Form.ext
    · change f.b + (f.a-f.b) = f.a
      have := f.reduced
      omega
    · rfl
    · change f.b + (f.c-f.b) = f.c
      have := f.reduced
      have := f.ordered
      omega
  right_inv t := by
    apply Triple.ext
    · rfl
    · change t.x + t.y - t.x = t.y
      omega
    · change t.x + t.z - t.x = t.z
      omega

theorem repeated_impossible {n u v : ℕ} (hn : n % 4 = 2)
    (he : n = u*u + 2*u*v) : False := by
  by_cases h : u % 2 = 0
  · obtain ⟨a,rfl⟩ : ∃ a, u = 2*a := ⟨u/2, by omega⟩
    have he' : n = 4*(a*a+a*v) := by rw [he]; ring
    omega
  · obtain ⟨a,rfl⟩ : ∃ a, u = 2*a+1 := ⟨u/2, by omega⟩
    have he' : n = 2*(2*a*a+2*a+2*a*v+v)+1 := by rw [he]; ring
    omega

theorem strict_of_two_mod_four {n : ℕ} (hn : n % 4 = 2) (t : Triple n) :
    t.x < t.y ∧ t.y < t.z := by
  constructor
  · apply lt_of_le_of_ne t.left
    intro h
    apply repeated_impossible hn (u := t.x) (v := t.z)
    calc
      n = t.x*t.y+t.y*t.z+t.z*t.x := t.equation
      _ = _ := by rw [← h]; ring
  · apply lt_of_le_of_ne t.right
    intro h
    apply repeated_impossible hn (u := t.y) (v := t.x)
    calc
      n = t.x*t.y+t.y*t.z+t.z*t.x := t.equation
      _ = _ := by rw [← h]; ring

/-- On this residue class, each positive middle coefficient is strictly interior. -/
theorem strict_reduced {n : ℕ} (hn : n % 4 = 2) (f : Form n) :
    2*f.b < f.a ∧ f.a < f.c := by
  obtain ⟨hl,hr⟩ := strict_of_two_mod_four hn (toTriple f)
  change f.b < f.a-f.b at hl
  change f.a-f.b < f.c-f.b at hr
  omega

private theorem ordered_positive {n u v w : ℕ} (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (he : n=u*v+v*w+w*u) : ∃ t : Triple n, 0<t.x := by
  have make (a b c : ℕ) (ha : 0<a) (hab : a≤b) (hbc : b≤c)
      (hs : u*v+v*w+w*u = a*b+b*c+c*a) : ∃ t : Triple n, 0<t.x :=
    ⟨⟨a,b,c,hab,hbc,he.trans hs⟩,ha⟩
  rcases le_total u v with huv|hvu
  · rcases le_total v w with hvw|hwv
    · exact make u v w hu huv hvw rfl
    · rcases le_total u w with huw|hwu
      · exact make u w v hu huw hwv (by ring)
      · exact make w u v hw hwu huv (by ring)
  · rcases le_total u w with huw|hwu
    · exact make v u w hv hvu huw (by ring)
    · rcases le_total v w with hvw|hwv
      · exact make v w u hv hvw hwu (by ring)
      · exact make w v u hw hwv hvu (by ring)

/-- The non-diagonal reduced forms detect exactly the positive representations. -/
theorem positive_form_iff (n : ℕ) :
    (∃ f : Form n, 0<f.b) ↔
      ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ n=x*y+y*z+z*x := by
  constructor
  · rintro ⟨f,hf⟩
    let t := toTriple f
    have hx : 0<t.x := hf
    exact ⟨t.x,t.y,t.z,hx,lt_of_lt_of_le hx t.left,
      lt_of_lt_of_le (lt_of_lt_of_le hx t.left) t.right,t.equation⟩
  · rintro ⟨u,v,w,hu,hv,hw,he⟩
    obtain ⟨t,ht⟩ := ordered_positive hu hv hw he
    exact ⟨toForm t,ht⟩

end GranvikReduced
