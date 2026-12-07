import Mathlib

namespace FleetHelpers.HeavySquareDirections

theorem heavy_product {x y : ℝ} (hx : 1/2 < x) (hy : 1/2 < y) : 1/4 < x*y := by
  have hpos : 0 < x := by linarith
  calc
    (1/4 : ℝ) = (1/2)*(1/2) := by norm_num
    _ < x*(1/2) := mul_lt_mul_of_pos_right hx (by norm_num)
    _ < x*y := mul_lt_mul_of_pos_left hy hpos

theorem forbidden_square {a x y ga gb : ℝ} (ha : 1/2 < a) (hx : 1/2 < x)
    (hy : 1/2 < y) (hga : ga ≤ 1/4) (hgb : gb ≤ 1/4)
    (cover : x*y ≤ ga ∨ x*y ≤ gb ∨ a*x ≤ gb ∨ a*y ≤ gb) : False := by
  rcases cover with h | h | h | h
  · linarith [heavy_product hx hy]
  · linarith [heavy_product hx hy]
  · linarith [heavy_product ha hx]
  · linarith [heavy_product ha hy]

def HasTwo {α : Type*} (h : α → Prop) : Prop :=
  ∃ x y, h x ∧ h y ∧ x ≠ y

theorem exists_other {α : Type*} (h : α → Prop) (p : HasTwo h) (v : α) :
    ∃ w, h w ∧ v ≠ w := by
  obtain ⟨x,y,hx,hy,hxy⟩ := p
  by_cases he : v = x
  · exact ⟨y,hy,by simpa [he] using hxy⟩
  · exact ⟨x,hx,he⟩

theorem uniform_on_pair {A B : Type*} (edge : A → B → Prop) (marked heavyA : A → Prop)
    (heavyB : B → Prop) (owner : ∀ y, heavyB y → ∃ b, marked b ∧ edge b y)
    (capacity : ∀ b, marked b → ∀ x y, heavyB x → heavyB y → x ≠ y →
      edge b x → ¬ edge b y)
    (forbid : ∀ a b x y, heavyA a → heavyB x → heavyB y →
      edge a x → ¬ edge a y → edge b y → ¬ edge b x → False)
    {a x y} (ha : heavyA a) (hx : heavyB x) (hy : heavyB y) (hax : edge a x) :
    edge a y := by
  by_contra hay
  obtain ⟨b,hb,hby⟩ := owner y hy
  have hxy : x ≠ y := by
    intro he
    exact hay (he ▸ hax)
  have hbx : ¬ edge b x := fun h => capacity b hb x y hx hy hxy h hby
  exact forbid a b x y ha hx hy hax hay hby hbx

theorem marked_receives {A B : Type*} (edge : A → B → Prop) (marked heavyA : A → Prop)
    (heavyB : B → Prop) (two : HasTwo heavyB)
    (capacity : ∀ b, marked b → ∀ x y, heavyB x → heavyB y → x ≠ y →
      edge b x → ¬ edge b y)
    (uniform : ∀ a x y, heavyA a → heavyB x → heavyB y → edge a x → edge a y)
    {a x} (ma : marked a) (ha : heavyA a) (hx : heavyB x) : ¬ edge a x := by
  intro h
  obtain ⟨y,hy,hxy⟩ := exists_other heavyB two x
  exact capacity a ma x y hx hy hxy h (uniform a x y ha hx hy h)

theorem cannot_both {A B : Type*} (edge : A → B → Prop) (mA hA : A → Prop)
    (mB hB : B → Prop) (ownA : HasTwo hA → ∃ a, mA a ∧ hA a)
    (ownB : HasTwo hB → ∃ b, mB b ∧ hB b)
    (toA : HasTwo hB → ∀ a b, mA a → hA a → hB b → ¬ edge a b)
    (toB : HasTwo hA → ∀ a b, mB b → hB b → hA a → edge a b) :
    ¬ (HasTwo hA ∧ HasTwo hB) := by
  rintro ⟨pa,pb⟩
  obtain ⟨a,ma,ha⟩ := ownA pa
  obtain ⟨b,mb,hb⟩ := ownB pb
  exact toA pb a b ma ha hb (toB pa a b mb hb ha)

end FleetHelpers.HeavySquareDirections
