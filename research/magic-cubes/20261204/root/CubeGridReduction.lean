import Std

/-! A reversible coordinate change and exact six-root constructions.
    Auxiliary mathematics only: none of these theorems asserts that a
    globally distinct nine-cube square exists. No Mathlib facts are needed. -/
namespace CubeGridResearch

structure Grid where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat
  i : Nat
deriving DecidableEq, Repr

def Grid.cells (m : Grid) := [m.a,m.b,m.c,m.d,m.e,m.f,m.g,m.h,m.i]
def Grid.cubes (m : Grid) : Grid :=
  ⟨m.a^3,m.b^3,m.c^3,m.d^3,m.e^3,m.f^3,m.g^3,m.h^3,m.i^3⟩
def Grid.positive (m : Grid) : Prop := ∀ n ∈ m.cells, 0 < n
def Grid.distinct (m : Grid) : Prop := m.cells.Nodup
def Grid.additive (m : Grid) : Prop :=
  m.e+m.a=m.d+m.b ∧ m.f+m.a=m.d+m.c ∧
  m.h+m.a=m.g+m.b ∧ m.i+m.a=m.g+m.c
def Grid.semiMagic (m : Grid) : Prop := ∃ t : Nat,
  m.a+m.b+m.c=t ∧ m.d+m.e+m.f=t ∧ m.g+m.h+m.i=t ∧
  m.a+m.d+m.g=t ∧ m.b+m.e+m.h=t ∧ m.c+m.f+m.i=t

/-- Reindex by (i+j,i+2j) modulo three. -/
def Grid.toSemi (m : Grid) : Grid := ⟨m.a,m.f,m.h,m.e,m.g,m.c,m.i,m.b,m.d⟩
def Grid.fromSemi (m : Grid) : Grid := ⟨m.a,m.h,m.f,m.i,m.d,m.b,m.e,m.c,m.g⟩

theorem from_to (m : Grid) : m.toSemi.fromSemi=m := rfl
theorem to_from (m : Grid) : m.fromSemi.toSemi=m := rfl
theorem cubes_to (m : Grid) : m.cubes.toSemi=m.toSemi.cubes := rfl
theorem cubes_from (m : Grid) : m.cubes.fromSemi=m.fromSemi.cubes := rfl

theorem coordinate_equivalence (m : Grid) : m.toSemi.semiMagic ↔ m.additive := by
  change (∃ t : Nat, m.a+m.f+m.h=t ∧ m.e+m.g+m.c=t ∧ m.i+m.b+m.d=t ∧
    m.a+m.e+m.i=t ∧ m.f+m.g+m.b=t ∧ m.h+m.c+m.d=t) ↔ _
  unfold Grid.additive
  constructor
  · rintro ⟨t,h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨by omega,by omega,by omega,by omega⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨m.a+m.f+m.h,rfl,by omega,by omega,by omega,by omega,by omega⟩

theorem to_cells_perm (m : Grid) : m.toSemi.cells.Perm m.cells := by
  have p : ([0,5,7,4,6,2,8,1,3] : List Nat).Perm [0,1,2,3,4,5,6,7,8] := by decide
  let f : Nat → Nat := fun i => [m.a,m.b,m.c,m.d,m.e,m.f,m.g,m.h,m.i][i]?.getD 0
  exact p.map f

theorem distinct_to (m : Grid) : m.toSemi.distinct ↔ m.distinct := (to_cells_perm m).nodup_iff

theorem positive_to (m : Grid) : m.toSemi.positive ↔ m.positive := by
  constructor
  · intro h n hn
    exact h n ((to_cells_perm m).mem_iff.mpr hn)
  · intro h n hn
    exact h n ((to_cells_perm m).mem_iff.mp hn)

/-- In both alternatives all nine roots must be positive and globally distinct. -/
theorem cube_existence_equivalence :
    (∃ m : Grid, m.positive ∧ m.cubes.distinct ∧ m.cubes.semiMagic) ↔
    (∃ m : Grid, m.positive ∧ m.cubes.distinct ∧ m.cubes.additive) := by
  constructor
  · rintro ⟨m,hp,hd,hs⟩
    exact ⟨m.fromSemi,(positive_to m.fromSemi).mp hp,
      (distinct_to (m.cubes.fromSemi)).mp hd,
      (coordinate_equivalence (m.cubes.fromSemi)).mp hs⟩
  · rintro ⟨m,hp,hd,ha⟩
    exact ⟨m.toSemi,(positive_to m).mpr hp,(distinct_to m.cubes).mpr hd,
      (coordinate_equivalence m.cubes).mpr ha⟩

/-- A fixed positive six-root strip needs just two remaining cube equalities.
    The unrestricted scale of an integer or denominator-cleared strip is
    already incorporated into the input entries. -/
theorem third_column_criterion (a b d e g h x y z : Nat)
    (h₁ : e^3+a^3=d^3+b^3) (h₂ : h^3+a^3=g^3+b^3) :
    (Grid.mk a b x d e y g h z).cubes.toSemi.semiMagic ↔
    y^3+a^3=d^3+x^3 ∧ z^3+a^3=g^3+x^3 := by
  rw [coordinate_equivalence]
  change (_ ∧ _ ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨_,hy,_,hz⟩; exact ⟨hy,hz⟩
  · rintro ⟨hy,hz⟩; exact ⟨h₁,hy,h₂,hz⟩

def certifiedStrip (a b d e g h : Nat) : Prop :=
  [a,b,d,e,g,h].Nodup ∧ 0 < min (min (min a b) (min d e)) (min g h) ∧
  e^3+a^3=d^3+b^3 ∧ h^3+a^3=g^3+b^3

theorem second_picard_strip : certifiedStrip
    785606103495 588857490855 1128949050186 1050175353186 656934498470 141593832830 := by
  unfold certifiedStrip
  decide

theorem rank_eleven_new_strip : certifiedStrip
    24458812245706191703947 62737241077965899476602
    10153094395685001709899 61564931499298387589994
    75754979451784323644251 87374491593972536541046 := by
  unfold certifiedStrip
  decide

#print axioms cube_existence_equivalence
#print axioms third_column_criterion
#print axioms second_picard_strip
#print axioms rank_eleven_new_strip

end CubeGridResearch
