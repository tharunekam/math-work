import FleetHelpers.SaturatedTemplate

/-! Direct link from ordinary inclusion-maximal K4-free ternary relations on
colours to the local saturation condition used in the affine-pair theorem. -/
namespace FleetHelpers.SaturatedTemplate
universe u
variable {I : Type u}

def Tetra (A : I → I → I → Prop) (i j k l : I) : Prop :=
  A i j k ∧ A i j l ∧ A i k l ∧ A j k l

structure Symmetry (A : I → I → I → Prop) : Prop where
  first : ∀ {a b c}, A a b c → A b a c
  last : ∀ {a b c}, A a b c → A a c b

def Free (A : I → I → I → Prop) := ∀ i j k l, ¬Tetra A i j k l

def perm (i j k a b c : I) : Prop :=
  (a=i ∧ b=j ∧ c=k) ∨ (a=i ∧ b=k ∧ c=j) ∨ (a=j ∧ b=i ∧ c=k) ∨
  (a=j ∧ b=k ∧ c=i) ∨ (a=k ∧ b=i ∧ c=j) ∨ (a=k ∧ b=j ∧ c=i)

def insertWord (A : I → I → I → Prop) (i j k a b c : I) : Prop :=
  A a b c ∨ perm i j k a b c

/-- Every originally missing word produces a tetrahedron when all of its
permutations are inserted. This also tests words with repeated letters. -/
def Maximal (A : I → I → I → Prop) := ∀ i j k, ¬A i j k →
  ∃ a b c d, Tetra (insertWord A i j k) a b c d

def rawRule {A : I → I → I → Prop} (sym : Symmetry A) (free : Free A) : Rule I where
  arc i j := A i i j
  face := A
  oriented i j hij hji := free i i j j ⟨hij,hij,sym.first (sym.last hji),sym.first (sym.last hji)⟩
  fan_free i j k hij hik hjk := free i i j k ⟨hij,hik,hjk,hjk⟩

private theorem swap12 {A : I → I → I → Prop} (sym : Symmetry A) {a b c d : I}
    (h : Tetra A a b c d) : Tetra A b a c d :=
  ⟨sym.first h.1,sym.first h.2.1,h.2.2.2,h.2.2.1⟩

private theorem swap23 {A : I → I → I → Prop} (sym : Symmetry A) {a b c d : I}
    (h : Tetra A a b c d) : Tetra A a c b d :=
  ⟨sym.last h.1,h.2.2.1,h.2.1,sym.first h.2.2.2⟩

private theorem swap34 {A : I → I → I → Prop} (sym : Symmetry A) {a b c d : I}
    (h : Tetra A a b c d) : Tetra A a b d c :=
  ⟨h.2.1,h.1,sym.last h.2.2.1,sym.last h.2.2.2⟩

private theorem insert_sym {A : I → I → I → Prop} (sym : Symmetry A) (i j k : I) :
    Symmetry (insertWord A i j k) := by
  constructor
  · intro a b c h
    rcases h with h | h
    · exact Or.inl (sym.first h)
    exact Or.inr (by unfold perm at *; grind)
  · intro a b c h
    rcases h with h | h
    · exact Or.inl (sym.last h)
    exact Or.inr (by unfold perm at *; grind)

private theorem reorder {A : I → I → I → Prop} (sym : Symmetry A) {i j k a b c d : I}
    (h : Tetra A a b c d) (hp : perm i j k a b c) : Tetra A i j k d := by
  rcases hp with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals first
    | exact h
    | exact swap12 sym h
    | exact swap23 sym h
    | exact swap12 sym (swap23 sym h)
    | exact swap23 sym (swap12 sym h)
    | exact swap12 sym (swap23 sym (swap12 sym h))

private theorem root_tetra {A : I → I → I → Prop} (sym : Symmetry A) (free : Free A)
    {i j k a b c d : I} (h : Tetra (insertWord A i j k) a b c d) :
    ∃ l, Tetra (insertWord A i j k) i j k l := by
  classical
  have sb := insert_sym sym i j k
  by_cases h₁ : A a b c
  · by_cases h₂ : A a b d
    · by_cases h₃ : A a c d
      · have h₄ : ¬A b c d := fun hx => free a b c d ⟨h₁,h₂,h₃,hx⟩
        exact ⟨a,reorder sb (swap34 sb (swap23 sb (swap12 sb h))) (h.2.2.2.resolve_left h₄)⟩
      exact ⟨b,reorder sb (swap34 sb (swap23 sb h)) (h.2.2.1.resolve_left h₃)⟩
    exact ⟨c,reorder sb (swap34 sb h) (h.2.1.resolve_left h₂)⟩
  exact ⟨d,reorder sb h (h.1.resolve_left h₁)⟩

theorem saturated_of_maximal {A : I → I → I → Prop} (sym : Symmetry A) (free : Free A)
    (sat : Maximal A) : Saturated (rawRule sym free) := by
  classical
  intro i j k hij hki hkj
  by_cases old : A i j k
  · exact Or.inl old
  right
  obtain ⟨a,b,c,d,ht⟩ := sat i j k old
  obtain ⟨l,h⟩ := root_tetra sym free ht
  have h₁ : A i j l ∨ l=k := by
    rcases h.2.1 with he | hp
    · exact Or.inl he
    exact Or.inr (by unfold perm at hp; grind)
  have h₂ : A i k l ∨ l=j := by
    rcases h.2.2.1 with he | hp
    · exact Or.inl he
    exact Or.inr (by unfold perm at hp; grind)
  have h₃ : A j k l ∨ l=i := by
    rcases h.2.2.2 with he | hp
    · exact Or.inl he
    exact Or.inr (by unfold perm at hp; grind)
  by_cases hli : l=i
  · subst l
    exact Or.inl ⟨sym.last (h₁.resolve_right hki.symm),sym.last (h₂.resolve_right hij)⟩
  by_cases hlj : l=j
  · subst l
    exact Or.inr (Or.inl ⟨sym.last (sym.first (h₁.resolve_right hkj.symm)),
      sym.last (h₃.resolve_right hij.symm)⟩)
  by_cases hlk : l=k
  · subst l
    exact Or.inr (Or.inr (Or.inl
      ⟨sym.last (sym.first (h₂.resolve_right hkj)),sym.last (sym.first (h₃.resolve_right hki))⟩))
  exact Or.inr (Or.inr (Or.inr ⟨l,hli,hlj,hlk,h₁.resolve_right hlk,
    h₂.resolve_right hlj,h₃.resolve_right hli⟩))

theorem maximal_rows {A : I → I → I → Prop} (sym : Symmetry A) (free : Free A)
    (sat : Maximal A) {i j : I} (hne : i ≠ j) (hc : Compatible (rawRule sym free) i j) :
    (fun k => A i i k) = (fun k => A j j k) :=
  identical_outgoing (saturated_of_maximal sym free sat) hne hc

end FleetHelpers.SaturatedTemplate
