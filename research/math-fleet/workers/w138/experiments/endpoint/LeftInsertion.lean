import EndpointReach

namespace Erdos107Endpoint

abbrev Vertex := Fin 15
abbrev Pair := Vertex × Vertex
abbrev Old := Vertex → Vertex → Vertex → Bool

/-- Two old true triples following the new point would finish a true five-chain. -/
def TrueFour (g : Old) (x : Pair) : Prop :=
  ∃ c d, x.1 < x.2 ∧ x.2 < c ∧ c < d ∧ g x.1 x.2 c = true ∧ g x.2 c d = true

/-- Three old false triples following the new point would finish a false six-chain. -/
def FalseFive (g : Old) (x : Pair) : Prop :=
  ∃ c d e, x.1 < x.2 ∧ x.2 < c ∧ c < d ∧ d < e ∧
    g x.1 x.2 c = false ∧ g x.2 c d = false ∧ g c d e = false

/-- The old part of a four-point arm with given common right endpoint. -/
def Arm4 (g : Old) (t : Bool) (x : Pair) (b : Vertex) : Prop :=
  x.1 < x.2 ∧ x.2 < b ∧ g x.1 x.2 b = t

/-- The old part of a false five-point arm with given common right endpoint. -/
def Arm5 (g : Old) (x : Pair) (b : Vertex) : Prop :=
  ∃ z, x.1 < x.2 ∧ x.2 < z ∧ z < b ∧ g x.1 x.2 z = false ∧ g x.2 z b = false

def Opposing (g : Old) (x y : Pair) : Prop :=
  (∃ b, Arm4 g true x b ∧ Arm4 g false y b) ∨ (x.1 < x.2 ∧ Arm5 g y x.2)

inductive LeftEdge (g : Old) : Pair → Pair → Prop where
  | asc₁ (a b c : Vertex) : a < b → b < c → g a b c = true → LeftEdge g (a,b) (a,c)
  | asc₂ (a b c : Vertex) : a < b → b < c → g a b c = true → LeftEdge g (a,c) (b,c)
  | desc₁ (a b c : Vertex) : a < b → b < c → g a b c = false → LeftEdge g (b,c) (a,c)
  | desc₂ (a b c : Vertex) : a < b → b < c → g a b c = false → LeftEdge g (a,c) (a,b)
  | arms {x y : Pair} : Opposing g x y → LeftEdge g x y

/-- Only the constraints that involve the reinserted least vertex. -/
def LeftAllowed (g : Old) (sign : Pair → Bool) : Prop :=
  (∀ a b c : Vertex, a < b → b < c → Packet (sign (a,b)) (sign (a,c)) (sign (b,c)) (g a b c)) ∧
  (∀ x, TrueFour g x → sign x = false) ∧
  (∀ x, FalseFive g x → sign x = true) ∧
  ∀ x y, Opposing g x y → ¬ (sign x = true ∧ sign y = false)

theorem left_extension_iff (g : Old) :
    (∃ sign, LeftAllowed g sign) ↔
      Feasible (FalseFive g) (TrueFour g) (LeftEdge g) := by
  constructor
  · rintro ⟨s, pack, cups, caps, join⟩
    refine ⟨s,caps,cups,?_⟩
    intro x y edge
    cases edge with
    | asc₁ a b c ab bc h =>
      have p := pack a b c ab bc
      rw [h] at p
      exact ((left_true _ _ _).mp p).1
    | asc₂ a b c ab bc h =>
      have p := pack a b c ab bc
      rw [h] at p
      exact ((left_true _ _ _).mp p).2
    | desc₁ a b c ab bc h =>
      have p := pack a b c ab bc
      rw [h] at p
      exact ((left_false _ _ _).mp p).1
    | desc₂ a b c ab bc h =>
      have p := pack a b c ab bc
      rw [h] at p
      exact ((left_false _ _ _).mp p).2
    | arms h => exact (avoid_opposite _ _).mp (join _ _ h)
  · rintro ⟨s,caps,cups,edges⟩
    refine ⟨s,?_,cups,caps,?_⟩
    · intro a b c ab bc
      cases h : g a b c with
      | true => exact (left_true _ _ _).mpr ⟨edges _ _ (.asc₁ _ _ _ ab bc h),
          edges _ _ (.asc₂ _ _ _ ab bc h)⟩
      | false => exact (left_false _ _ _).mpr ⟨edges _ _ (.desc₁ _ _ _ ab bc h),
          edges _ _ (.desc₂ _ _ _ ab bc h)⟩
    · exact fun x y h => (avoid_opposite _ _).mpr (edges _ _ (.arms h))

theorem left_extension_iff_no_conflict (g : Old) :
    (∃ sign, LeftAllowed g sign) ↔
      ∀ y, TrueFour g y → ¬ Reach (FalseFive g) (LeftEdge g) y :=
  (left_extension_iff g).trans (feasible_iff _ _ _)

#print axioms left_extension_iff
#print axioms left_extension_iff_no_conflict

end Erdos107Endpoint
