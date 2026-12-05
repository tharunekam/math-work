import BoundaryTypes
namespace W386Boundary

def NegativeFive (g : Coloring) (a b c d e : Point) : Prop :=
  a < b ∧ b < c ∧ c < d ∧ d < e ∧
  g a b c = false ∧ g a b d = false ∧ g a b e = false ∧ g a c d = false ∧
  g a c e = false ∧ g a d e = false ∧ g b c d = false ∧ g b c e = false ∧
  g b d e = false ∧ g c d e = false

def index (k : Fin 3) (d : Fin 16) : Model := ⟨16*k.val+d.val,by omega⟩

/-- Relabel the remaining vertices increasingly after deleting `d`. -/
def relabel (d : Fin 16) (x : Nat) : Point := Fin.ofNat 15 (if d.val < x then x-1 else x)

def Survives (g : Coloring) (d : Fin 16) (a b c : Nat) (value : Bool) : Prop :=
  a ≠ d.val → b ≠ d.val → c ≠ d.val → g (relabel d a) (relabel d b) (relabel d c) = value

/-- The six signs of cases H1, H2 and H3 in the original sixteen-position indexing. -/
def FixedSigns (g : Coloring) (k : Fin 3) (d : Fin 16) : Prop :=
  Survives g d 6 7 8 true ∧ Survives g d 7 8 9 true ∧
  Survives g d 5 6 7 false ∧ Survives g d 8 9 10 false ∧
  Survives g d 2 3 4 (k.val == 2) ∧ Survives g d 11 12 13 (k.val != 0)

instance (g : Coloring) (d : Fin 16) (a b c : Nat) (value : Bool) : Decidable (Survives g d a b c value) :=
  inferInstanceAs (Decidable (_ → _ → _ → _ = _))
instance (g : Coloring) (k : Fin 3) (d : Fin 16) : Decidable (FixedSigns g k d) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
instance (g : Coloring) (a b c d e : Point) : Decidable (NegativeFive g a b c d e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

theorem allSigns : ∀ k d, FixedSigns (model (index k d)) k d := by decide +kernel

private def v (i : Model) (data : Nat → Nat) : Point := Fin.ofNat 15 (data i.val)
private theorem witnesses : ∀ i : Model, NegativeFive (model i) (v i Data.witness0) (v i Data.witness1)
    (v i Data.witness2) (v i Data.witness3) (v i Data.witness4) := by decide +kernel

theorem hasNegativeFive (i : Model) : ∃ a b c d e, NegativeFive (model i) a b c d e :=
  ⟨_,_,_,_,_,witnesses i⟩
end W386Boundary
