import OriginalProductDigitFreimanRows

namespace E138Regularity.Higher

def nestedPhysicalDigitMarks {p : ℕ} [Fact p.Prime] (N : ℕ) (x y : ZMod p) : Prop :=
  x∈originalDigitSites p N ∧ originalDigitOutput N x≠0 ∧
    originalDigitOutput N x*y∈originalDigitSites p N

def nestedPhysicalDigitLabel {p : ℕ} [Fact p.Prime] (N : ℕ) (x y : ZMod p) : ZMod p :=
  originalDigitOutput N (originalDigitOutput N x*y)

/-- Both true coordinate rows of the two-layer digit graph satisfy the full
order-six multiset law. The intermediate physical frequency is the original
first high digit and can vary over every occupied transverse context. -/
theorem nested_physical_digits_separately_freiman {p N : ℕ} [Fact p.Prime] (hN : 0<N)
    (room : 36*N*N<p) :
    (∀ x : ZMod p, IsAddFreimanHom 6 {y : ZMod p | nestedPhysicalDigitMarks N x y} Set.univ
      (fun y => nestedPhysicalDigitLabel N x y)) ∧
    (∀ y : ZMod p, IsAddFreimanHom 6 {x : ZMod p | nestedPhysicalDigitMarks N x y} Set.univ
      (fun x => nestedPhysicalDigitLabel N x y)) := by
  let D := originalDigitSites p N
  let v : ZMod p → ZMod p := originalDigitOutput N
  have digit : IsAddFreimanHom 6 D Set.univ v := original_digit_output_six_freiman hN room
  constructor
  · intro x
    exact IsAddFreimanHom.subset (fun _ hy => hy.2.2) (digit_dilate_six_freiman hN room (v x))
      (fun _ _ => Set.mem_univ _)
  · intro y
    let R := {x : ZMod p | nestedPhysicalDigitMarks N x y}
    let L : ZMod p →+ ZMod p := {toFun := fun t => t*y, map_zero' := zero_mul y,
      map_add' := fun a b => add_mul a b y}
    have first : IsAddFreimanHom 6 R Set.univ v :=
      IsAddFreimanHom.subset (fun _ hx => hx.1) digit (fun _ _ => Set.mem_univ _)
    have linear : IsAddFreimanHom 6 Set.univ Set.univ L :=
      AddHomClass.isAddFreimanHom L (fun _ _ => Set.mem_univ _)
    have ontoD : IsAddFreimanHom 6 R D (L ∘ v) :=
      IsAddFreimanHom.subset (show R⊆R from fun _ h => h) (linear.comp first) (fun _ hx => hx.2.2)
    exact digit.comp ontoD

end E138Regularity.Higher
