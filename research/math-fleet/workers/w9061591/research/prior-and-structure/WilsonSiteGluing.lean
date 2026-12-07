import WilsonHalfGeometry

noncomputable section
namespace W9061591.WilsonReflection
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy
open scoped BigOperators

def glue {g : GaugeGroup} {l : ℕ+} (h : ℕ) (t : Axis) (U V : Configuration g l) : Configuration g l :=
  fun e => if edgeSide h t e.1 e.2 = .negative then reflectConfig t V e else U e

def halfWeight : Side → ℝ
  | .positive => 2
  | .fixed => 1
  | .negative => 0

def classOf {l : ℕ+} (h : ℕ) (t : Axis) (p : Site l × Directions) : Side :=
  plaquetteSide h t p.1 p.2.1.1 p.2.1.2

def localAction {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) (p : Site l × Directions) :=
  action (plaquette U p.1 p.2.1.1 p.2.1.2)

def halfEnergy {g : GaugeGroup} {l : ℕ+} (h : ℕ) (t : Axis) (U : Configuration g l) : ℝ :=
  ∑ p : Site l × Directions, halfWeight (classOf h t p) * localAction U p

theorem local_glue {g : GaugeGroup} {l : ℕ+} {h : ℕ} (positive : 0 < h) (even : l.val=2*h)
    (t : Axis) (U V : Configuration g l)
    (common : ∀ x i, edgeSide h t x i = .fixed → U (x,i) = V (x,i))
    (p : Site l × Directions) :
    2 * localAction (glue h t U V) p =
      halfWeight (classOf h t p) * localAction U p +
      halfWeight (classOf h t p).opposite * localAction (reflectConfig t V) p := by
  rcases p with ⟨x,⟨⟨i,j⟩,hij⟩⟩
  let side := plaquetteSide h t x i j
  let G := glue h t U V
  let R := reflectConfig t V
  have same (y k) (b : edgeSide h t y k = .fixed) : U (y,k) = R (y,k) :=
    (common y k b).trans (boundary_link_fixed positive even t V y k b).symm
  have first (ns : side ≠ .negative) : plaquette G x i j = plaquette U x i j := by
    apply plaquette_local positive even t G U x i j (ne_of_lt hij)
    intro y k ck
    have ne : edgeSide h t y k ≠ .negative := by
      rcases ck with b | b
      · simp [b]
      · rw [b]
        exact ns
    exact if_neg ne
  have last (s : side = .negative) : plaquette G x i j = plaquette R x i j := by
    apply plaquette_local positive even t G R x i j (ne_of_lt hij)
    intro y k ck
    rcases ck with b | b
    · change (if edgeSide h t y k = .negative then R (y,k) else U (y,k)) = R (y,k)
      rw [if_neg (by simp [b])]
      exact same y k b
    · exact if_pos (b.trans s)
  have boundary (s : side = .fixed) : plaquette U x i j = plaquette R x i j := by
    apply plaquette_local positive even t U R x i j (ne_of_lt hij)
    intro y k ck
    exact same y k (ck.elim id (fun c => c.trans s))
  change 2*action (plaquette G x i j) = halfWeight side * action (plaquette U x i j) +
    halfWeight side.opposite * action (plaquette R x i j)
  cases hside : side with
  | positive => simp [halfWeight,Side.opposite,first (by simp [hside])]
  | negative => simp [halfWeight,Side.opposite,last hside]
  | fixed =>
    rw [first (by simp [hside]),boundary hside]
    simp [halfWeight,Side.opposite,two_mul]

theorem energy_twice_glued {g : GaugeGroup} {l : ℕ+} {h : ℕ} (positive : 0 < h) (even : l.val=2*h)
    (t : Axis) (U V : Configuration g l)
    (common : ∀ x i, edgeSide h t x i = .fixed → U (x,i) = V (x,i)) :
    2 * wilsonEnergy (glue h t U V) = halfEnergy h t U + halfEnergy h t V := by
  let e : Site l × Directions ≃ Site l × Directions := ⟨cell t,cell t,cell_twice t,cell_twice t⟩
  have signs (p : Site l × Directions) : classOf h t (e p) = (classOf h t p).opposite :=
    reflected_cell_side positive even t p
  have energy (p : Site l × Directions) : localAction V (e p) = localAction (reflectConfig t V) p :=
    (cell_action t V p).symm
  have right : (∑ p : Site l × Directions,
      halfWeight (classOf h t p).opposite * localAction (reflectConfig t V) p) = halfEnergy h t V := by
    calc
      _ = ∑ p : Site l × Directions, halfWeight (classOf h t (e p)) * localAction V (e p) :=
        Finset.sum_congr rfl (fun p _ => by rw [signs,energy])
      _ = _ := e.sum_comp (fun p => halfWeight (classOf h t p) * localAction V p)
  change 2 * (∑ p, localAction (glue h t U V) p) = halfEnergy h t U + halfEnergy h t V
  rw [Finset.mul_sum]
  calc
    _ = ∑ p : Site l × Directions, (halfWeight (classOf h t p) * localAction U p +
        halfWeight (classOf h t p).opposite * localAction (reflectConfig t V) p) :=
      Finset.sum_congr rfl (fun p _ => local_glue positive even t U V common p)
    _ = _ := by rw [Finset.sum_add_distrib,right]

theorem boltzmann_glue {g : GaugeGroup} {l : ℕ+} {h : ℕ} (positive : 0 < h) (even : l.val=2*h)
    (t : Axis) (β : ℝ) (U V : Configuration g l)
    (common : ∀ x i, edgeSide h t x i = .fixed → U (x,i) = V (x,i)) :
    Real.exp (-β*wilsonEnergy (glue h t U V)) =
      Real.exp (-(β/2)*halfEnergy h t U) * Real.exp (-(β/2)*halfEnergy h t V) := by
  rw [←Real.exp_add]
  congr 1
  linear_combination (-β/2) * energy_twice_glued positive even t U V common

end W9061591.WilsonReflection
end
