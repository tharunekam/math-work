import Init

namespace BSDResearch.CM32TwoDescent

def classes : List Int := [-2, -1, 1, 2]

/-- The representative of ab modulo rational squares for the four classes. -/
def thirdClass (a b : Int) : Int :=
  if a*b = 4 then 1 else if a*b = -4 then -1 else a*b

def residues : List Int := [0, 1, 4]

def check (a b u v z w : Int) : Bool :=
  (u == 1 || v == 1 || z == 1 || w == 1) &&
  ((a*u - b*v - w) % 8 == 0) && ((thirdClass a b*z - a*u - w) % 8 == 0)

def locallyPossible (a b : Int) : Bool :=
  residues.any fun u => residues.any fun v => residues.any fun z => residues.any fun w =>
    check a b u v z w

def survivors : List (Int × Int) :=
  classes.flatMap fun a => (classes.filter (locallyPossible a)).map (fun b => (a,b))

/-- All square residues and their parity are accounted for. -/
theorem square_and_parity :
    ∀ r : Fin 8, (((r.val * r.val) % 8 : Nat) : Int) ∈ residues ∧
      (r.val % 2 = 1 ↔ r.val*r.val % 8 = 1) := by decide +kernel

/-- Only four rational square-class pairs pass the primitive mod-8 test. -/
theorem primitive_mod_eight_square_classes :
    survivors = [(-1,-2),(-1,-1),(1,1),(1,2)] := by decide +kernel

/-- Homogeneous integral points on the standard pair of quadrics for the full
two-descent of the curve y²=x³−x. -/
def integralPoint (a b : Int) : Prop :=
  ∃ u v z w : Int, (u ≠ 0 ∨ v ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) ∧
    a*u^2-b*v^2 = w^2 ∧ thirdClass a b*z^2-a*u^2 = w^2

theorem every_survivor_has_integral_point (p : Int × Int) (hp : p ∈ survivors) :
    integralPoint p.1 p.2 := by
  rw [primitive_mod_eight_square_classes] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨1, 1, 0, 1, by decide⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨0, 1, 1, 1, by decide⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨1, 1, 1, 0, by decide⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨1, 0, 1, 1, by decide⟩
  exact (List.not_mem_nil hp).elim

/-- A primitive solution of the mod-8 square-residue equations gives an actual
nonzero integral point for each of the sixteen candidate coverings. -/
theorem integral_point_of_primitive_residues (a b : Int) (ha : a ∈ classes) (hb : b ∈ classes)
    (u v z w : Int) (hu : u ∈ residues) (hv : v ∈ residues)
    (hz : z ∈ residues) (hw : w ∈ residues) (hc : check a b u v z w = true) :
    integralPoint a b := by
  apply every_survivor_has_integral_point (a,b)
  apply List.mem_flatMap.mpr
  refine ⟨a, ha, List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, ?_⟩, rfl⟩⟩
  simp only [locallyPossible, List.any_eq_true]
  exact ⟨u, hu, v, hv, z, hz, w, hw, hc⟩

end BSDResearch.CM32TwoDescent

#print axioms BSDResearch.CM32TwoDescent.square_and_parity
#print axioms BSDResearch.CM32TwoDescent.primitive_mod_eight_square_classes
#print axioms BSDResearch.CM32TwoDescent.every_survivor_has_integral_point
#print axioms BSDResearch.CM32TwoDescent.integral_point_of_primitive_residues
