import W51WallDiagonalPhysical

/-! For every three prescribed wall bits, two distinct boundary histories
give three-step preimages of every terminal row. The histories can be
chosen without seeing that row. All of their recovered spatial rays
agree from the third cell onward, for every terminal row. -/
namespace W51.WallUniformTwins

open W51.ForcedHalf W51.WallCascade W51.WallCascadePhysical W51.WallFullFibre
open W51.WallDiagonal W51.WallDiagonalPhysical

private theorem read_size (y : Nat → Bool) (j n : Nat) : (read y j n).length=n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [read,List.length_cons,ih]

theorem same_rays {w v X Y} (ex : Evolves w X) (ey : Evolves v Y) (k : Nat)
    (last : X k=Y k) (eq : diagonal k (tower w X 0 0 k)=diagonal k (tower v Y 0 0 k))
    (t j : Nat) (ht : t<k) (hj : k≤j) : X t j=Y t j := by
  have all := (criterion k j _ _ (tower_length _ _ _ _ _) (tower_length _ _ _ _ _) hj).mpr eq
  have match := all (read (X k) 0 j) (read_size _ _ _)
  have sx := scans ex 0 k 0 j
  have sy := scans ey 0 k 0 j
  simp only [Nat.zero_add] at sx sy
  rw [sx,last,sy] at match
  simpa only [Nat.zero_add] using select_time w v X Y 0 0 j k match t ht

def low (p q : Bool) : Nat := if p then 0 else if q then 1 else 6
def high (p q : Bool) : Nat := if p then 1 else if q then 2 else 7

private def w3 (p q r : Bool) : Nat → Bool
  | 0 => p
  | 1 => q
  | _+2 => r

private theorem checked : ∀ p q r : Bool,
    let u := (low p q).testBit
    let v := (high p q).testBit
    u 0≠v 0 ∧ diagonal 3 (layout (w3 p q r) u 3)=diagonal 3 (layout (w3 p q r) v 3) := by
  decide +kernel

theorem lift_boundary (w b y : Nat → Bool) (k : Nat) :
    tower w (simulate w (lift w b k y)) 0 0 k=layout w b k := by
  rw [boundary_stack]
  exact layout_congr _ _ _ _ k (fun _ _ => rfl) (lift_spec w b k y).2

/-- The same two histories work for every terminal row, and their
initial western-neighbor bits differ. A finite member of either twin
pair gives a finite member of the other pair. -/
theorem universal (w : Nat → Bool) :
    ∃ b c : Nat → Bool, b 0≠c 0 ∧ ∀ y : Nat → Bool,
      let u := lift w b 3 y
      let v := lift w c 3 y
      u 0≠v 0 ∧ simulate w u 3=y ∧ simulate w v 3=y ∧
      ∀ t j, t<3 → 3≤j → simulate w u t j=simulate w v t j := by
  let b := (low (w 0) (w 1)).testBit
  let c := (high (w 0) (w 1)).testBit
  obtain ⟨edge,classes⟩ := checked (w 0) (w 1) (w 2)
  have wl (h : Nat → Bool) : layout (w3 (w 0) (w 1) (w 2)) h 3=layout w h 3 := by rfl
  rw [wl,wl] at classes
  refine ⟨b,c,edge,?_⟩
  intro y
  let u := lift w b 3 y
  let v := lift w c 3 y
  have a := lift_spec w b 3 y
  have d := lift_spec w c 3 y
  have first : u 0=b 0 := a.2 0 (by decide)
  have second : v 0=c 0 := d.2 0 (by decide)
  refine ⟨?_,a.1,d.1,?_⟩
  · change u 0≠v 0
    rw [first,second]
    exact edge
  · apply same_rays (simulate_evolves w u) (simulate_evolves w v) 3 (a.1.trans d.1.symm)
    rw [lift_boundary,lift_boundary]
    exact classes

/-- Sharpness of the universal time-depth three threshold. There is
a two-bit wall for which all four boundary histories still belong to
different persistent inverse classes. -/
theorem two_can_separate :
    ∀ a b : Fin 4,
      diagonal 2 (layout (fun _ => false) a.val.testBit 2)=
        diagonal 2 (layout (fun _ => false) b.val.testBit 2) → a=b := by decide +kernel

#print axioms same_rays
#print axioms universal
#print axioms two_can_separate
end W51.WallUniformTwins
