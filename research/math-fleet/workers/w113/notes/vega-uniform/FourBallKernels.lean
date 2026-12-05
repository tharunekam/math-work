import ThreeColors

namespace VegaFourBall
abbrev V := Fin 13
abbrev R := Fin 4

def edge (i j : V) : Int := if Vega13Colors.edge13 i j then 1 else 0
def pivot (r : R) : V := (#[11,12,0,3] : Array V)[r.val]!
def contains (r : R) (i : V) : Bool :=
  let mask : Nat := (#[1731,2364,4792,3398] : Array Nat)[r.val]!
  mask.testBit i.val
def center (r : R) (i : V) : Int :=
  if contains r i then 2 else if i = pivot r then 1 else 0
def degree (r : R) (i : V) : Int := ((List.finRange 13).map (fun j => edge i j * center r j)).sum
def atCenter (r : R) : Int := ((List.finRange 13).map (fun i => center r i * degree r i)).sum

/-- First and second differences in the direction that increases a full
coordinate and decreases its pivot by the same amount. -/
def slope (i : V) : Int := ((List.finRange 4).map (fun r =>
  if contains r i then degree r i - degree r (pivot r) else 0)).sum
def coeff (i j : V) : Int := ((List.finRange 4).map (fun r =>
  if contains r i && contains r j then
    edge i j - edge i (pivot r) - edge (pivot r) j + edge (pivot r) (pivot r)
  else 0)).sum

private def gradient (i : V) : Int := (#[-4,-5,-4,-5,-4,-5,-3,-3,-5,-3,-6,-5,-4] : Array Int)[i.val]!
private def matrix (i j : Fin 13) : Int := (#[#[0,0,0,0,0,0,0,-1,0,-1,0,0,0],#[0,-2,-1,0,0,0,-2,-1,0,-1,-1,-1,0],#[0,-1,0,0,1,0,0,0,-1,0,0,-1,0],#[0,0,0,-2,-1,-2,0,-1,-1,0,0,-1,-1],#[0,0,1,-1,0,-1,0,1,-1,0,0,-1,0],#[0,0,0,-2,-1,-2,0,-1,-1,-1,0,0,-1],#[0,-2,0,0,0,0,-2,0,-1,-1,-1,-1,0],#[-1,-1,0,-1,1,-1,0,-2,0,-2,-1,0,0],#[0,0,-1,-1,-1,-1,-1,0,-2,0,0,-2,0],#[-1,-1,0,0,0,-1,-1,-2,0,-2,0,0,0],#[0,-1,0,0,0,0,-1,-1,0,0,0,0,0],#[0,-1,-1,-1,-1,0,-1,0,-2,0,0,-2,0],#[0,0,0,-1,0,-1,0,0,0,0,0,0,0]] : Array (Array Int))[i.val]![j.val]!
private def lower (i j : Fin 13) : Int := (#[#[-6,-5,-6,-6,-6,-6,-5,-5,-6,-6,-6,-6,-6],#[-7,-6,-7,-7,-7,-7,-6,-6,-7,-7,-7,-7,-7],#[-6,-6,-6,-6,-6,-6,-5,-6,-6,-6,-6,-6,-6],#[-7,-7,-7,-6,-6,-6,-7,-6,-6,-7,-7,-7,-6],#[-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6],#[-7,-7,-7,-6,-6,-6,-7,-6,-6,-7,-7,-7,-6],#[-7,-6,-7,-7,-7,-7,-6,-6,-7,-7,-7,-7,-7],#[-7,-6,-7,-7,-7,-7,-6,-6,-7,-7,-7,-7,-7],#[-7,-7,-6,-6,-6,-7,-6,-7,-6,-7,-7,-6,-7],#[-6,-6,-6,-6,-6,-6,-6,-5,-6,-6,-6,-6,-6],#[-6,-5,-6,-6,-6,-6,-5,-5,-6,-6,-6,-6,-6],#[-7,-7,-6,-6,-6,-7,-6,-7,-6,-7,-7,-6,-7],#[-6,-6,-6,-6,-6,-6,-6,-5,-6,-6,-6,-6,-6]] : Array (Array Int))[i.val]![j.val]!
private def upper (i j : Fin 13) : Int := (#[#[-3,-1,-3,-3,-3,-3,-1,-2,-2,-2,-2,-2,-3],#[-3,-3,-4,-3,-4,-3,-3,-2,-3,-2,-3,-3,-4],#[-2,-1,-3,-2,-3,-2,-1,-1,-2,-1,-2,-2,-3],#[-2,-1,-3,-3,-3,-2,-1,-1,-2,-1,-2,-2,-3],#[-1,-1,-2,-1,-3,-1,-1,0,-2,0,-1,-2,-2],#[-3,-1,-3,-3,-3,-3,-1,-2,-2,-2,-2,-2,-3],#[-2,-2,-3,-2,-4,-2,-3,-1,-3,-1,-2,-3,-3],#[-3,-1,-3,-2,-3,-2,-1,-3,-2,-2,-2,-2,-3],#[-2,-2,-3,-2,-3,-2,-2,-1,-3,-1,-2,-3,-3],#[-4,-2,-4,-3,-4,-3,-2,-3,-3,-3,-3,-3,-4],#[-2,-2,-3,-3,-3,-2,-2,-1,-3,-1,-3,-3,-3],#[-2,-2,-3,-2,-3,-2,-2,-1,-3,-1,-2,-3,-3],#[-2,-1,-3,-2,-3,-2,-1,-1,-2,-1,-2,-2,-3]] : Array (Array Int))[i.val]![j.val]!
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem center_value : ∀ r : R, atCenter r = 24 := by decide
private theorem slope_table : ∀ i : V, slope i = gradient i := by decide
private theorem coeff_table : ∀ i j : V, coeff i j = matrix i j := by decide

private def delta (i j k : V) : Int := gradient k + matrix i k - matrix j k
private def envelope (i j k : V) : Prop := lower i j ≤ delta i j k ∧ delta i j k ≤ upper i j
private instance (i j k : V) : Decidable (envelope i j k) := by unfold envelope; infer_instance

private theorem envelope0 : ∀ j k : V, envelope 0 j k := by decide
private theorem envelope1 : ∀ j k : V, envelope 1 j k := by decide
private theorem envelope2 : ∀ j k : V, envelope 2 j k := by decide
private theorem envelope3 : ∀ j k : V, envelope 3 j k := by decide
private theorem envelope4 : ∀ j k : V, envelope 4 j k := by decide
private theorem envelope5 : ∀ j k : V, envelope 5 j k := by decide
private theorem envelope6 : ∀ j k : V, envelope 6 j k := by decide
private theorem envelope7 : ∀ j k : V, envelope 7 j k := by decide
private theorem envelope8 : ∀ j k : V, envelope 8 j k := by decide
private theorem envelope9 : ∀ j k : V, envelope 9 j k := by decide
private theorem envelope10 : ∀ j k : V, envelope 10 j k := by decide
private theorem envelope11 : ∀ j k : V, envelope 11 j k := by decide
private theorem envelope12 : ∀ j k : V, envelope 12 j k := by decide

private theorem envelope_all (i j k : V) : envelope i j k := by
  match i with
  | ⟨0,_⟩ => exact envelope0 j k
  | ⟨1,_⟩ => exact envelope1 j k
  | ⟨2,_⟩ => exact envelope2 j k
  | ⟨3,_⟩ => exact envelope3 j k
  | ⟨4,_⟩ => exact envelope4 j k
  | ⟨5,_⟩ => exact envelope5 j k
  | ⟨6,_⟩ => exact envelope6 j k
  | ⟨7,_⟩ => exact envelope7 j k
  | ⟨8,_⟩ => exact envelope8 j k
  | ⟨9,_⟩ => exact envelope9 j k
  | ⟨10,_⟩ => exact envelope10 j k
  | ⟨11,_⟩ => exact envelope11 j k
  | ⟨12,_⟩ => exact envelope12 j k

private theorem directional_range : ∀ i j : V,
    gradient i - gradient j + upper i j - lower i j ≤ 8 := by decide

/-- For the four selected affine half policies the integer sum of ordered
mixed edge weights is at most 104 on every pair of radius-1/13 generators. -/
theorem mixed_bound (i j k l : V) :
    96 + slope i - slope j + slope k - slope l +
      coeff i k - coeff i l - coeff j k + coeff j l ≤ 104 := by
  simp only [slope_table, coeff_table]
  have hk := (envelope_all i j k).2
  have hl := (envelope_all i j l).1
  have hr := directional_range i j
  unfold delta at hk hl
  omega

end VegaFourBall
#print axioms VegaFourBall.center_value
#print axioms VegaFourBall.mixed_bound
