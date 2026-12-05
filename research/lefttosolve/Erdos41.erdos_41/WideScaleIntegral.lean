module
prelude
public import WideCubicScaleMass

@[expose] public section
namespace Erdos41.WideScaleIntegral
open CrossingBoxes CrossingScaleGeometry CrossingWeightedSum WideCubicDeletion WideCubicScaleMass

def U (L M : Nat) := base L M*4^L
def weightCode (L j : Nat) := 4^(L-j)

theorem product (L M j : Nat) (jl : j<L) : width L M j*weightCode L j=U L M := by
  have eq : j+(L-j)=L := by omega
  dsimp only [width,weightCode,U]
  rw [Nat.mul_assoc,←Nat.pow_add 4 j (L-j),eq]

theorem scaled (f : Nat → Nat) (K n : Nat) : K*total f n=total (fun j => K*f j) n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,total,Nat.mul_add,ih]

theorem congr (f g : Nat → Nat) (n : Nat) (eq : ∀j,j<n → f j=g j) : total f n=total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,ih (fun j hj => eq _ (by omega)),eq n (by omega)]

/-- The exact integer proxy for the sum of the local failed band counts
divided by their box widths. Only the common factor U clears denominators. -/
theorem code_mass (A : Nat → Prop) (valid : ListTripleBridge.Unique A) {h M : Nat} (hp : 0<h) (mp : 0<M) :
    let L := levels h
    L*U L M≤492*total (fun j => (bad A h (width L M j)).length*weightCode L j) L := by
  let L := levels h
  let X := volume L M
  let V := U L M
  let D := fun j => (bad A h (width L M j)).length
  have raw := mass A valid hp mp
  change L*X≤492*total (fun j => D j*weight L M j) L at raw
  have token (j : Nat) (jl : j<L) : V*(D j*weight L M j)=X*(D j*weightCode L j) := by
    change U L M*(D j*(width L M j*offsets L j))=volume L M*(D j*weightCode L j)
    rw [←product L M j jl,←count L M j jl]
    ac_rfl
  have combined : V*total (fun j => D j*weight L M j) L=
      X*total (fun j => D j*weightCode L j) L := by
    rw [scaled,scaled]
    exact congr _ _ _ token
  have charged := Nat.mul_le_mul_left V raw
  have a : V*(L*X)=X*(L*V) := by ac_rfl
  have b : V*(492*total (fun j => D j*weight L M j) L)=
      492*(V*total (fun j => D j*weight L M j) L) := by ac_rfl
  rw [a,b,combined] at charged
  have c : 492*(X*total (fun j => D j*weightCode L j) L)=
      X*(492*total (fun j => D j*weightCode L j) L) := by ac_rfl
  rw [c] at charged
  exact Nat.le_of_mul_le_mul_left charged (volume_pos mp)

end Erdos41.WideScaleIntegral
#print axioms Erdos41.WideScaleIntegral.code_mass
