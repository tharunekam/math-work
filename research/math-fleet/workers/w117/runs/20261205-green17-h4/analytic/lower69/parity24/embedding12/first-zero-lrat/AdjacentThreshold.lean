import FirstWidthMeaning

namespace Green17FirstZero

def narrowSites : List Nat := [0,1,15,32,45,52,66,79,83,96,105,118]
def sharpSites : List Nat := [0,1,16,33,38,55,62,71,84,88,93,107,122]
def narrow (n : Nat) := narrowSites.contains n
def sharp (n : Nat) := sharpSites.contains n

private def scan (width m : Nat) (p : Bool) (g : Nat → Bool) : Bool :=
  (List.range ((width-1)/m)).all fun q =>
    (List.range (width-m*(q+1))).all fun a =>
      (List.range (m+1)).any fun j => g (a+j*(q+1))!=p

private theorem scan_free {width m : Nat} (mp : 0<m) {p : Bool} {g : Nat → Bool}
    (ok : scan width m p g=true) : FreeAt width g m p := by
  intro a d dp fit mono
  have times : d*m≤width-1 := by rw [Nat.mul_comm];omega
  have upper : d≤(width-1)/m := (Nat.le_div_iff_mul_le mp).mpr times
  have dd : d-1+1=d := by omega
  have atD := List.all_eq_true.mp ok (d-1) (List.mem_range.mpr (by omega))
  have atA := List.all_eq_true.mp atD a (List.mem_range.mpr (by rw [dd];omega))
  obtain ⟨j,jb,diff⟩:=List.any_eq_true.mp atA
  have value := mono ⟨j,List.mem_range.mp jb⟩
  simp [dd,value] at diff

set_option maxHeartbeats 0 in
private theorem narrow_scan : scan 134 2 true narrow=true ∧ scan 134 16 false narrow=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem sharp_scan : scan 135 2 true sharp=true ∧ scan 135 16 false sharp=true := by decide +kernel

theorem narrow_witness :
    FreeAt 134 narrow 2 true ∧ FreeAt 134 narrow 16 false ∧
    narrow 0=true ∧ narrow 1=true ∧ population narrow 134=12 :=
  ⟨scan_free (by decide) narrow_scan.1,scan_free (by decide) narrow_scan.2,by decide,by decide,by decide⟩
theorem sharp_witness :
    FreeAt 135 sharp 2 true ∧ FreeAt 135 sharp 16 false ∧
    sharp 0=true ∧ sharp 1=true ∧ population sharp 135=13 :=
  ⟨scan_free (by decide) sharp_scan.1,scan_free (by decide) sharp_scan.2,by decide,by decide,by decide⟩

def ForcesThirteen (width : Nat) : Prop :=
  ∀g : Nat → Bool, FreeAt width g 2 true → FreeAt width g 16 false →
    g 0=true → g 1=true → 13≤population g width

theorem exact_width (numeric : (sourceAt 135).Unsat) (n : Nat) :
    ForcesThirteen n ↔ 135≤n := by
  constructor
  · intro forces
    by_contra fail
    have fit : n≤134 := by omega
    have w := narrow_witness
    have h := forces narrow (restrict_free fit w.1) (restrict_free fit w.2.1) w.2.2.1 w.2.2.2.1
    have cap := monotone_population narrow fit
    rw [w.2.2.2.2] at cap
    omega
  · intro fit g red blue a b
    exact Nat.le_trans (width_lower (by decide) numeric (restrict_free fit red) (restrict_free fit blue) a b)
      (monotone_population g fit)

#print axioms narrow_witness
#print axioms sharp_witness
#print axioms exact_width
end Green17FirstZero
