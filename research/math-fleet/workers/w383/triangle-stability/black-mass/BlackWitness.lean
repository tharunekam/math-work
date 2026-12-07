prelude
import Init.Omega

namespace Rule30BlackWitness

abbrev Orbit := Nat → Int → Bool
def Law (x : Orbit) := ∀ t z, x (t+1) z = (x t (z-1) ^^ (x t z || x t (z+1)))

private theorem off (b : Bool) (no : b=true → False) : b=false := by
  cases b with
  | false => rfl
  | true => exact False.elim (no rfl)

private theorem zero_left (x : Orbit) (law : Law x) (t : Nat) (z : Int)
    (m : x t z=false) (r : x t (z+1)=false) (v : x (t+1) z=false) :
    x t (z-1)=false := by
  have h:=law t z
  rw [m,r,v] at h
  apply off
  intro hit
  rw [hit] at h
  exact Bool.noConfusion h

private theorem zero_right (x : Orbit) (law : Law x) (t : Nat) (z : Int)
    (l : x t (z-1)=false) (m : x t z=false) (v : x (t+1) z=false) :
    x t (z+1)=false := by
  have h:=law t z
  rw [l,m,v] at h
  apply off
  intro hit
  rw [hit] at h
  exact Bool.noConfusion h

private theorem cone_white (x : Orbit) (law : Law x) (a r : Nat) (z : Int)
    (clear : ∀w : Int,z-(r:Int)≤w → w≤z+(r:Int) → x a w=false) :
    x (a+r) z=false := by
  induction r generalizing z with
  | zero => simpa only [Nat.add_zero] using clear z (by omega) (by omega)
  | succ r ih =>
    rw [Nat.add_succ,law,
      ih (z-1) (fun w lo hi=>clear w (by omega) (by omega)),
      ih z (fun w lo hi=>clear w (by omega) (by omega)),
      ih (z+1) (fun w lo hi=>clear w (by omega) (by omega))]
    rfl

theorem past (x : Orbit) (law : Law x) (a r : Nat) (z : Int)
    (hit : x (a+r) z=true) :
    ∃w : Int, z-(r:Int)≤w ∧ w≤z+(r:Int) ∧ x a w=true := by
  apply Classical.byContradiction
  intro no
  have h:=cone_white x law a r z (fun w lo hi=>off _ (fun h=>no ⟨w,lo,hi,h⟩))
  exact Bool.noConfusion (hit.symm.trans h)

private theorem white_east (x : Orbit) (law : Law x) (t r : Nat) (z : Int)
    (strip : ∀s : Nat,t≤s → s≤t+r →
      x s (z+(r:Int))=false ∧ x s (z+(r:Int)+1)=false) : x t z=false := by
  induction r with
  | zero => simpa using (strip t (by omega) (by omega)).1
  | succ r ih =>
    apply ih
    intro s lo hi
    let y:=z+((r+1:Nat):Int)
    have a : x s y=false ∧ x s (y+1)=false:=strip s lo (by omega)
    have b : x (s+1) y=false:=(strip (s+1) (by omega) (by omega)).1
    have c:=zero_left x law s y a.1 a.2 b
    rw [show z+(r:Int)=y-1 by dsimp [y]; omega,
        show y-1+1=y by omega]
    exact ⟨c,a.1⟩

private theorem white_west (x : Orbit) (law : Law x) (t r : Nat) (z : Int)
    (strip : ∀s : Nat,t≤s → s≤t+r →
      x s (z-(r:Int))=false ∧ x s (z-(r:Int)-1)=false) : x t z=false := by
  induction r with
  | zero => simpa using (strip t (by omega) (by omega)).1
  | succ r ih =>
    apply ih
    intro s lo hi
    let y:=z-((r+1:Nat):Int)
    have a : x s y=false ∧ x s (y-1)=false:=strip s lo (by omega)
    have b : x (s+1) y=false:=(strip (s+1) (by omega) (by omega)).1
    have c:=zero_right x law s y a.2 a.1 b
    rw [show z-(r:Int)=y+1 by dsimp [y]; omega,
        show y+1-1=y by omega]
    exact ⟨c,a.1⟩

theorem east (x : Orbit) (law : Law x) (t r : Nat) (z : Int) (hit : x t z=true) :
    ∃s : Nat,t≤s ∧ s≤t+r ∧ (x s (z+(r:Int))=true ∨ x s (z+(r:Int)+1)=true) := by
  apply Classical.byContradiction
  intro no
  have h:=white_east x law t r z (fun s lo hi=>
    ⟨off _ (fun h=>no ⟨s,lo,hi,Or.inl h⟩),off _ (fun h=>no ⟨s,lo,hi,Or.inr h⟩)⟩)
  exact Bool.noConfusion (hit.symm.trans h)

theorem west (x : Orbit) (law : Law x) (t r : Nat) (z : Int) (hit : x t z=true) :
    ∃s : Nat,t≤s ∧ s≤t+r ∧ (x s (z-(r:Int))=true ∨ x s (z-(r:Int)-1)=true) := by
  apply Classical.byContradiction
  intro no
  have h:=white_west x law t r z (fun s lo hi=>
    ⟨off _ (fun h=>no ⟨s,lo,hi,Or.inl h⟩),off _ (fun h=>no ⟨s,lo,hi,Or.inr h⟩)⟩)
  exact Bool.noConfusion (hit.symm.trans h)

end Rule30BlackWitness
#print axioms Rule30BlackWitness.past
#print axioms Rule30BlackWitness.east
#print axioms Rule30BlackWitness.west
