import DyadicBand

namespace Rule30TriangleLog
open Rule30TriangleBand

private theorem no_three_white (n : Nat) :
    ether n=true ∨ ether (n+1)=true ∨ ether (n+2)=true := by
  unfold ether
  simp only [decide_eq_true_eq]
  omega

theorem white_forces_window (u : Nat → Nat → Bool)
    (law : ∀ t j, u (t+1) (j+2)=FourStrip.rule (u t j) (u t (j+1)) (u t (j+2)))
    (t R j : Nat) (lo : 4≤j) (hi : j≤6)
    (off : ∀d, d≤2 → u (t+d) (R+j)=false) : defect (u t) R≠0 := by
  intro clean
  have block (i : Nat) (le : i≤0) : defect (u t) (R+i)=0 := by
    have hz : i=0 := by omega
    simpa [hz] using clean
  obtain ⟨p,_,spatial⟩:=band_phase (u t) R 0 block
  have on (d : Nat) (hd : d≤2) : ether (p+j+d)=false := by
    let k:=j-2*d
    have index : k+2*d=j := by dsimp [k]; omega
    have h:=moving_patch u law t R 6 p spatial d k (by omega)
    rw [show R+k+2*d=R+j by omega,off d hd,show p+k+3*d=p+j+d by omega] at h
    exact h.symm
  have z : ether (p+j)=false := by simpa using on 0 (by decide)
  have o:=on 1 (by decide)
  have two:=on 2 (by decide)
  rcases no_three_white (p+j) with h|h|h
  · rw [z] at h; contradiction
  · rw [o] at h; contradiction
  · rw [two] at h; contradiction

theorem white_forces_three (u : Nat → Nat → Bool)
    (law : ∀ t j, u (t+1) (j+2)=FourStrip.rule (u t j) (u t (j+1)) (u t (j+2)))
    (t k : Nat) (off : ∀d, d≤2 → u (t+d) (k+6)=false) :
    ∀i, i<3 → defect (u t) (k+i)≠0 := by
  intro i hi
  apply white_forces_window u law t (k+i) (6-i) (by omega) (by omega)
  intro d hd
  rw [show k+i+(6-i)=k+6 by omega]
  exact off d hd

end Rule30TriangleLog
#print axioms Rule30TriangleLog.white_forces_window
#print axioms Rule30TriangleLog.white_forces_three
