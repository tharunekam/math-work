import OddDiameterChords

namespace Erdos132.OddDiameterChains
open OddDiameterChords

private theorem neg_neg {x y z : ℝ} (xy : x*y<0) (yz : y*z<0) : 0<x*z := by
  rcases mul_neg_iff.mp xy with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> rcases mul_neg_iff.mp yz with ⟨hy',hz⟩ | ⟨hy',hz⟩
  all_goals first | exact mul_pos hx hz | exact mul_pos_of_neg_of_neg hx hz | linarith

private theorem pos_neg {x y z : ℝ} (xy : 0<x*y) (yz : y*z<0) : x*z<0 := by
  rcases mul_pos_iff.mp xy with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> rcases mul_neg_iff.mp yz with ⟨hy',hz⟩ | ⟨hy',hz⟩
  all_goals first | exact mul_neg_of_pos_of_neg hx hz | exact mul_neg_of_neg_of_pos hx hz | linarith

theorem sign_strip (T : ℝ) (f : Nat → ℝ) (r : Nat) (start : T*f 0<0)
    (flip : ∀ i, i+1<r → f i*f (i+1)<0) (j : Nat) (hj : j<r) :
    if j%2=0 then T*f j<0 else 0<T*f j := by
  induction j with
  | zero => simpa using start
  | succ j ih =>
    have prev := ih (by omega)
    by_cases h : j%2=0
    · rw [if_pos h] at prev
      rw [if_neg (by omega : ¬(j+1)%2=0)]
      exact neg_neg prev (flip j hj)
    · rw [if_neg h] at prev
      rw [if_pos (by omega : (j+1)%2=0)]
      exact pos_neg prev (flip j hj)

/-- Along an odd diameter cycle with r+3 sites, r is even. The two boundary
diameter edges separate every consecutive pair down their respective paths. -/
theorem alternating_bisectors (u v : Point) (x : Nat → Point) (r : Nat)
    (even : r%2=0) (balance : q u=q v)
    (start : det u v*det u (x 0)<0) (finish : det v (x (r-1))*det v u<0)
    (sa : ∀ i, i+1<r → det u (x i)*det u (x (i+1))<0)
    (sb : ∀ i, i+1<r → det v (x i)*det v (x (i+1))<0)
    (j : Nat) (bound : j<r) :
    if j%2=0 then sq (x j) u<sq (x j) v else sq (x j) v<sq (x j) u := by
  have A := sign_strip (det u v) (fun i => det u (x i)) r start sa j bound
  let f := fun i => det v (x (r-1-i))
  have initial : det v u*f 0<0 := by simpa only [f,Nat.sub_zero,mul_comm] using finish
  have backwards (i : Nat) (hi : i+1<r) : f i*f (i+1)<0 := by
    let t := r-1-(i+1)
    have h := sb t (by dsimp [t]; omega)
    have eq : t+1=r-1-i := by dsimp [t]; omega
    rw [eq,mul_comm] at h
    exact h
  have B := sign_strip (det v u) f r initial backwards (r-1-j) (by omega)
  have endIndex : r-1-(r-1-j)=j := by omega
  have rev : det v u = -det u v := by unfold det; ring
  simp only [f,endIndex,rev] at B
  by_cases h : j%2=0
  · rw [if_pos h] at A ⊢
    rw [if_neg (by omega : ¬(r-1-j)%2=0)] at B
    apply comparison v u (x j) balance.symm
    rw [rev]
    nlinarith only [A,B]
  · rw [if_neg h] at A ⊢
    rw [if_pos (by omega : (r-1-j)%2=0)] at B
    apply comparison u v (x j) balance
    nlinarith only [A,B]

end Erdos132.OddDiameterChains
#print axioms Erdos132.OddDiameterChains.sign_strip
#print axioms Erdos132.OddDiameterChains.alternating_bisectors
