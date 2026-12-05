import PellTransport

namespace SixInputs.PellTransport

theorem bezoutSix (t x : Int) :
    12 * (largest t * (1+x) - (1+largest t*x)) -
      (12*t+13) * (middle t * (1+x) - (1+middle t*x)) = 6 := by
  dsimp [largest,middle]
  grind only

theorem squareDvdSix (t x : Int) (g : Nat) (u v w : Int)
    (hu : 1+x = (g:Int)^2*u) (hv : 1+middle t*x = (g:Int)^2*v)
    (hw : 1+largest t*x = (g:Int)^2*w) : (g:Int)^2 ∣ 6 := by
  refine ⟨12*(largest t*u-w)-(12*t+13)*(middle t*u-v),?_⟩
  have h := bezoutSix t x
  rw [hu, hv, hw] at h
  grind only

theorem primitiveConic (t x : Int) (g : Nat) (hg : 0<g) (u v w : Int)
    (hu : 1+x = (g:Int)^2*u) (hv : 1+middle t*x = (g:Int)^2*v)
    (hw : 1+largest t*x = (g:Int)^2*w) : g=1 := by
  obtain ⟨k,hk⟩ := squareDvdSix t x g u v w hu hv hw
  have hNat := congrArg Int.natAbs hk
  have eqn : 6 = (g*g)*k.natAbs := by
    simpa [Int.natAbs_mul,Int.pow_succ,Nat.mul_comm,Nat.mul_left_comm] using hNat
  have hd : g*g ∣ 6 := ⟨k.natAbs,eqn⟩
  have le : g*g ≤ 6 := Nat.le_of_dvd (by decide) hd
  have small : g≤2 := by
    apply Classical.byContradiction
    intro w
    have hi : 3≤g := by omega
    have big := Nat.mul_le_mul hi hi
    omega
  by_cases he : g=2
  · subst g
    omega
  · omega

#print axioms primitiveConic
end SixInputs.PellTransport
