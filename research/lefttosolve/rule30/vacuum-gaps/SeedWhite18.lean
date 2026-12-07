import WhiteGap
import EdgeMarkers

/-! Two recurring left-edge black pairs bound white runs in the true single-seed orbit. -/
namespace Rule30WhiteGap
open Rule30WhiteProfile

theorem one_pair (d m : Nat) (u : pattern d (m+1)=true)
    (v : pattern d ((m+1)+1)=true) : m=d := by
  by_cases md : m=d
  · exact md
  have rise : d<m ∧ m%2=1 := by simpa [pattern,md] using u
  have ne : m+1≠d := by omega
  have even : (m+1)%2≠1 := by omega
  simp [pattern,ne,even] at v

theorem white_run_le_sub_eighteen (x : Nat → Int → Bool) (u : correct x) (h : single x)
    (a n : Nat) (ha : 33≤a) (zeros : ∀k<n, x (a+k) 0=false) : n≤a-18 := by
  by_cases len : n≤a-18
  · exact len
  have zero : x a 0=false := zeros 0 (by omega)
  obtain ⟨d,_,front⟩ := first_on (fun i : Nat => x a (i:Int)) a (edges x u h a).2
  have pos : 0<d := by
    by_cases eq : d=0
    · subst d
      have b : x a 0=true := front.2
      rw [b] at zero
      contradiction
    · omega
  obtain ⟨j,k,hj,hjk,_,hk,p₁,p₂,p₃,p₄⟩ := Rule30EdgeMarkers.orbit_marks x h u a ha
  have locate (i : Nat) (lo : 18≤i) (hi : i<30)
      (b : x a ((i:Int)-(a:Int))=true) (c : x a ((i:Int)+1-(a:Int))=true) :
      a-(i+1)=d := by
    let m := a-(i+1)
    have fy := forced_initial x u pos front zeros m (by dsimp [m]; omega)
    have fx := forced_initial x u pos front zeros (m+1) (by dsimp [m]; omega)
    have l₁ : -(m:Int)=(i:Int)+1-(a:Int) := by dsimp [m]; omega
    have l₂ : -((m+1:Nat):Int)=(i:Int)-(a:Int) := by dsimp [m]; omega
    rw [l₁,c] at fy
    rw [l₂,b] at fx
    exact one_pair d m fy.symm fx.symm
  have e₁ := locate j hj (by omega) p₁ p₂
  have e₂ := locate k (by omega) hk p₃ p₄
  omega

end Rule30WhiteGap
#print axioms Rule30WhiteGap.one_pair
#print axioms Rule30WhiteGap.white_run_le_sub_eighteen
