import Init

namespace NegativePell

theorem tooClose (w s : Int) (hw : 0≤w) (hs : 0<s)
    (hne : w^2≠s^2) (hl : 1-2*s<w^2-s^2) (hu : w^2-s^2<2*s+1) : False := by
  by_cases h : w<s
  · have p:=Int.mul_nonneg (by omega : 0≤s-1-w) (by omega : 0≤s-1+w)
    grind
  · by_cases z : w=s
    · subst w; exact hne rfl
    · have p:=Int.mul_nonneg (by omega : 0≤w-s-1) (by omega : 0≤w+s+1)
      grind

theorem scaledGap (w s L N e : Int) (hw : 0≤w) (hL : 0<L) (hs : 0<s)
    (he : L^2*N-s^2=e) (hn : e≠0) (hl : 1-2*s<e) (hu : e<2*s+1) : N≠w^2 := by
  intro h; subst N
  have p:=Int.mul_nonneg (by omega : 0≤L) hw
  apply tooClose (L*w) s p hs
  · grind only
  · grind
  · grind

theorem offSquare (u v : Int) (hu : 1≤u) (hv : 0≤v) : v^2 ≠ 4*u^2+4 := by
  intro h; apply tooClose v (2*u) hv (by omega)
  · grind only
  · grind
  · grind

theorem oddScaled (q w N : Int) (h : ∃ k:Int, q=2*k+1) : 64*N≠(4*w-q)^2 := by
  obtain ⟨k,rfl⟩:=h
  intro eq
  have id : (4*w-(2*k+1))^2=2*(8*w^2-8*w*k-4*w+2*k^2+2*k)+1 := by grind only
  omega

theorem middleGap (M N R a w : Int) (hw : 0≤w) (hm : 1≤M) (hr : 3≤R)
    (hl : R≤M+1) (ha : a=1 ∨ a=3) (id : 2*(M^2-N)=R-a)
    (pos : a<R) : N≠w^2 := by
  apply scaledGap w M 1 N (N-M^2) hw (by decide) (by omega) (by grind only)
  · omega
  · omega
  · omega

theorem firstCorrection (M L U W N w sign : Int) (hw : 0≤w)
    (hm : 2*L≤M) (hl : 1≤L) (hu : 1≤U) (hW : W=2*U^2+1)
    (hz : 2*W≤M) (hs : L^2≤M) (he : sign=1 ∨ sign= -1)
    (id : 4*N-(2*M-L)^2=2*sign*W-L^2+4-2*sign) : N≠w^2 := by
  have hLL:=Int.mul_nonneg (show 0≤L by omega) (show 0≤L by omega)
  have hL0 : 0≤L^2 := by grind only
  have hUU:=Int.mul_nonneg (show 0≤U by omega) (show 0≤U by omega)
  have hU0 : 0≤U^2 := by grind only
  have hw0 : 1≤W := by omega
  rcases he with e|e <;> subst sign
  · have z:=offSquare U L hu (by omega)
    apply scaledGap w (2*M-L) 2 N (2*W-L^2+2) hw (by decide) (by omega) (by grind only)
    · grind only
    · omega
    · omega
  · have hU := Int.mul_nonneg (by omega : 0≤U-1) (by omega : 0≤U+1)
    have hL := Int.mul_nonneg (by omega : 0≤L-1) (by omega : 0≤L+1)
    apply scaledGap w (2*M-L) 2 N (-2*W-L^2+6) hw (by decide) (by omega) (by grind only)
    · grind
    · omega
    · have : 1≤L^2 := by grind
      omega

theorem secondCorrection (M L V T W J N w e : Int) (hw : 0≤w)
    (hv : 1≤V) (hm : 34≤M) (hL : 4*L≤M) (hV : 4*V≤M)
    (hh : V^2≤M) (ht : 2*T≤M) (hW : 5*W≤T)
    (htlo : 17≤T) (hwlo : 3≤W) (hj : 0≤J ∧ J≤M)
    (he : e=1 ∨ e= -1) (hodd : e=1 → ∃ k:Int,V=2*k+1)
    (id : 64*N-(8*M-4*L-V)^2=8*e*T+28*e*W-4*J-V^2-8*e+32*(2-e)) : N≠w^2 := by
  have hs : 0<8*M-4*L-V := by omega
  have hv2 := Int.mul_nonneg (by omega : 0≤V) (by omega : 0≤V)
  have hv0 : 0≤V^2 := by grind
  rcases he with z|z <;> subst e
  · have odd := oddScaled V (2*M-L) N (hodd rfl)
    have odd' : 64*N≠(8*M-4*L-V)^2 := by grind only
    apply scaledGap w (8*M-4*L-V) 8 N (8*T+28*W-4*J-V^2+24) hw (by decide) hs (by grind only)
    · grind only
    · omega
    · omega
  · apply scaledGap w (8*M-4*L-V) 8 N (-8*T-28*W-4*J-V^2+104) hw (by decide) hs (by grind only)
    · omega
    · omega
    · omega

end NegativePell
