import Mathlib

namespace W9061577.PairMinus96

def form {R : Type*} [CommRing R] (s t : R) : R :=
  -14*s^4-32*s^3*t+336*s^2*t^2-2768*s*t^3-910*t^4

def covariant (s t : ℤ) : ℤ :=
  488448*s^4-11676672*s^3*t-8296704*s^2*t^2-53028864*s*t^3+305178624*t^4

private def cubic (a b c d s t : ℤ) := a*s^3+b*s^2*t+c*s*t^2+d*t^3

private theorem denominator (s t : ℤ) (w : ℕ) (hc : IsCoprime s t)
    (hw : form s t = (w : ℤ)^2) (hd : form s t ∣ covariant s t) :
    w^2 ∣ 60973016959989504 := by
  obtain ⟨z,hz⟩ := hd
  have hA : 60973016959989504*s^7 =
      form s t*(cubic (-3977387495932032) (-2283073467475968) (-12269305996028928) 88711481868263424 s t) + covariant s t*(cubic 10829386172 (-67127387404) 814001265983 264525239160 s t) := by
    unfold form covariant cubic
    ring
  have hB : 60973016959989504*t^7 =
      form s t*(cubic (-5179855427712) (-433480983552) (-678231203328) 28477495296 t s) + covariant s t*(cubic 184348916 (-16241288) 1938527 816228 t s) := by
    unfold form covariant cubic
    ring
  rw [hz,hw] at hA hB
  have hp : IsCoprime (s^7) (t^7) := hc.pow
  obtain ⟨u,v,hu⟩ := hp
  have hz' : (w : ℤ)^2 ∣ 60973016959989504 := by
    refine ⟨u*((cubic (-3977387495932032) (-2283073467475968) (-12269305996028928) 88711481868263424 s t) + z*(cubic 10829386172 (-67127387404) 814001265983 264525239160 s t)) +
      v*((cubic (-5179855427712) (-433480983552) (-678231203328) 28477495296 t s) + z*(cubic 184348916 (-16241288) 1938527 816228 t s)), ?_⟩
    linear_combination u*hA + v*hB - 60973016959989504*hu
  exact_mod_cast hz'

private theorem strip (p n w : ℕ) (hp : p.Prime) (hn : ¬p^2 ∣ p*n)
    (h : w^2 ∣ p*n) : w^2 ∣ n := by
  have hnot : ¬p ∣ w^2 := by
    intro hpow
    have hv := hp.dvd_of_dvd_pow hpow
    have hh : p^2 ∣ w^2 := by simpa only [pow_two] using Nat.mul_dvd_mul hv hv
    exact hn (hh.trans h)
  obtain ⟨c,hc⟩ := h
  have hm : p ∣ w^2*c := by
    rw [← hc]
    exact dvd_mul_right p n
  obtain ⟨u,hu⟩ := (hp.dvd_mul.mp hm).resolve_left hnot
  apply Nat.dvd_of_mul_dvd_mul_left hp.pos
  refine ⟨u,?_⟩
  rw [hc,hu]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem eight : ∀ s t u v : ZMod 8, u*s+v*t=1 → form s t ≠ 0 := by decide

private theorem three : ∀ s t u v : ZMod 3, u*s+v*t=1 → form s t ≠ 0 := by decide
private theorem two : ∀ s t : ZMod 2, form s t ≠ 1 := by decide
private theorem five : ∀ s t : ZMod 5, form s t ≠ 4 := by decide

private theorem small : ∀ i : Fin 49, i.val^2 ∣ 2304 →
    (i.val : ZMod 8)^2 ≠ 0 → (i.val : ZMod 3)^2 ≠ 0 →
    (i.val : ZMod 2)^2 ≠ 1 → (i.val : ZMod 5)^2 ≠ 4 → False := by decide

set_option maxHeartbeats 5000000 in
theorem third_class_impossible (s t : ℤ) (w : ℕ) (hc : IsCoprime s t)
    (hw : form s t = (w : ℤ)^2) (hd : form s t ∣ covariant s t) : False := by
  have hN := denominator s t w hc hw hd
  have h1 : w^2 ∣ 2651000737390848 := strip 23 2651000737390848 w (by norm_num) (by decide) (by convert hN using 1)
  have h2 : w^2 ∣ 27329904509184 := strip 97 27329904509184 w (by norm_num) (by decide) (by convert h1 using 1)
  have h3 : w^2 ∣ 11168739072 := strip 2447 11168739072 w (by norm_num) (by decide) (by convert h2 using 1)
  have h4 : w^2 ∣ 2304 := strip 4847543 2304 w (by norm_num) (by decide) (by convert h3 using 1)
  have hlim := Nat.le_of_dvd (by decide : 0 < 2304) h4
  have h49 : w < 49 := by nlinarith
  obtain ⟨u,v,hu⟩ := hc
  have cw (q : ℕ) [NeZero q] : form (s : ZMod q) (t : ZMod q) = (w : ZMod q)^2 := by
    have h := congrArg (Int.castRingHom (ZMod q)) hw
    simpa [form] using h
  have cu (q : ℕ) [NeZero q] : (u : ZMod q)*s + (v : ZMod q)*t = 1 := by
    have h := congrArg (Int.castRingHom (ZMod q)) hu
    simpa using h
  apply small ⟨w,h49⟩ h4
  · simpa only [← cw 8] using eight s t u v (cu 8)
  · simpa only [← cw 3] using three s t u v (cu 3)
  · simpa only [← cw 2] using two s t
  · simpa only [← cw 5] using five s t

end W9061577.PairMinus96
