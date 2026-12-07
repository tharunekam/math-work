import CubicPair

namespace W9061577.AffineLines

open W9061577.DifferenceValues W9061577.LocalFieldValues

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- X³−X plus any nonconstant polynomial of degree at most three covers the whole field. -/
theorem cubic_complement (n a b c d : K) (hn : a≠0 ∨ b≠0 ∨ c≠0)
    (h2 : (2:K)≠0) (h3 : (3:K)≠0) :
    ∃ z x : K, f z+(a*x^3+b*x^2+c*x+d)=n := by
  by_cases ha : a=0
  · subst a
    by_cases hb : b=0
    · subst b
      have hc : c≠0 := by simpa using hn
      refine ⟨0,(n-d)/c,?_⟩
      have hq : ((n-d)/c)*c=n-d := div_mul_cancel₀ _ hc
      unfold f
      linear_combination hq
    · let t := -c/(2*b)
      have ht : 2*b*t = -c := by dsimp [t]; field_simp [h2,hb]
      let D := b*t^2+c*t+d
      obtain ⟨z,x,h⟩ := cubic_square_exists (n-D) b hb h3
      refine ⟨z,x+t,?_⟩
      dsimp [D] at h
      unfold f
      linear_combination h + x*ht
  · let t := -b/(3*a)
    have ht : 3*a*t = -b := by dsimp [t]; field_simp [h3,ha]
    let B := 3*a*t^2+2*b*t+c
    let D := a*t^3+b*t^2+c*t+d
    obtain ⟨z,x,h⟩ := cubic_plus_cubic (n-D) a B ha h2 h3
    refine ⟨z,x+t,?_⟩
    dsimp [B,D] at h
    linear_combination h + x^2*ht

theorem normalized_line (n l d : K) (h2 : (2:K)≠0) (h3 : (3:K)≠0)
    (h : l≠-1 ∨ d≠0) : ∃ z x : K, f z+f x+f (l*x+d)=n := by
  have hc : 1+l^3≠0 ∨ 3*l^2*d≠0 ∨ 3*l*d^2-1-l≠0 := by
    by_contra! he
    obtain ⟨ha,hb,hc⟩ := he
    have hl : l≠0 := by intro h0; simp [h0] at ha
    have hd : d=0 := (mul_eq_zero.mp hb).resolve_left (mul_ne_zero h3 (pow_ne_zero 2 hl))
    rw [hd] at hc
    have hl' : l=-1 := by linear_combination -hc
    exact h.elim (fun v => v hl') (fun v => v hd)
  obtain ⟨z,x,hx⟩ := cubic_complement n (1+l^3) (3*l^2*d) (3*l*d^2-1-l) (d^3-d) hc h2 h3
  refine ⟨z,x,?_⟩
  unfold f at *
  linear_combination hx

private theorem line_first (n u v A B : K) (hu : u≠0) (h2 : (2:K)≠0) (h3 : (3:K)≠0)
    (h : u+v≠0 ∨ A+B≠0) : ∃ z t : K, f z+f (A+u*t)+f (B+v*t)=n := by
  let l:=v/u
  let d:=B-l*A
  have hl : l*u=v := div_mul_cancel₀ _ hu
  have hnd : l≠-1 ∨ d≠0 := by
    by_contra! hh
    obtain ⟨h1,h0⟩ := hh
    rw [h1] at hl
    change B-l*A=0 at h0
    rw [h1] at h0
    exact h.elim (fun x => x (by linear_combination -hl)) (fun x => x (by linear_combination h0))
  obtain ⟨z,x,hw⟩ := normalized_line n l d h2 h3 hnd
  let t:K := (x-A)/u
  have ht : t*u=x-A := div_mul_cancel₀ _ hu
  have hA : A+u*t=x := by linear_combination ht
  have hB : B+v*t=l*x+d := by dsimp only [d]; linear_combination -t*hl + l*ht
  exact ⟨z,t,by simpa [hA,hB] using hw⟩

/-- On any nonconstant affine line in the first two coordinates the unique exceptional
direction and offset are the exact cancellation x+y=0. -/
theorem line_field_iff (n u v A B : K) (hs : u≠0 ∨ v≠0)
    (h2 : (2:K)≠0) (h3 : (3:K)≠0) :
    (∃ z t : K, f z+f (A+u*t)+f (B+v*t)=n) ↔ u+v≠0 ∨ A+B≠0 ∨ ∃ z : K,f z=n := by
  constructor
  · rintro ⟨z,t,h⟩
    by_cases hU : u+v=0
    · by_cases hA : A+B=0
      · right; right
        have hv : v=-u := by linear_combination hU
        have hb : B=-A := by linear_combination hA
        refine ⟨z,?_⟩
        rw [hv,hb] at h
        unfold f at *
        linear_combination h
      · exact Or.inr (Or.inl hA)
    · exact Or.inl hU
  · intro h
    by_cases hbad : u+v≠0 ∨ A+B≠0
    · rcases hs with hu|hv
      · exact line_first n u v A B hu h2 h3 hbad
      · have h' : v+u≠0 ∨ B+A≠0 := by simpa only [add_comm v u, add_comm B A] using hbad
        obtain ⟨z,t,ht⟩ := line_first n v u B A hv h2 h3 h'
        exact ⟨z,t,by linear_combination ht⟩
    · push_neg at hbad
      obtain ⟨hU,hA⟩ := hbad
      obtain ⟨z,hz⟩ : ∃ z : K,f z=n := by simpa [hU,hA] using h
      have hb : B=-A := by linear_combination hA
      exact ⟨z,0,by rw [hb]; unfold f at *; linear_combination hz⟩

end W9061577.AffineLines
