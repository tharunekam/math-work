import CubicPowerFreezing

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

private theorem derivative_with_remaining_length (f : ℕ → ℝ) {A R : ℕ}
    (pos : 1 ≤ A) (fits : 8*A^2 ≤ R)
    (large : (R:ℝ)/(A:ℝ) ≤ ‖∑ n ∈ Icc 1 R, recurPhase (f n)‖) :
    ∃ d ∈ Icc 1 (8*A^2-1), ((R-d:ℕ):ℝ)/(4*(A:ℝ)^2) ≤
      ‖∑ n ∈ Icc 1 (R-d), recurPhase (f (n+d)-f n)‖ := by
  obtain ⟨d,hd,h⟩ := extract_phase_derivative f pos fits large
  refine ⟨d,hd,le_trans ?_ h⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.sub_le R d

private theorem thrice_differenced_quartic (α : ℝ) (h d e g M : ℕ) :
    let f : ℕ → ℝ := fun n => (h:ℝ)*(α*(n:ℝ)^4)
    let fd : ℕ → ℝ := fun n => f (n+d)-f n
    let fe : ℕ → ℝ := fun n => fd (n+e)-fd n
    ‖∑ n ∈ Icc 1 M, recurPhase (fe (n+g)-fe n)‖ =
      ‖∑ n ∈ range M, recurPhase ((n:ℝ)*(((24*h*d*e*g:ℕ):ℝ)*α))‖ := by
  intro f fd fe
  let v := ((24*h*d*e*g:ℕ):ℝ)*α
  let c := 12*(h:ℝ)*α*(d:ℝ)*(e:ℝ)*(g:ℝ)*((d:ℝ)+(e:ℝ)+(g:ℝ))
  have expand : ∀ n:ℕ, fe (n+g)-fe n = (n:ℝ)*v+c := by
    intro n
    dsimp [fe,fd,f,v,c]
    push_cast
    ring
  simp_rw [expand]
  exact norm_linear_phase_translated_Icc v c M

/-- Three actual overlap differences yield an explicit positive fourth-power
recurrence for every real coefficient. -/
theorem quartic_recurrence_bounded (α : ℝ) (Q : ℕ) (q1 : 1 ≤ Q) :
    ∃ (r : ℕ) (z : ℤ), 1 ≤ r ∧ r ≤ Q^313 ∧
      |α*(r:ℝ)^4-(z:ℝ)| ≤ (Q:ℝ)⁻¹ := by
  rcases eq_or_lt_of_le q1 with rfl | q2
  · refine ⟨1,round α,le_rfl,by norm_num,?_⟩
    have close := abs_sub_round α
    simp only [Nat.cast_one, one_pow, mul_one, inv_one]
    linarith
  have hQ : 2 ≤ Q := q2
  have qp : 0 < Q := by omega
  let H := Q^2
  let A := 4*H
  let B := 4*A^2
  let C := 4*B^2
  let D := 8*A^2
  let E := 8*B^2
  let F := 8*C^2
  let V := 24*H*D*E*F
  let R := 16*C^2*V^3*Q
  have hp : 0<H := pow_pos qp 2
  have ap : 0<A := Nat.mul_pos (by decide) hp
  have bp : 0<B := Nat.mul_pos (by decide) (pow_pos ap 2)
  have cp : 0<C := Nat.mul_pos (by decide) (pow_pos bp 2)
  have dp : 0<D := Nat.mul_pos (by decide) (pow_pos ap 2)
  have ep : 0<E := Nat.mul_pos (by decide) (pow_pos bp 2)
  have fp : 0<F := Nat.mul_pos (by decide) (pow_pos cp 2)
  have vp : 0<V := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hp) dp) ep) fp
  have rp : 0<R := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos cp 2)) (pow_pos vp 3)) qp
  have vcap : V ≤ 2^58*Q^30 := by dsimp [V,F,E,D,C,B,A,H]; ring_nf; omega
  have rcap : R ≤ Q^313 := by
    have eqR : R = 2^32*Q^16*V^3*Q := by dsimp [R,C,B,A,H]; ring
    have v3 := Nat.pow_le_pow_left vcap 3
    calc
      R = 2^32*Q^16*V^3*Q := eqR
      _ ≤ 2^32*Q^16*(2^58*Q^30)^3*Q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ v3)
      _ = 2^206*Q^107 := by ring
      _ ≤ Q^206*Q^107 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ 206)
      _ = Q^313 := by rw [← pow_add]
  have dV : D≤V := by
    have one : 1≤24*H*E*F := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hp) ep) fp
    calc D=D*1 := (mul_one _).symm
         _≤D*(24*H*E*F) := Nat.mul_le_mul_left _ one
         _=V := by dsimp [V];ring
  have eV : E≤V := by
    have one : 1≤24*H*D*F := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hp) dp) fp
    calc E=E*1 := (mul_one _).symm
         _≤E*(24*H*D*F) := Nat.mul_le_mul_left _ one
         _=V := by dsimp [V];ring
  have fV : F≤V := by
    have one : 1≤24*H*D*E := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hp) dp) ep
    simpa only [V,one_mul] using Nat.mul_le_mul_right F one
  have eight : 8*V≤R := by
    have one : 1≤C^2*V^2*Q := Nat.mul_pos (Nat.mul_pos (pow_pos cp 2) (pow_pos vp 2)) qp
    have big : 8≤16*(C^2*V^2*Q) := by omega
    calc
      8*V ≤ (16*(C^2*V^2*Q))*V := Nat.mul_le_mul_right V big
      _ = R := by dsimp [R];ring
  by_contra no
  push Not at no
  obtain ⟨h,hh,signal⟩ := positive_harmonic_of_recurrence_failure
    (fun n=>α*(n:ℝ)^4) hQ rp
    (fun n lo hi => (no n (round (α*(n:ℝ)^4)) lo (hi.trans rcap)).le)
  let f : ℕ → ℝ := fun n => (h:ℝ)*(α*(n:ℝ)^4)
  have input₁ : (R:ℝ)/(A:ℝ) ≤ ‖∑ n ∈ Icc 1 R, recurPhase (f n)‖ := by
    simpa only [f,A,H,Nat.cast_mul,Nat.cast_ofNat] using signal
  obtain ⟨d,hd,h₁⟩ := derivative_with_remaining_length f ap (show D≤R by omega) input₁
  rw [Finset.mem_Icc] at hh hd
  have dc : d≤D := by dsimp [D];omega
  let fd : ℕ → ℝ := fun n => f (n+d)-f n
  let M₁ := R-d
  have input₂ : (M₁:ℝ)/(B:ℝ) ≤ ‖∑ n ∈ Icc 1 M₁, recurPhase (fd n)‖ := by
    simpa only [M₁,B,fd,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using h₁
  obtain ⟨e,he,h₂⟩ := derivative_with_remaining_length fd bp (show E≤M₁ by dsimp [M₁];omega) input₂
  rw [Finset.mem_Icc] at he
  have ec : e≤E := by dsimp [E];omega
  let fe : ℕ → ℝ := fun n => fd (n+e)-fd n
  let M₂ := M₁-e
  have input₃ : (M₂:ℝ)/(C:ℝ) ≤ ‖∑ n ∈ Icc 1 M₂, recurPhase (fe n)‖ := by
    simpa only [M₂,C,fe,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using h₂
  obtain ⟨g,hg,h₃⟩ := derivative_with_remaining_length fe cp (show F≤M₂ by dsimp [M₂,M₁];omega) input₃
  rw [Finset.mem_Icc] at hg
  have gc : g≤F := by dsimp [F];omega
  let M₃ := M₂-g
  have mass : R≤M₃+M₃ := by dsimp [M₃,M₂,M₁];omega
  let v := 24*h*d*e*g
  have hc : h≤H := by dsimp [H];omega
  have vr : 1≤v := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hh.1) hd.1) he.1) hg.1
  have vV : v≤V := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 24 hc) dc) ec) gc
  let z := round ((v:ℝ)*α)
  let δ : ℝ := |(v:ℝ)*α-(z:ℝ)|
  have shrink : (v:ℝ)^3*δ≤(Q:ℝ)⁻¹ := by
    by_cases zero : δ=0
    · rw [zero,mul_zero];positivity
    have nn : 0≤δ := abs_nonneg _
    have pos : 0<δ := lt_of_le_of_ne nn (Ne.symm zero)
    have geom := geom_phase_le (t:=(v:ℝ)*α) pos (le_refl δ) M₃
    have iden := thrice_differenced_quartic α h d e g M₃
    have ml : (M₃:ℝ)/(4*(C:ℝ)^2)≤(2*δ)⁻¹ := (h₃.trans_eq iden).trans geom
    have qr : (0:ℝ)<Q := by exact_mod_cast qp
    have cr : (0:ℝ)<C := by exact_mod_cast cp
    have mr : (R:ℝ)≤(M₃:ℝ)+(M₃:ℝ) := by exact_mod_cast mass
    have scaled := (div_le_div_iff₀ (show 0<4*(C:ℝ)^2 by positivity) (show 0<2*δ by positivity)).mp
      (show (M₃:ℝ)/(4*(C:ℝ)^2)≤1/(2*δ) by simpa only [one_div] using ml)
    have dR : (R:ℝ)*δ≤4*(C:ℝ)^2 := by
      have hmul := mul_le_mul_of_nonneg_right mr nn
      nlinarith only [scaled,hmul]
    have rc : (R:ℝ)=16*(C:ℝ)^2*(V:ℝ)^3*(Q:ℝ) := by simp [R]
    have vc : (v:ℝ)^3≤(V:ℝ)^3 := by exact_mod_cast Nat.pow_le_pow_left vV 3
    have key : ((V:ℝ)^3*δ)*(Q:ℝ)≤1 := by
      apply le_of_not_gt
      intro contra
      have mult := mul_lt_mul_of_pos_left contra (show 0<16*(C:ℝ)^2 by positivity)
      rw [rc] at dR
      nlinarith only [dR,mult,sq_pos_of_pos cr]
    calc
      (v:ℝ)^3*δ ≤ (V:ℝ)^3*δ := mul_le_mul_of_nonneg_right vc nn
      _ ≤ (Q:ℝ)⁻¹ := by rw [← one_div];exact (le_div_iff₀ qr).mpr key
  have bad := no v ((v:ℤ)^3*z) vr ((show v≤R by omega).trans rcap)
  have eq : |α*(v:ℝ)^4-(((v:ℤ)^3*z:ℤ):ℝ)|=(v:ℝ)^3*δ := by
    have t : α*(v:ℝ)^4-(((v:ℤ)^3*z:ℤ):ℝ)=(v:ℝ)^3*((v:ℝ)*α-(z:ℝ)) := by push_cast;ring
    rw [t,abs_mul,abs_of_nonneg (show 0≤(v:ℝ)^3 by positivity)]
  rw [eq] at bad
  exact (not_lt_of_ge shrink) bad

/-- An exact partition into long ordinary progressions on which the
entire real quartic phase is uniformly close to one unit complex constant. -/
theorem freeze_quartic (f : Polynomial ℝ) (hf : f.natDegree≤4) (ε : ℝ) (hε : 0<ε)
    (unit : ε≤1) (N : ℕ) (large : 2/ε≤(N:ℝ)^E138Regularity.CubicFreezing.powerBudget 4) :
    E138Regularity.CubicFreezing.Partition N (fun b r m =>
      (N:ℝ)^E138Regularity.CubicFreezing.powerBudget 4≤(m:ℝ) ∧
      ∃ w:ℂ, ‖w‖=1 ∧ ∀ j, j<m →
        ‖E138Regularity.CubicFreezing.phase (f.eval ((b+j*r:ℕ):ℝ))-w‖≤ε) := by
  apply E138Regularity.CubicFreezing.freeze_succ (Pt:=E138Regularity.CubicFreezing.Partition)
    (ph:=E138Regularity.CubicFreezing.phase) (cx:=E138Regularity.CubicFreezing.powerBudget)
    (fun _ _=>Iff.rfl) (fun _=>rfl) (fun _=>rfl) 3 ?_
    freeze_cubic f hf ε hε unit N large
  intro α Q hQ
  obtain ⟨r,z,pos,cap,err⟩ := quartic_recurrence_bounded α Q hQ
  exact ⟨r,z,pos,cap.trans (Nat.pow_le_pow_right (by omega) (by norm_num)),err⟩

end E138Regularity.Higher
