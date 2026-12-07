import CubicDifferenceRecurrence
import CubicFreezing

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

theorem positive_harmonic_of_recurrence_failure (f:ℕ→ℝ) {Q R:ℕ} (qpos:2≤Q) (rpos:1≤R)
    (haway:∀ r,1≤r→r≤R→(Q:ℝ)⁻¹≤|f r-(round (f r):ℝ)|) :
    ∃ h ∈ Icc 1 (Q^2-1), (R:ℝ)/(4*(Q^2:ℕ))≤
      ‖∑ r ∈ Icc 1 R, recurPhase ((h:ℝ)*f r)‖ := by
  set H:ℕ:=Q^2 with hHdef
  have hH_ge4:4≤H := by rw [hHdef]; nlinarith
  have hQR_pos:(0:ℝ)<Q := by exact_mod_cast (show 0<Q by omega)
  have hfejer_ub : ∀ r ∈ Icc 1 R,
      ‖∑ k ∈ range H, recurPhase ((k : ℝ) * (f r))‖ ^ 2 ≤ (H : ℝ) / 4 := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hdist : (Q : ℝ)⁻¹ ≤ |f r - (round (f r) : ℝ)| :=
      haway r hr.1 hr.2
    have hg := geom_phase_le (inv_pos.mpr hQR_pos) hdist H
    have hsq : ‖∑ k ∈ range H, recurPhase ((k : ℝ) * (f r))‖ ^ 2 ≤ ((2 * (Q : ℝ)⁻¹)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hg 2
    have hval : ((2 * (Q : ℝ)⁻¹)⁻¹) ^ 2 = (H : ℝ) / 4 := by
      rw [hHdef]
      push_cast
      field_simp [hQR_pos.ne']
      ring
    linarith
  have hsum_ub : ∑ r ∈ Icc 1 R, ‖∑ k ∈ range H, recurPhase ((k : ℝ) * (f r))‖ ^ 2 ≤
      (R : ℝ) * (H : ℝ) / 4 := by
    calc ∑ r ∈ Icc 1 R, ‖∑ k ∈ range H, recurPhase ((k : ℝ) * (f r))‖ ^ 2
        ≤ ∑ _r ∈ Icc 1 R, ((H : ℝ) / 4) := Finset.sum_le_sum hfejer_ub
      _ = (R : ℝ) * ((H : ℝ) / 4) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : R + 1 - 1 = R := by omega
          rw [this]
      _ = (R : ℝ) * (H : ℝ) / 4 := by ring
  have hsum_id : ∑ r ∈ Icc 1 R, ‖∑ k ∈ range H, recurPhase ((k : ℝ) * (f r))‖ ^ 2 =
      (R : ℝ) * (H : ℝ) +
        2 * ∑ h ∈ Icc 1 (H - 1),
          ((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)).re := by
    have hterm : ∀ r ∈ Icc 1 R,
        ‖∑ k ∈ range H, recurPhase ((k : ℝ) * (f r))‖ ^ 2 =
          (H : ℝ) + 2 * ∑ h ∈ Icc 1 (H - 1),
            ((H - h : ℕ) : ℝ) * (recurPhase ((h : ℝ) * f r)).re := by
      intro r _
      exact fejer_phase_expand H (f r)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul]
    have hRcard : R + 1 - 1 = R := by omega
    rw [hRcard, ← Finset.mul_sum, Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.mul_sum, Complex.re_sum]
  have hexists_h : ∃ h ∈ Icc 1 (H - 1),
      (R : ℝ) / (4 * (H : ℝ)) ≤ ‖∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)‖ := by
    by_contra hsmall
    push Not at hsmall
    have hHR_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hRR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hneg_bound :
        - (2 * ∑ h ∈ Icc 1 (H - 1),
          ((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)).re) ≤
        (R : ℝ) * (H : ℝ) / 2 := by
      have h1 : ∀ h ∈ Icc 1 (H - 1),
          - (((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)).re) ≤
          (H : ℝ) * ((R : ℝ) / (4 * (H : ℝ))) := by
        intro h hh
        have hre : - (∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)).re ≤
            ‖∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)‖ := by
          have := Complex.re_le_norm (- ∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r))
          simpa using this
        have hHh : ((H - h : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H h
        have hnorm_lt := le_of_lt (hsmall h hh)
        have hnonneg : (0 : ℝ) ≤ ((H - h : ℕ) : ℝ) := Nat.cast_nonneg _
        calc - (((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)).re)
            = ((H - h : ℕ) : ℝ) * (- (∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)).re) := by ring
          _ ≤ ((H - h : ℕ) : ℝ) * ‖∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)‖ :=
              mul_le_mul_of_nonneg_left hre hnonneg
          _ ≤ (H : ℝ) * ((R : ℝ) / (4 * (H : ℝ))) :=
              mul_le_mul hHh hnorm_lt (norm_nonneg _) (le_of_lt hHR_pos)
      calc - (2 * ∑ h ∈ Icc 1 (H - 1),
              ((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)).re)
          = 2 * ∑ h ∈ Icc 1 (H - 1),
              (- (((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)).re)) := by
            rw [Finset.sum_neg_distrib]; ring
        _ ≤ 2 * ∑ _h ∈ Icc 1 (H - 1), ((H : ℝ) * ((R : ℝ) / (4 * (H : ℝ)))) := by
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) (by norm_num)
        _ = 2 * (((H - 1 : ℕ) : ℝ) * ((H : ℝ) * ((R : ℝ) / (4 * (H : ℝ))))) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : H - 1 + 1 - 1 = H - 1 := by omega
            rw [this]
        _ ≤ 2 * ((H : ℝ) * ((H : ℝ) * ((R : ℝ) / (4 * (H : ℝ))))) := by
            have hH1 : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
            have hfac : 0 ≤ (H : ℝ) * ((R : ℝ) / (4 * (H : ℝ))) := by positivity
            nlinarith
        _ = (R : ℝ) * (H : ℝ) / 2 := by
            field_simp [hHR_pos.ne']
            ring
    have hRH_pos : 0 < (R : ℝ) * (H : ℝ) := mul_pos hRR_pos hHR_pos
    linarith only [hsum_ub, hsum_id, hneg_bound, hRH_pos]
  exact hexists_h

theorem norm_linear_phase_translated_Icc (t c:ℝ) (M:ℕ) :
    ‖∑ n ∈ Icc 1 M, recurPhase ((n:ℝ)*t+c)‖=
      ‖∑ n ∈ range M, recurPhase ((n:ℝ)*t)‖ := by
  have eq:∑ n ∈ Icc 1 M, recurPhase ((n:ℝ)*t+c)=
      recurPhase (t+c)*∑ n ∈ range M, recurPhase ((n:ℝ)*t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun n _=>n-1) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn
      exact Finset.mem_range.mpr (by omega)
    · intro n hn m hm h
      rw [Finset.mem_Icc] at hn hm
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨i+1,Finset.mem_Icc.mpr (by omega),by omega⟩
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [←recurPhase_add,Nat.cast_sub hn.1,Nat.cast_one]
      congr 1
      ring
  rw [eq,norm_mul,norm_recurPhase,one_mul]

private theorem twiceDifferencedCubic (α:ℝ) (h d e M:ℕ) :
    let f:ℕ→ℝ:=fun n=>(h:ℝ)*(α*(n:ℝ)^3)
    let fd:ℕ→ℝ:=fun n=>f (n+d)-f n
    ‖∑ n ∈ Icc 1 M, recurPhase (fd (n+e)-fd n)‖=
      ‖∑ n ∈ range M, recurPhase ((n:ℝ)*(((6*h*d*e:ℕ):ℝ)*α))‖ := by
  intro f fd
  let t:=((6*h*d*e:ℕ):ℝ)*α
  let c:=3*(h:ℝ)*α*(d:ℝ)*(e:ℝ)*((d:ℝ)+(e:ℝ))
  have eq:∀ n:ℕ,fd (n+e)-fd n=(n:ℝ)*t+c := by
    intro n
    dsimp [fd,f,t,c]
    push_cast
    ring
  simp_rw [eq]
  exact norm_linear_phase_translated_Icc t c M

/-- A completely explicit polynomial recurrence for scalar cubic monomials.
The two derivative steps use the interval supports without wrapping endpoints. -/
theorem cubic_recurrence_bounded (α:ℝ) (Q:ℕ) (q1:1≤Q) :
    ∃ (r:ℕ) (z:ℤ),1≤r ∧ r≤Q^105 ∧ |α*(r:ℝ)^3-(z:ℝ)|≤(Q:ℝ)⁻¹ := by
  rcases eq_or_lt_of_le q1 with rfl | q2
  · refine ⟨1,round α,le_rfl,by norm_num,?_⟩
    have hr:=abs_sub_round α
    simp only [Nat.cast_one,one_pow,mul_one,inv_one]
    linarith
  let H:=Q^2
  let A:=4*H
  let B:=4*A^2
  let D:=8*A^2
  let E:=8*B^2
  let V:=6*H*D*E
  let R:=16*B^2*V^2*Q
  have hQ:2≤Q:=q2
  have qpos:0<Q:=by omega
  have hpos:0<H:=pow_pos qpos 2
  have apos:0<A:=Nat.mul_pos (by decide) hpos
  have bpos:0<B:=Nat.mul_pos (by decide) (pow_pos apos 2)
  have dp:0<D:=Nat.mul_pos (by decide) (pow_pos apos 2)
  have ep:0<E:=Nat.mul_pos (by decide) (pow_pos bpos 2)
  have vp:0<V:=Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hpos) dp) ep
  have rp:0<R:=Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos bpos 2)) (pow_pos vp 2)) qpos
  have vcap:V≤2^25*Q^14 := by dsimp [V,E,D,B,A,H];ring_nf;omega
  have rcap:R≤Q^105 := by
    have eq:R=16*4096*Q^8*V^2*Q := by dsimp [R,B,A,H];ring
    have vb:V^2≤(2^25*Q^14)^2:=Nat.pow_le_pow_left vcap 2
    have kcap:2^66≤Q^66:=Nat.pow_le_pow_left hQ 66
    calc
      R=16*4096*Q^8*V^2*Q := eq
      _ ≤ 16*4096*Q^8*(2^25*Q^14)^2*Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ vb)
      _ = 2^66*Q^37 := by ring
      _ ≤ Q^66*Q^37 := Nat.mul_le_mul_right _ kcap
      _ = Q^103 := by rw [←pow_add]
      _ ≤ Q^105 := Nat.pow_le_pow_right qpos (by decide)
  have dV:D≤V := by
    have a:1≤6*H*E:=Nat.mul_pos (Nat.mul_pos (by decide) hpos) ep
    calc D=D*1:=(mul_one _).symm
         _≤D*(6*H*E):=Nat.mul_le_mul_left D a
         _=V:=by dsimp [V];ring
  have eV:E≤V := by
    have a:1≤6*H*D:=Nat.mul_pos (Nat.mul_pos (by decide) hpos) dp
    simpa only [V,one_mul] using Nat.mul_le_mul_right E a
  have twiceV:V+V≤R := by
    have one:1≤B^2*V*Q:=Nat.mul_pos (Nat.mul_pos (pow_pos bpos 2) vp) qpos
    have small:2≤16*(B^2*V*Q):=by omega
    calc V+V=2*V:=by omega
         _≤(16*(B^2*V*Q))*V:=Nat.mul_le_mul_right V small
         _=R:=by dsimp [R];ring
  by_contra no
  push Not at no
  obtain ⟨h,hh,hlarge⟩:=positive_harmonic_of_recurrence_failure (fun n=>α*(n:ℝ)^3) hQ rp
    (fun r lo hi=>(no r (round (α*(r:ℝ)^3)) lo (hi.trans rcap)).le)
  have fh:(R:ℝ)/(A:ℝ)≤‖∑ n ∈ Icc 1 R, recurPhase ((h:ℝ)*(α*(n:ℝ)^3))‖ := by
    simpa only [A,H,Nat.cast_mul,Nat.cast_ofNat] using hlarge
  let f:ℕ→ℝ:=fun n=>(h:ℝ)*(α*(n:ℝ)^3)
  obtain ⟨d,hd,first⟩:=extract_phase_derivative f apos (show D≤R by omega) fh
  rw [Finset.mem_Icc] at hh hd
  have dcap:d≤D:=by dsimp [D];omega
  let M:=R-d
  have mass:R≤M+M := by dsimp [M];omega
  have inside:E≤M := by dsimp [M];omega
  let fd:ℕ→ℝ:=fun n=>f (n+d)-f n
  have secondIn:(M:ℝ)/(B:ℝ)≤‖∑ n ∈ Icc 1 M, recurPhase (fd n)‖ := by
    have mr:(M:ℝ)≤R:=by exact_mod_cast Nat.sub_le R d
    have comp:((M:ℝ)/(B:ℝ))≤(R:ℝ)/(4*(A:ℝ)^2) := by
      simp only [B,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
      exact div_le_div_of_nonneg_right mr (by positivity)
    exact comp.trans first
  obtain ⟨e,he,second⟩:=extract_phase_derivative fd bpos inside secondIn
  rw [Finset.mem_Icc] at he
  have ecap:e≤E:=by dsimp [E];omega
  let v:=6*h*d*e
  have hcap:h≤H:=by dsimp [H];omega
  have vr:1≤v:=Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hh.1) hd.1) he.1
  have vV:v≤V:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hcap) dcap) ecap
  let z:=round ((v:ℝ)*α)
  let δ:ℝ:=|(v:ℝ)*α-(z:ℝ)|
  have shrink:(v:ℝ)^2*δ≤(Q:ℝ)⁻¹ := by
    by_cases zero:δ=0
    · rw [zero,mul_zero]
      positivity
    have nonneg:0≤δ:=abs_nonneg _
    have dpos:0<δ:=lt_of_le_of_ne nonneg (Ne.symm zero)
    have geom:=geom_phase_le (t:=(v:ℝ)*α) dpos (le_refl δ) (M-e)
    have ident:=twiceDifferencedCubic α h d e (M-e)
    have ml:(M:ℝ)/(4*(B:ℝ)^2)≤(2*δ)⁻¹ := (second.trans_eq ident).trans geom
    have qr:(0:ℝ)<Q:=by exact_mod_cast qpos
    have br:(0:ℝ)<B:=by exact_mod_cast bpos
    have mr:(R:ℝ)≤(M:ℝ)+(M:ℝ):=by exact_mod_cast mass
    have scaled:= (div_le_div_iff₀ (show 0<4*(B:ℝ)^2 by positivity) (show 0<2*δ by positivity)).mp
      (show (M:ℝ)/(4*(B:ℝ)^2)≤1/(2*δ) by simpa only [one_div] using ml)
    have dR:(R:ℝ)*δ≤4*(B:ℝ)^2 := by
      have h:=mul_le_mul_of_nonneg_right mr nonneg
      nlinarith only [scaled,h]
    have rc:(R:ℝ)=16*(B:ℝ)^2*(V:ℝ)^2*(Q:ℝ):=by simp [R]
    have vc:(v:ℝ)^2≤(V:ℝ)^2:=by exact_mod_cast Nat.pow_le_pow_left vV 2
    have key:((V:ℝ)^2*δ)*(Q:ℝ)≤1 := by
      apply le_of_not_gt
      intro contra
      have mult:=mul_lt_mul_of_pos_left contra (show 0<16*(B:ℝ)^2 by positivity)
      rw [rc] at dR
      nlinarith only [dR,mult,sq_pos_of_pos br]
    calc (v:ℝ)^2*δ≤(V:ℝ)^2*δ:=mul_le_mul_of_nonneg_right vc nonneg
         _ ≤ (Q:ℝ)⁻¹ := by rw [←one_div];exact (le_div_iff₀ qr).mpr key
  have bad:=no v ((v:ℤ)^2*z) vr ((show v≤R by omega).trans rcap)
  have eq:|α*(v:ℝ)^3-(((v:ℤ)^2*z:ℤ):ℝ)|=(v:ℝ)^2*δ := by
    have t:α*(v:ℝ)^3-(((v:ℤ)^2*z:ℤ):ℝ)=(v:ℝ)^2*((v:ℝ)*α-(z:ℝ)) := by push_cast;ring
    rw [t,abs_mul,abs_of_nonneg (sq_nonneg _)]
  rw [eq] at bad
  exact (not_lt_of_ge shrink) bad

/-- Every real polynomial phase of degree at most three freezes on an exact
disjoint partition into genuinely long progression pieces. -/
theorem freeze_cubic (f:Polynomial ℝ) (hf:f.natDegree≤3) (ε:ℝ) (hε:0<ε)
    (h1:ε≤1) (N:ℕ) (large:2/ε≤(N:ℝ)^E138Regularity.CubicFreezing.powerBudget 3) :
    E138Regularity.CubicFreezing.Partition N (fun b r m=>
      (N:ℝ)^E138Regularity.CubicFreezing.powerBudget 3≤(m:ℝ) ∧
      ∃ w:ℂ,‖w‖=1 ∧ ∀ j,j<m→
        ‖E138Regularity.CubicFreezing.phase (f.eval ((b+j*r:ℕ):ℝ))-w‖≤ε) := by
  apply E138Regularity.CubicFreezing.freeze_succ (Pt:=E138Regularity.CubicFreezing.Partition)
    (ph:=E138Regularity.CubicFreezing.phase) (cx:=E138Regularity.CubicFreezing.powerBudget)
    (fun _ _=>Iff.rfl) (fun _=>rfl) (fun _=>rfl) 2 ?_
    E138Regularity.CubicFreezing.freeze_quadratic f hf ε hε h1 N large
  intro α Q hQ
  obtain ⟨r,z,rp,cap,err⟩:=cubic_recurrence_bounded α Q hQ
  exact ⟨r,z,rp,cap.trans (Nat.pow_le_pow_right (by omega) (by norm_num)),err⟩

end E138Regularity.Higher
