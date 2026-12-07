module
prelude
public import ForwardCubicDerivative
public import ForwardMovingDip
public import TwoSidedGapPrice

@[expose] public section
namespace Erdos41.ForwardDipAlternative
open FullForwardGapCount

/-- If the original conclusion fails, every cubic-width multiplicative window of a
sufficiently large fixed aspect contains an actual small-derivative anchor. -/
theorem alternative (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) :
    Filter.atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 ∨
    ∀ M : Nat, ∃ L n : Nat, ∀ s : Nat,n≤s → 0<s →
      ∃ a∈A, s^3<a ∧ a≤L*s^3 ∧ M^3*a*(cumulative A (a+s^3)-cumulative A a)^3<(s^3)^3 := by
  classical
  by_cases zero : Filter.atTop.liminf (fun H : Nat =>
      ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0
  · exact Or.inl zero
  have late : ¬ ∀ p : Nat, 0<p → ∀ n : Nat, ∃ H, n≤H ∧ p*(A∩Set.Icc 1 H).ncard^3<H := by
    intro frequent
    exact zero (CofinalZeroRatio.zero _ frequent)
  push Not at late
  obtain ⟨p,_,n,floor⟩ := late
  right
  intro M
  let b := 8*(p+1)
  let k := 2*(b*M)+1
  refine ⟨(b^k)^3,n,?_⟩
  intro s large pos
  have threshold := large.trans (Nat.le_self_pow (by decide : 3 ≠ 0) s)
  obtain ⟨a,site,lo,hi,dip⟩ := ForwardMovingDip.dip A B p n floor M s threshold pos
  refine ⟨a,site,lo,?_,dip⟩
  change a ≤ (b^k*s)^3 at hi
  rw [Nat.mul_pow (b^k) s 3] at hi
  exact hi

end Erdos41.ForwardDipAlternative
#print axioms Erdos41.ForwardDipAlternative.alternative

namespace Erdos41.FlatForwardGapWindows
open FullForwardGapCount Filter

/-- On arbitrarily late cubic-base windows with any prescribed fixed aspect, the complete
gap count cannot approximate a positive constant multiple of the critical power to this
relative precision unless the original liminf is zero. The multiplier may vary by window. -/
theorem zero (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (c₀ : ℝ) (pc : 0<c₀)
    (flat : ∀ L n : Nat, ∃ s≥n, 0<s ∧ ∃ c : ℝ, c₀≤c ∧ ∀ x : Nat,
      s^3≤x → x≤(L+1)*s^3 →
        (c-c/(8*((L:ℝ)+1)))*(x:ℝ)^2 ≤ (cumulative A x:ℝ)^3 ∧
        (cumulative A x:ℝ)^3 ≤ (c+c/(8*((L:ℝ)+1)))*(x:ℝ)^2) :
    atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 := by
  rcases ForwardDipAlternative.alternative A B with done | contra
  · exact done
  exfalso
  obtain ⟨M,hm⟩ := exists_nat_gt (1728/c₀)
  have bound₀ : (1728:ℝ) ≤ c₀*(M:ℝ)^3 := by
    have smaller := (div_lt_iff₀ pc).mp hm
    have cube : (M:ℝ)≤(M:ℝ)^3 := by exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) M
    nlinarith only [smaller,mul_le_mul_of_nonneg_left cube pc.le]
  obtain ⟨L,n,dips⟩ := contra M
  obtain ⟨s,ns,sp,c,cs,estimates⟩ := flat L n
  have cp := pc.trans_le cs
  have bound := bound₀.trans (mul_le_mul_of_nonneg_right cs (show 0≤(M:ℝ)^3 by positivity))
  let e : ℝ := c/(8*((L:ℝ)+1))
  have den : (0:ℝ)<8*((L:ℝ)+1) := by positivity
  have ep : 0<e := div_pos cp den
  have exchange : e*(8*((L:ℝ)+1))=c := div_mul_cancel₀ c den.ne'
  have err : 5*e*(L:ℝ)≤c := by nlinarith [mul_nonneg ep.le (Nat.cast_nonneg L)]
  have leC : e≤c := by nlinarith [mul_nonneg ep.le (Nat.cast_nonneg L)]
  let R := s^3
  have Rp : 0<R := Nat.pow_pos sp
  obtain ⟨a,_site,lo,hi,dip⟩ := dips s ns sp
  have aR : R<a := lo
  have right : a+R≤(L+1)*s^3 := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  obtain ⟨_,before⟩ := estimates a lo.le (by omega)
  obtain ⟨after,above⟩ := estimates (a+R) (by omega) right
  simp only [Nat.cast_add] at after above
  have mono : cumulative A a ≤ cumulative A (a+R) := by
    apply Set.ncard_le_ncard _ ((Set.finite_Icc 1 (a+R)).subset Set.inter_subset_right)
    intro x mem
    exact ⟨mem.1,mem.2.1,mem.2.2.trans (Nat.le_add_right a R)⟩
  change _≤(c+e)*_ at above
  have cap : _ ≤ 2*c*((a:ℝ)+(R:ℝ))^2 := above.trans (mul_le_mul_of_nonneg_right (show c+e≤2*c by linarith)
    (sq_nonneg ((a:ℝ)+(R:ℝ))))
  have realHi : (a:ℝ)≤(L:ℝ)*(R:ℝ) := by exact_mod_cast hi
  have lb := ForwardCubicDerivative.lower c e L a R (cumulative A a) (cumulative A (a+R))
    cp ep.le (Nat.cast_pos.mpr Rp) (Nat.cast_le.mpr aR.le) realHi err
    (Nat.cast_nonneg _) (Nat.cast_le.mpr mono) before after cap
  have raw : (((M^3*a*(cumulative A (a+R)-cumulative A a)^3 : Nat) : ℝ)) < ((R^3 : Nat) : ℝ) :=
    Nat.cast_lt.mpr dip
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub mono] at raw
  have δ : 0≤(cumulative A (a+R):ℝ)-(cumulative A a:ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr mono)
  have lb' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg a)) (pow_nonneg δ 3)
  nlinarith only [lb,lb',mul_lt_mul_of_pos_left raw cp]

end Erdos41.FlatForwardGapWindows
#print axioms Erdos41.FlatForwardGapWindows.zero

namespace Erdos41.CriticalGapLimit
open FullForwardGapCount Filter
open scoped Topology

noncomputable def profile (A : Set Nat) (H : Nat) : ℝ := (cumulative A H : ℝ)^3/(H:ℝ)^2

/-- A finite positive asymptotic cubic gap ratio forces the original counting liminf to zero. -/
theorem positive (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (c : ℝ) (cp : 0<c)
    (limit : Tendsto (profile A) atTop (𝓝 c)) :
    atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 := by
  apply FlatForwardGapWindows.zero A B c cp
  intro L n
  let e : ℝ := c/(8*((L:ℝ)+1))
  have ep : 0<e := by dsimp [e]; positivity
  have lows := (tendsto_order.mp limit).1 (c-e) (by linarith)
  have highs := (tendsto_order.mp limit).2 (c+e) (by linarith)
  obtain ⟨N,event⟩ := eventually_atTop.mp (lows.and highs)
  let s := max N n+1
  have sp : 0<s := Nat.succ_pos _
  have Ns : N≤s := by dsimp [s]; omega
  have NR := Ns.trans (Nat.le_self_pow (by decide : 3 ≠ 0) s)
  refine ⟨s,by dsimp [s]; omega,sp,c,le_rfl,?_⟩
  intro x xx _upper
  obtain ⟨lower,upper⟩ := event x (NR.trans xx)
  have xp : 0<x := (Nat.pow_pos (n:=3) sp).trans_le xx
  have sq : 0<(x:ℝ)^2 := pow_pos (Nat.cast_pos.mpr xp) _
  exact ⟨((lt_div_iff₀ sq).mp lower).le,((div_lt_iff₀ sq).mp upper).le⟩

end Erdos41.CriticalGapLimit
#print axioms Erdos41.CriticalGapLimit.positive

namespace Erdos41.CriticalGapConvergence
open FullForwardGapCount Filter CriticalGapLimit
open scoped Topology

/-- Any finite limit for the entire positive-gap profile implies Erdős's zero conclusion. -/
theorem zero (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (c : ℝ)
    (limit : Tendsto (profile A) atTop (𝓝 c)) :
    atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 := by
  rcases lt_or_ge 0 c with pc | c0
  · exact positive A B c pc limit
  apply FewGapsForceZero.zero A B
  intro K n
  have kpositive : 0<(K:ℝ)+1 := by positivity
  have small : c < 1/((K:ℝ)+1) := c0.trans_lt (one_div_pos.mpr kpositive)
  obtain ⟨N,event⟩ := eventually_atTop.mp ((tendsto_order.mp limit).2 _ small)
  let H := max N n + 1
  have Hp : 0<H := Nat.succ_pos _
  have hh := event H (by dsimp [H]; omega)
  have factor : (0:ℝ)<(H:ℝ)^2 := pow_pos (Nat.cast_pos.mpr Hp) 2
  change (cumulative A H:ℝ)^3/(H:ℝ)^2<1/((K:ℝ)+1) at hh
  have cross := (div_lt_div_iff₀ factor kpositive).mp hh
  have raw : (K:ℝ)*(cumulative A H:ℝ)^3<(H:ℝ)^2 := by nlinarith only [cross,(show (0:ℝ)≤(cumulative A H:ℝ)^3 by positivity)]
  refine ⟨H,by dsimp [H]; omega,?_⟩
  exact_mod_cast raw

end Erdos41.CriticalGapConvergence
#print axioms Erdos41.CriticalGapConvergence.zero

namespace Erdos41.UnboundedGapWindowCoefficients
open FullForwardGapCount Filter

/-- No a-priori common lower bound on the moving coefficients is required. -/
theorem zero (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (flat : ∀ L n : Nat, ∃ s≥n, 0<s ∧ ∃ c : ℝ, 0<c ∧ ∀ x : Nat,
      s^3≤x → x≤(L+1)*s^3 →
        (c-c/(8*((L:ℝ)+1)))*(x:ℝ)^2 ≤ (cumulative A x:ℝ)^3 ∧
        (cumulative A x:ℝ)^3 ≤ (c+c/(8*((L:ℝ)+1)))*(x:ℝ)^2) :
    atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 := by
  rcases TwoSidedGapPrice.alternative A B with done | ⟨b,_,n,lb,_⟩
  · exact done
  let d : ℝ := 1/(2*((b:ℝ)+1))
  have dp : 0<d := by dsimp [d]; positivity
  apply FlatForwardGapWindows.zero A B d dp
  intro L N
  obtain ⟨s,late,sp,c,cp,est⟩ := flat L (max n N)
  refine ⟨s,by omega,sp,c,?_,est⟩
  have large := (show n≤s by omega).trans (Nat.le_self_pow (by decide : 3 ≠ 0) s)
  let H := s^3
  have Hpos : 0<H := Nat.pow_pos sp
  have lhs : (H:ℝ)^2 ≤ (b:ℝ)*(cumulative A H:ℝ)^3 := by exact_mod_cast lb H large
  have growth := Nat.mul_le_mul_right H (show 1≤L+1 by omega)
  rw [Nat.one_mul] at growth
  have up := (est H le_rfl growth).2
  have den : (0:ℝ)<8*((L:ℝ)+1) := by positivity
  have fee : c/(8*((L:ℝ)+1))≤c := by
    apply (div_le_iff₀ den).mpr
    nlinarith [mul_nonneg cp.le (Nat.cast_nonneg L)]
  have h2 : 0<(H:ℝ)^2 := pow_pos (Nat.cast_pos.mpr Hpos) 2
  have up' := up.trans (mul_le_mul_of_nonneg_right (show c+c/(8*((L:ℝ)+1))≤2*c by linarith) h2.le)
  have lower : (1:ℝ)≤2*(b:ℝ)*c := by
    by_contra! bad
    have reverse := mul_lt_mul_of_pos_right bad h2
    nlinarith only [lhs,mul_le_mul_of_nonneg_left up' (Nat.cast_nonneg b),reverse]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2*((b:ℝ)+1))).mpr
  nlinarith

end Erdos41.UnboundedGapWindowCoefficients
#print axioms Erdos41.UnboundedGapWindowCoefficients.zero

