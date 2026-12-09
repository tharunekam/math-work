import ResidualSixSievedBand4d7f
import ResidualSixInterval4d7f
import ResidualFiveSieve5911

/-! A finite interval computation excludes all sufficiently large binary exponents. -/
namespace ResidualEffectiveBound

private theorem strong_gap_live {extra : Nat → Bool} {a M slots C R lower : Nat} {ps : List Nat}
    (hc : 0 < C) (scale : M ≤ 2^a)
    (bal : C*(2^a+1)*numerator ps = R*2^a*denominator ps)
    (cert : sievedBandSix4d7f extra M slots C R lower = true) :
    C < R ∧ C < M*(R-C) ∧ 0 < R*2^a-C*(2^a+1) := by
  have cr := strict_limit_six4d7f hc bal
  have hg : C < M*(R-C) := by
    apply Nat.lt_of_not_ge
    intro weak
    rw [sievedBandSix4d7f.eq_def, if_neg (Nat.not_le_of_gt cr), if_pos weak] at cert
    contradiction
  refine ⟨cr,hg,?_⟩
  rw [interval_gap_six4d7f (Nat.le_of_lt cr)]
  have le := Nat.mul_le_mul_right (R-C) scale
  omega

theorem exclude_sieved_band4d7f {extra : Nat → Bool} {a M slots C R lower : Nat} {ps : List Nat}
    (hc : 0 < C) (hm : 0 < M) (scale : M ≤ 2^a) (len : ps.length ≤ slots)
    (allowed : ∀ p ∈ ps, lower ≤ p ∧ fiveOddCandidate5911 p = true ∧ extra p = true)
    (ordered : ps.Pairwise (· < ·)) (cop : SuccessorCoprime5911 ps)
    (bal : C*(2^a+1)*numerator ps = R*2^a*denominator ps)
    (cert : sievedBandSix4d7f extra M slots C R lower = true) : False := by
  induction ps generalizing slots C R lower with
  | nil =>
    have gap := (strong_gap_live hc scale bal cert).2.2
    simp only [numerator, denominator, Nat.mul_one] at bal
    omega
  | cons p qs ih =>
    obtain ⟨cr,hg,_⟩ := strong_gap_live hc scale bal cert
    rw [sievedBandSix4d7f.eq_def, if_neg (Nat.not_le_of_gt cr), if_neg (Nat.not_le_of_gt hg)] at cert
    obtain ⟨floor,ok,strong⟩ := allowed p (by simp)
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ordered
    cases slots with
    | zero => simp at len
    | succ k =>
      cases k with
      | zero =>
        have empty : qs.length = 0 := by simpa using len
        have eqlist := List.length_eq_zero_iff.mp empty
        subst qs
        have eqR : C+(R-C) = R := by omega
        have single : (2^a+1)*C*(p+1) = 2^a*(C+(R-C))*p := by
          rw [eqR]
          simpa only [numerator, denominator, Nat.mul_one, Nat.one_mul, Nat.mul_comm,
            Nat.mul_left_comm, Nat.mul_assoc] using bal
        have upper := terminal_scale_bound_six4d7f hc single
        rw [eqR] at upper
        have strict : C*R+C < M*(R-C) := of_decide_eq_true cert
        have mul := Nat.mul_le_mul_right (R-C) scale
        omega
      | succ s =>
        have least : ∀ q ∈ p::qs, p ≤ q := by
          intro q member
          rcases List.mem_cons.mp member with eq | rest
          · omega
          · exact Nat.le_of_lt (first q rest)
        have hi := uniform_head_six4d7f hc hm scale (List.mem_cons_self ..) least bal
        have cap := Nat.mul_le_mul_left M (Nat.mul_le_mul_right R len)
        have limit : p+1 ≤ M*((s+2)*R)/(M*(R-C)-C) :=
          (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hg)).mpr
            (by simpa only [Nat.mul_comm (p+1)] using Nat.le_trans hi cap)
        have member : p ∈ List.range' lower (M*((s+2)*R)/(M*(R-C)-C)-lower) :=
          List.mem_range'_1.mpr ⟨floor,by omega⟩
        have divides := (residual_successor_cancellation cop.1 bal).1
        have oddTest : oddSuccessorTest p R = true := oddSuccessorTest_of_dvd
          (a := a) (by simpa only [Nat.mul_comm R (2^a)] using divides)
        have next := List.all_eq_true.mp cert p member
        simp only [ok,strong,Bool.or_true,oddTest,Bool.and_self,Bool.not_true,Bool.false_or] at next
        have balance : (C*(p+1))*(2^a+1)*numerator qs = (R*p)*2^a*denominator qs := by
          simpa only [numerator,denominator,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bal
        apply ih (Nat.mul_pos hc (Nat.zero_lt_succ p)) (by simpa using len) _ tail cop.2 balance next
        intro q mem
        exact ⟨first q mem,(allowed q (List.mem_cons_of_mem p mem)).2⟩

end ResidualEffectiveBound
#print axioms ResidualEffectiveBound.exclude_sieved_band4d7f
