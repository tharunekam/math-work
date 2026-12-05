import HighProduct

namespace AdjacentMoments

theorem row_residue_from_minimum (bs : List Bool) (q : State) (R a d b : Nat)
    (h : q d=1+d*2^R*b) :
    ∃ u, applyBits q (R+a) bs d=1+d*2^R*u := by
  induction bs generalizing q a b with
  | nil => exact ⟨b,h⟩
  | cons bit bs ih =>
    have e : R+a+1=R+(a+1) := by omega
    cases bit with
    | false =>
      change ∃ _, applyBits q (R+a+1) bs d=_
      rw [e]
      exact ih q (a+1) b h
    | true =>
      change ∃ _, applyBits (insertWeight q (R+a)) (R+a+1) bs d=_
      rw [e]
      apply ih _ _ (b+2^a*q (d+1))
      simp only [insertWeight,Nat.pow_add,h]
      grind

/-- The small affine target is realised completely by its word below K. -/
theorem exact_low_word_at (A c n R K : Nat) (hR : 0<R) (hk : K=R+n)
    (hA : A<2^K) (hC : 4*c+3<2^K)
    (small : Extends (fun _=>1) R (A+(4*c+3)*2^K)) :
    ∃ bs : List Bool, bs.length=n ∧ applyBits (fun _=>1) R bs 1=A+(4*c+3)*2^K := by
  obtain ⟨bs,hn,hx⟩ := expose_word n small
  rw [←hk] at hx
  let q := applyBits (fun _=>1) R bs
  obtain ⟨u,hu⟩ := extension_residue hx
  change A+(4*c+3)*2^K=q 1+2^K*u at hu
  have le : u≤4*c+3 := by
    apply Nat.le_of_not_gt
    intro no
    have lm := Nat.mul_le_mul_left (2^K) (show 4*c+3+1≤u by omega)
    rw [Nat.mul_add,Nat.mul_one] at lm
    rw [Nat.mul_comm (4*c+3)] at hu
    omega
  have hm : q 1=A+2^K*(4*c+3-u) := by
    have hm := Nat.mul_add (2^K) (4*c+3-u) u
    rw [show 4*c+3-u+u=4*c+3 by omega] at hm
    rw [Nat.mul_comm (4*c+3)] at hu
    omega
  obtain ⟨v,hv⟩ := bits_mod_four bs (fun _=>1) R hR ⟨0,rfl⟩
  have pos := bits_positive bs (fun _=>1) R (fun _=>Nat.zero_lt_one) 3
  have mon := bits_mono bs (fun _=>1) R (fun _=>Nat.le_refl _) 1
  exact ⟨bs,hn,affine_has_no_high_mark K A c v _ hC hm hv mon pos hx⟩

/-- There is no upper bound on either of the two ordinary completions.
    The exceptional base has no exponent below R, and the high exponents
    are K and K+R+1+b. -/
theorem exceptional_forced_word (base : List Bool) (R K a b : Nat)
    (hR : 0<R) (hK : K=R+1+a)
    (hA : applyBits (fun _=>1) R base 3<2^K)
    (hB : 3*applyBits (fun _=>1) R base 4<2^K)
    (small : Extends (fun _=>1) R
      (applyBits (fun _=>1) R base 3+(3*applyBits (fun _=>1) R base 4)*2^K))
    (large : Extends (fun _=>1) R
      (applyBits (fun _=>1) R base 3+(3*applyBits (fun _=>1) R base 4)*2^(K+(R+1)+b))) :
    ∃ low high : List Bool, low.length=1+a ∧
      applyBits (fun _=>1) R low 1=applyBits (fun _=>1) R base 3+
        (3*applyBits (fun _=>1) R base 4)*2^K ∧ high.length=R+1 ∧
      localMask high=2^(R+1)-3 ∧
      Extends (applyBits (applyBits (fun _=>1) R low) K high) (K+(R+1))
        (applyBits (fun _=>1) R base 3+(3*applyBits (fun _=>1) R base 4)*2^(K+(R+1)+b)) := by
  let A := applyBits (fun _=>1) R base 3
  let B := 3*applyBits (fun _=>1) R base 4
  obtain ⟨v,hv⟩ := row_residue_from_minimum base (fun _=>1) R 0 4 0 (by simp)
  simp only [Nat.add_zero] at hv
  have Bfour : B=4*(3*2^R*v)+3 := by dsimp [B];rw [hv];grind
  have Bres : B=3+2^(R+1)*(6*v) := by dsimp [B];rw [hv,Nat.pow_succ];grind
  have hC : 4*(3*2^R*v)+3<2^K := by simpa only [←Bfour] using hB
  obtain ⟨low,hlen,hlo⟩ := exact_low_word_at A (3*2^R*v) (1+a) R K hR (by omega) hA hC
    (by simpa only [←Bfour] using small)
  rw [←Bfour] at hlo
  let q := applyBits (fun _=>1) R low
  have q1 : q 1=A+B*2^K := hlo
  obtain ⟨w,hw⟩ := row_residue_from_minimum low (fun _=>1) R 0 2 0 (by simp)
  simp only [Nat.add_zero] at hw
  have q2 : q 2=1+2^(R+1)*w := by dsimp [q];rw [hw,Nat.pow_succ];grind
  have mul : 2^(K+(R+1)+b) = 2^K*2^(R+1+b) := by
    rw [show K+(R+1)+b=K+(R+1+b) by omega,Nat.pow_add]
  let d := 2^(R+1+b)-1
  have pd : 2^(R+1+b)=d+1 := by
    dsimp [d];have := Nat.two_pow_pos (R+1+b);omega
  have same : A+B*2^(K+(R+1)+b)=q 1+2^(R+low.length)*(B*d) := by
    rw [q1,hlen,show R+(1+a)=K by omega,mul,pd]
    grind
  have ext := extend_matching_word low (q := fun _=>1) (k := R)
    ⟨0,rfl⟩ large ⟨B*d,same⟩
  rw [hlen,show R+(1+a)=K by omega] at ext
  obtain ⟨high,hhi,word,rest⟩ := high_mask_of_extension q K R a b A B (6*v) w hR hK q1 q2 Bres ext
  exact ⟨low,high,hlen,q1,hhi,word,rest⟩

#print axioms exceptional_forced_word
end AdjacentMoments
