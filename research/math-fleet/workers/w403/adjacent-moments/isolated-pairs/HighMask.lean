import MovingMark
import ForcedMaskArithmetic

namespace AdjacentMoments

def localMask : List Bool → Nat
  | [] => 0
  | false :: bs => 2 * localMask bs
  | true :: bs => 1 + 2 * localMask bs

theorem localMask_lt (bs : List Bool) : localMask bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [List.length_cons, Nat.pow_succ, localMask] <;> omega

/-- All monomials involving two or more high marks are divisible by the square
    of the lowest allowed weight. -/
theorem linearize_high_word (bs : List Bool) (q : State) (K : Nat) :
    ∃ u, applyBits q K bs 1 =
      q 1 + 2^K * localMask bs * q 2 + 2^K * 2^K * u := by
  induction bs generalizing q K with
  | nil => exact ⟨0, by simp [applyBits,localMask]⟩
  | cons bit bs ih =>
    cases bit with
    | false =>
      obtain ⟨u,hu⟩ := ih q (K+1)
      refine ⟨4*u,?_⟩
      change applyBits q (K+1) bs 1 = _
      rw [hu, Nat.pow_succ]
      simp only [localMask]
      grind
    | true =>
      obtain ⟨u,hu⟩ := ih (insertWeight q K) (K+1)
      refine ⟨4*localMask bs*q 3+4*u,?_⟩
      change applyBits (insertWeight q K) (K+1) bs 1 = _
      rw [hu, Nat.pow_succ]
      simp only [insertWeight,localMask]
      grind

/-- An unbounded ordinary extension with earlier low word q exposes the exact
    following R+1 bits under the indicated real affine target assumptions. -/
theorem high_mask_of_extension (q : State) (K R a b A B bw qw : Nat)
    (hR : 0<R) (hK : K=R+1+a)
    (h1 : q 1=A+B*2^K) (h2 : q 2=1+2^(R+1)*qw)
    (hB : B=3+2^(R+1)*bw)
    (h : Extends q K (A+B*2^(K+(R+1)+b))) :
    ∃ bs : List Bool, bs.length=R+1 ∧ localMask bs=2^(R+1)-3 ∧
      Extends (applyBits q K bs) (K+(R+1)) (A+B*2^(K+(R+1)+b)) := by
  obtain ⟨bs,hlen,rest⟩ := expose_word (R+1) h
  obtain ⟨v,hv⟩ := extension_residue rest
  obtain ⟨u,hu⟩ := linearize_high_word bs q K
  let L := 2^(R+1)
  have Lmin : 4≤L := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤R+1 by omega)
  have maskLt : localMask bs<L := by simpa [L,hlen] using localMask_lt bs
  have pK : 2^K=L*2^a := by rw [hK,Nat.pow_add]
  have hs : B*L*2^b=B+localMask bs*q 2+2^K*u+L*v := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos K)
    rw [hu,h1,Nat.pow_add 2 (K+(R+1)) b,Nat.pow_add 2 K (R+1)] at hv
    dsimp [L]
    grind
  have hh : (3+L*bw)+(1+L*qw)*localMask bs+L*(2^a*u+v)=L*(B*2^b) := by
    change B=3+L*bw at hB
    change q 2=1+L*qw at h2
    rw [←hB,←h2]
    rw [pK] at hs
    grind
  have hi :
      (3+(L:Int)*bw)+(1+(L:Int)*qw)*localMask bs+
        (L:Int)*(2^a*u+v:Nat) = (L:Int)*((B:Int)*(2^b:Nat)) :=
    congrArg Int.ofNat hh
  have hi' : (3+(L:Int)*bw)+(1+(L:Int)*qw)*localMask bs =
      (L:Int)*((B:Int)*(2^b:Nat)-(2^a*u+v:Nat)) := by
    grind
  have z := DyadicForcedBlock.mask_of_linear_equation (L:Int) bw qw (localMask bs)
    ((B:Int)*(2^b:Nat)-(2^a*u+v:Nat)) (by omega) (by omega) (by omega) hi'
  refine ⟨bs,hlen,?_,rest⟩
  change localMask bs=L-3
  omega

#print axioms linearize_high_word
#print axioms high_mask_of_extension

end AdjacentMoments
