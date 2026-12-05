import PrefixTransfer

namespace AdjacentMoments

theorem insert_mono {q : State} (k : Nat) (h : ∀ d, q d≤q (d+1)) (d : Nat) :
    insertWeight q k d≤insertWeight q k (d+1) := by
  apply Nat.add_le_add (h d)
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ d)) (h (d+1))

theorem bits_mono (bs : List Bool) (q : State) (k : Nat) (h : ∀ d,q d≤q (d+1)) :
    ∀ d, applyBits q k bs d≤applyBits q k bs (d+1) := by
  induction bs generalizing q k with
  | nil => exact h
  | cons b bs ih =>
    cases b with
    | false => exact ih q _ h
    | true => exact ih _ _ (insert_mono k h)

theorem bits_odd_two (bs : List Bool) (q : State) (k : Nat) (h : ∃ b,q 2=2*b+1) :
    ∃ b, applyBits q k bs 2=2*b+1 := by
  induction bs generalizing q k with
  | nil => exact h
  | cons b bs ih =>
    cases b with
    | false => exact ih q _ h
    | true =>
      obtain ⟨a,ha⟩ := h
      apply ih _ _ ⟨a+2^k*q 3,?_⟩
      simp [insertWeight,ha]; grind

/-- If the first affine value is realized wholly below its dyadic scaling
    exponent, every later affine value must have exponent more than twice as large. -/
theorem affine_collision_spacing (A c j : Nat) (bs : List Bool)
    (K : Nat) (hk : K=1+bs.length)
    (hsmall : applyBits (fun _=>1) 1 bs 1=A+(2*c+1)*2^K)
    (hlarge : Extends (fun _=>1) 1 (A+(2*c+1)*2^(K+1+j))) :
    2*K<K+1+j := by
  let q := applyBits (fun _=>1) 1 bs
  let d := 2^j-1
  have hd : 2^j=d+1 := by
    have := Nat.two_pow_pos j
    dsimp [d]; omega
  let a := 2*c*d+c+d
  have pe : 2^(K+1+j)=2^K*2*(d+1) := by rw [Nat.pow_add,Nat.pow_succ,hd]
  have delta : A+(2*c+1)*2^(K+1+j)=q 1+2^K*(2*a+1) := by
    change _=applyBits _ _ _ 1+_
    rw [hsmall,pe]
    dsimp [a]; grind
  have complete : Extends q K (A+(2*c+1)*2^(K+1+j)) := by
    have hg := extend_matching_word bs ⟨0,rfl⟩ hlarge ⟨2*a+1,by simpa only [←hk] using delta⟩
    simpa only [←hk] using hg
  obtain ⟨b,hb⟩ := bits_odd_two bs (fun _=>1) 1 ⟨0,rfl⟩
  have next := exact_next_weight complete delta (show q 2=2*b+1 from hb)
  obtain ⟨n,hn⟩ := extension_residue next
  have sm : q 1≤q 2 := bits_mono bs (fun _=>1) 1 (fun d=>Nat.le_refl _) 1
  have sh : q 1=A+(2*c+1)*2^K := hsmall
  have big := Nat.mul_le_mul_left (2^K) sm
  change A+(2*c+1)*2^(K+1+j)=q 1+1*2^K*q 2+2^(K+1)*n at hn
  rw [Nat.one_mul] at hn
  have hp : 0<(2*c+1)*2^K := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hlt : A+(2*c+1)*2^(K+K)<A+(2*c+1)*2^(K+1+j) := by
    rw [Nat.pow_add 2 K K]
    have pp : 2^K*q 1=(2*c+1)*(2^K*2^K)+2^K*A := by rw [sh]; grind
    omega
  apply Nat.lt_of_not_ge
  intro hh
  have hpow := Nat.pow_le_pow_right (by decide : 0<2) (show K+1+j≤K+K by omega)
  have z := Nat.mul_le_mul_left (2*c+1) hpow
  omega

#print axioms affine_collision_spacing
end AdjacentMoments
