import NoHighMark

namespace AdjacentMoments

theorem expose_word (n : Nat) {q : State} {k y : Nat} (h : Extends q k y) :
    ∃ bs : List Bool, bs.length=n ∧ Extends (applyBits q k bs) (k+n) y := by
  induction n generalizing q k with
  | zero => exact ⟨[],rfl,by simpa [applyBits] using h⟩
  | succ n ih =>
    have same : k+(n+1)=k+1+n := by omega
    rw [same]
    cases h with
    | done =>
      obtain ⟨bs,hn,hx⟩ := ih (Extends.done q (k+1))
      exact ⟨false::bs, by simp [hn], hx⟩
    | skip hs =>
      obtain ⟨bs,hn,hx⟩ := ih hs
      exact ⟨false::bs,by simp [hn],hx⟩
    | take ht =>
      obtain ⟨bs,hn,hx⟩ := ih ht
      exact ⟨true::bs,by simp [hn],hx⟩

theorem bits_mod_four (bs : List Bool) (q : State) (k : Nat) (hk : 0<k)
    (hq : ∃ b,q 2=4*b+1) : ∃ b, applyBits q k bs 2=4*b+1 := by
  induction bs generalizing q k with
  | nil => exact hq
  | cons bit bs ih =>
    cases bit with
    | false => exact ih q _ (by omega) hq
    | true =>
      obtain ⟨b,hb⟩ := hq
      let j := k-1
      have eq : k=j+1 := by dsimp [j];omega
      apply ih _ _ (by omega) ⟨b+2^j*q 3,?_⟩
      simp [insertWeight,hb,eq,Nat.pow_succ];grind

theorem bits_positive (bs : List Bool) (q : State) (k : Nat) (h : ∀ d,0<q d) :
    ∀ d,0<applyBits q k bs d := by
  induction bs generalizing q k with
  | nil => exact h
  | cons b bs ih =>
    cases b with
    | false => exact ih q _ h
    | true =>
      apply ih
      intro d
      have := h d
      simp only [insertWeight];omega

/-- Two attainable affine values force more than a doubling of their exponents
    above the explicit threshold, independently of both finite supports. -/
theorem universal_affine_spacing (A c n j : Nat) (K : Nat) (hk : K=1+n)
    (hA : A<2^K) (hC : 4*c+3<2^K)
    (small : Extends (fun _=>1) 1 (A+(4*c+3)*2^K))
    (large : Extends (fun _=>1) 1 (A+(4*c+3)*2^(K+1+j))) :
    2*K<K+1+j := by
  obtain ⟨bs,hn,hx⟩ := expose_word n small
  rw [←hk] at hx
  let q := applyBits (fun _=>1) 1 bs
  obtain ⟨u,hu⟩ := extension_residue hx
  change A+(4*c+3)*2^K=q 1+2^K*u at hu
  have le : u≤4*c+3 := by
    apply Nat.le_of_not_gt
    intro no
    have h := Nat.mul_le_mul_left (2^K) (show 4*c+3+1≤u by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    rw [Nat.mul_comm (4*c+3)] at hu
    omega
  have hm : q 1=A+2^K*(4*c+3-u) := by
    have h := Nat.mul_add (2^K) (4*c+3-u) u
    rw [show 4*c+3-u+u=4*c+3 by omega] at h
    rw [Nat.mul_comm (4*c+3)] at hu
    omega
  obtain ⟨b,hb⟩ := bits_mod_four bs (fun _=>1) 1 (by decide) ⟨0,rfl⟩
  have hpos := bits_positive bs (fun _=>1) 1 (fun _=>Nat.zero_lt_one) 3
  have hmon := bits_mono bs (fun _=>1) 1 (fun _=>Nat.le_refl _) 1
  have low := affine_has_no_high_mark K A c b _ hC hm hb hmon hpos hx
  have hc : 2*(2*c+1)+1=4*c+3 := by omega
  apply affine_collision_spacing A (2*c+1) j bs K (by omega)
  · simpa only [hc] using low
  · simpa only [hc] using large

#print axioms universal_affine_spacing
end AdjacentMoments
