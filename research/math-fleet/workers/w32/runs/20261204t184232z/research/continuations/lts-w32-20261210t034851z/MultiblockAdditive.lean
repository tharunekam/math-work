namespace Fleet661

/-- An affine equation with nonzero coefficient has at most one root. -/
theorem multiblock_affine_root_unique {K : Type*} [Field K]
    (a b x y : K) (ha : a ≠ 0)
    (hx : a*x+b=0) (hy : a*y+b=0) : x=y := by
  apply mul_left_cancel₀ ha
  linear_combination hx-hy

/-- Bounded coefficient totals are decoded exactly by their prime-field residue. -/
theorem multiblock_coefficient_injective {p : ℕ} [Fact p.Prime]
    (a b : ℕ) (u : ZMod p) (ha : a<p) (hb : b<p) (hu : u≠0)
    (h : (a : ZMod p)*u=(b : ZMod p)*u) : a=b := by
  have he : (a : ZMod p)=(b : ZMod p) := mul_right_cancel₀ hu h
  have hv := congrArg ZMod.val he
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv

/-- A clean profile injects into the complete attained label palette. -/
theorem multiblock_clean_profile_lower {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P C : Finset α) (f : α → β) (hC : C ⊆ P)
    (hinj : Set.InjOn f (C : Set α)) : C.card ≤ (P.image f).card := by
  calc
    C.card = (C.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (P.image f).card := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨x,hC hx,rfl⟩

/-- An isotropic vector with nonzero first coordinate spans its orthogonal line. -/
theorem multiblock_isotropic_line {K : Type*} [Field K]
    (x y u v : K) (hx : x≠0) (hn : x*x+y*y=0)
    (hd : x*u+y*v=0) : x*v-y*u=0 := by
  have h : x*(x*v-y*u)=0 := by
    linear_combination v*hn-y*hd
  exact (mul_eq_zero.mp h).resolve_left hx

/-- Three zero norms force the pairwise inner product to vanish in odd characteristic. -/
theorem multiblock_norm_sum_orthogonal {K : Type*} [Field K]
    (x y u v : K) (h2 : (2 : K)≠0)
    (ha : x*x+y*y=0) (hb : u*u+v*v=0)
    (hs : (x+u)^2+(y+v)^2=0) : x*u+y*v=0 := by
  have h : (2 : K)*(x*u+y*v)=0 := by
    linear_combination hs-ha-hb
  exact (mul_eq_zero.mp h).resolve_left h2

/-- Multiplication of the local profile lower bounds across any finite block set. -/
theorem multiblock_profile_product_lower {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (k v : ι → ℕ)
    (h : ∀ i ∈ S, 3*k i ≤ 2*v i) :
    3^S.card * (∏ i ∈ S, k i) ≤ 2^S.card * (∏ i ∈ S, v i) := by
  revert h
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    intro h
    have hloc := h a (Finset.mem_insert_self a S)
    have hrest := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha,
      pow_succ, pow_succ]
    calc
      3^S.card*3*(k a * ∏ i ∈ S, k i) =
          (3*k a)*(3^S.card * ∏ i ∈ S, k i) := by ring
      _ ≤ (2*v a)*(2^S.card * ∏ i ∈ S, v i) := Nat.mul_le_mul hloc hrest
      _ = 2^S.card*2*(v a * ∏ i ∈ S, v i) := by ring

end Fleet661
