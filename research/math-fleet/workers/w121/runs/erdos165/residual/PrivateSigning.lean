import Mathlib

namespace Erdos165.PrivateSigning

variable {M I J : Type*} [AddCommGroup M] [Module (ZMod 2) M]

def Vanishes (C : Submodule (ZMod 2) M) (f : M →ₗ[ZMod 2] ZMod 2) : Prop :=
  ∀ x ∈ C, f x = 0

theorem bit_eq_one_of_ne_zero (a : ZMod 2) (ha : a ≠ 0) : a = 1 := by
  have h : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
  exact h a ha

theorem vanishes_add_iff_of_left (C : Submodule (ZMod 2) M)
    (f k : M →ₗ[ZMod 2] ZMod 2) (hf : Vanishes C f) :
    Vanishes C (f + k) ↔ Vanishes C k := by
  constructor
  · intro h x hx
    simpa [LinearMap.add_apply, hf x hx] using h x hx
  · intro h x hx
    simp [LinearMap.add_apply, hf x hx, h x hx]

theorem vanishes_add_iff_of_right (C : Submodule (ZMod 2) M)
    (f k : M →ₗ[ZMod 2] ZMod 2) (hk : Vanishes C k) :
    Vanishes C (f + k) ↔ Vanishes C f := by
  constructor
  · intro h x hx
    simpa [LinearMap.add_apply, hk x hx] using h x hx
  · intro h x hx
    simp [LinearMap.add_apply, hk x hx, h x hx]

theorem simultaneous_one (C : Submodule (ZMod 2) M)
    (f g : M →ₗ[ZMod 2] ZMod 2)
    (hf : ∃ x ∈ C, f x ≠ 0) (hg : ∃ x ∈ C, g x ≠ 0) :
    ∃ x ∈ C, f x = 1 ∧ g x = 1 := by
  obtain ⟨x, hx, hfx⟩ := hf
  obtain ⟨y, hy, hgy⟩ := hg
  have hx1 := bit_eq_one_of_ne_zero _ hfx
  have hy1 := bit_eq_one_of_ne_zero _ hgy
  by_cases h : g x = 0
  · by_cases h' : f y = 0
    · refine ⟨x+y, C.add_mem hx hy, ?_, ?_⟩
      · simp [map_add, hx1, h']
      · simp [map_add, h, hy1]
    · exact ⟨y, hy, bit_eq_one_of_ne_zero _ h', hy1⟩
  · exact ⟨x, hx, hx1, bit_eq_one_of_ne_zero _ h⟩

theorem pair_perturbation
    (P Q : Submodule (ZMod 2) M) (v : I → M)
    (f g k : M →ₗ[ZMod 2] ZMod 2)
    (hcover : ∀ h : M →ₗ[ZMod 2] ZMod 2, (∀ i, h (v i) = 1) →
      Vanishes P h ∨ Vanishes Q h)
    (hfp : Vanishes P f) (hgq : Vanishes Q g)
    (hfq : ¬ Vanishes Q f) (hgp : ¬ Vanishes P g)
    (hfv : ∀ i, f (v i) = 1) (hgv : ∀ i, g (v i) = 1)
    (hkv : ∀ i, k (v i) = 0) :
    (Vanishes P k ∧ Vanishes Q k) ∨
      (Vanishes P (g+k) ∧ Vanishes Q (f+k)) := by
  have hfk : ∀ i, (f+k) (v i) = 1 := by
    intro i
    simp [LinearMap.add_apply, hfv i, hkv i]
  have hgk : ∀ i, (g+k) (v i) = 1 := by
    intro i
    simp [LinearMap.add_apply, hgv i, hkv i]
  by_cases hp : Vanishes P k
  · have hnp : ¬ Vanishes P (g+k) :=
      fun h => hgp ((vanishes_add_iff_of_right P g k hp).mp h)
    have hq := (hcover (g+k) hgk).resolve_left hnp
    exact Or.inl ⟨hp, (vanishes_add_iff_of_left Q g k hgq).mp hq⟩
  · have hnp : ¬ Vanishes P (f+k) :=
      fun h => hp ((vanishes_add_iff_of_left P f k hfp).mp h)
    have hq := (hcover (f+k) hfk).resolve_left hnp
    have hnq : ¬ Vanishes Q k :=
      fun h => hfq ((vanishes_add_iff_of_right Q f k h).mp hq)
    have hnq' : ¬ Vanishes Q (g+k) :=
      fun h => hnq ((vanishes_add_iff_of_left Q g k hgq).mp h)
    exact Or.inr ⟨(hcover (g+k) hgk).resolve_right hnq', hq⟩

theorem mem_of_all_vanishing (T : Submodule (ZMod 2) M) (x : M)
    (h : ∀ k : M →ₗ[ZMod 2] ZMod 2, T ≤ LinearMap.ker k → k x = 0) :
    x ∈ T := by
  by_contra hx
  obtain ⟨k, hk, hT⟩ := Submodule.exists_le_ker_of_notMem hx
  exact hk (h k hT)

theorem pair_difference_mem
    (P Q : Submodule (ZMod 2) M) (v : I → M)
    (f g : M →ₗ[ZMod 2] ZMod 2)
    (hcover : ∀ h : M →ₗ[ZMod 2] ZMod 2, (∀ i, h (v i) = 1) →
      Vanishes P h ∨ Vanishes Q h)
    (hfp : Vanishes P f) (hgq : Vanishes Q g)
    (hfq : ¬ Vanishes Q f) (hgp : ¬ Vanishes P g)
    (hfv : ∀ i, f (v i) = 1) (hgv : ∀ i, g (v i) = 1)
    (x y : M) (hx : x ∈ P) (hy : y ∈ Q) (hgx : g x = 1) (hfy : f y = 1) :
    x-y ∈ Submodule.span (ZMod 2) (Set.range v) := by
  apply mem_of_all_vanishing
  intro k hk
  have hkv : ∀ i, k (v i) = 0 :=
    fun i => LinearMap.mem_ker.mp (hk (Submodule.subset_span ⟨i,rfl⟩))
  rcases pair_perturbation P Q v f g k hcover hfp hgq hfq hgp hfv hgv hkv with h|h
  · rw [map_sub, h.1 x hx, h.2 y hy, sub_self]
  · have ax : (1 : ZMod 2) + k x = 0 := by
      simpa [LinearMap.add_apply, hgx] using h.1 x hx
    have ay : (1 : ZMod 2) + k y = 0 := by
      simpa [LinearMap.add_apply, hfy] using h.2 y hy
    have heq : k x = k y := add_left_cancel (ax.trans ay.symm)
    rw [map_sub, heq, sub_self]

theorem pair_span_containment
    (P Q : Submodule (ZMod 2) M) (v : I → M)
    (f g : M →ₗ[ZMod 2] ZMod 2)
    (hcover : ∀ h : M →ₗ[ZMod 2] ZMod 2, (∀ i, h (v i) = 1) →
      Vanishes P h ∨ Vanishes Q h)
    (hfp : Vanishes P f) (hgq : Vanishes Q g)
    (hfq : ¬ Vanishes Q f) (hgp : ¬ Vanishes P g)
    (hfv : ∀ i, f (v i) = 1) (hgv : ∀ i, g (v i) = 1)
    (x : M) (hx : x ∈ P) (hgx : g x = 1) :
    P ⊔ Q ≤ Submodule.span (ZMod 2) (Set.range v) ⊔
      Submodule.span (ZMod 2) ({x} : Set M) := by
  let T := Submodule.span (ZMod 2) (Set.range v)
  let U := T ⊔ Submodule.span (ZMod 2) ({x} : Set M)
  change P ⊔ Q ≤ U
  have hTU : T ≤ U := le_sup_left
  have hxspanU : Submodule.span (ZMod 2) ({x} : Set M) ≤ U := le_sup_right
  have hv : ∀ i, v i ∈ U := fun i =>
    hTU (show v i ∈ T from Submodule.subset_span ⟨i,rfl⟩)
  have hxU : x ∈ U :=
    hxspanU (Submodule.subset_span (by simp))
  have hU : ∀ k : M →ₗ[ZMod 2] ZMod 2, U ≤ LinearMap.ker k →
      Vanishes P k ∧ Vanishes Q k := by
    intro k hk
    have hkv : ∀ i, k (v i) = 0 := fun i => LinearMap.mem_ker.mp (hk (hv i))
    have hkx : k x = 0 := LinearMap.mem_ker.mp (hk hxU)
    rcases pair_perturbation P Q v f g k hcover hfp hgq hfq hgp hfv hgv hkv with h|h
    · exact h
    · have hz : (1 : ZMod 2) = 0 := by
        simpa [LinearMap.add_apply, hgx, hkx] using h.1 x hx
      exact (one_ne_zero hz).elim
  apply sup_le
  · intro w hw
    exact mem_of_all_vanishing U w (fun k hk => (hU k hk).1 w hw)
  · intro w hw
    exact mem_of_all_vanishing U w (fun k hk => (hU k hk).2 w hw)

theorem pair_nonzero_quotient
    (P Q : Submodule (ZMod 2) M) (v : I → M)
    (f g : M →ₗ[ZMod 2] ZMod 2)
    (hfp : Vanishes P f) (hgq : Vanishes Q g)
    (hfv : ∀ i, f (v i) = 1) (hgv : ∀ i, g (v i) = 1)
    (x y : M) (hx : x ∈ P) (hy : y ∈ Q) (hgx : g x = 1) (hfy : f y = 1) :
    x ∉ Submodule.span (ZMod 2) (Set.range v) ∧
    y ∉ Submodule.span (ZMod 2) (Set.range v) ∧ f (x-y) ≠ 0 := by
  have hd : Submodule.span (ZMod 2) (Set.range v) ≤ LinearMap.ker (f-g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change v i ∈ LinearMap.ker (f-g)
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply, hfv i, hgv i, sub_self]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hz := LinearMap.mem_ker.mp (hd h)
    rw [LinearMap.sub_apply, hfp x hx, hgx] at hz
    exact (by decide : (0 : ZMod 2)-1 ≠ 0) hz
  · intro h
    have hz := LinearMap.mem_ker.mp (hd h)
    rw [LinearMap.sub_apply, hfy, hgq y hy] at hz
    exact (by decide : (1 : ZMod 2)-0 ≠ 0) hz
  · rw [map_sub, hfp x hx, hfy]
    decide

theorem relative_perturbation
    (B : Submodule (ZMod 2) M)
    (C : I → Submodule (ZMod 2) M) (D : J → Submodule (ZMod 2) M)
    (f0 k : M →ₗ[ZMod 2] ZMod 2) (v : J → M)
    (hC : ∀ i, C i ≤ B) (h0 : ∀ i, ∃ x ∈ C i, f0 x ≠ 0)
    (hv : ∀ j, v j ∈ D j) (hk : Vanishes B k)
    (hval : ∀ j, k (v j) = 1-f0 (v j)) :
    ∃ f : M →ₗ[ZMod 2] ZMod 2,
      (∀ i, ∃ x ∈ C i, f x ≠ 0) ∧ (∀ j, ∃ x ∈ D j, f x ≠ 0) := by
  refine ⟨f0+k, ?_, ?_⟩
  · intro i
    obtain ⟨x,hx,hfx⟩ := h0 i
    exact ⟨x,hx,by simpa [LinearMap.add_apply, hk x (hC i hx)] using hfx⟩
  · intro j
    refine ⟨v j,hv j,?_⟩
    have hh : (f0+k) (v j) = 1 := by
      rw [LinearMap.add_apply, hval j]
      ring
    rw [hh]
    exact one_ne_zero

#print axioms simultaneous_one
#print axioms pair_perturbation
#print axioms mem_of_all_vanishing
#print axioms pair_difference_mem
#print axioms pair_span_containment
#print axioms pair_nonzero_quotient
#print axioms relative_perturbation

end Erdos165.PrivateSigning
