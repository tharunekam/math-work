import ThreeWildRamification

namespace BealCM

/-- Fixed residue representatives supply one uniformizer digit without
requiring an infinite series or assuming a monogenic integral closure. -/
theorem one_fixed_uniformizer_digit {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (σ : K →+* K) (π : K) (hp : v π=1)
    (rep : ∀ x : K, 0≤v x → ∃ c : K, σ c=c ∧ 1≤v(x-c))
    (x : K) (hx : 0≤v x) :
    ∃ c y : K, σ c=c ∧ 0≤v y ∧ x=c+π*y := by
  obtain ⟨c,hc,hc'⟩ := rep x hx
  have hn : π≠0 := by intro h; rw [h,v.map_zero] at hp; simpa using hp
  let y := (x-c)/π
  have hy : x-c=π*y := by dsimp [y]; field_simp
  have hval : 1≤1+v y := by rw [hy,v.map_mul,hp] at hc'; exact hc'
  have hy₀ : 0≤v y := by
    by_contra! h
    let ht : v y≠⊤ := (lt_of_lt_of_le h le_top).ne
    let d := (v y).untop ht
    have hd : (d:WithTop ℤ)=v y := WithTop.coe_untop _ _
    rw [← hd] at h hval
    have h₁ : (1:ℤ)≤1+d := by exact_mod_cast hval
    have h₂ : d<0 := by exact_mod_cast h
    omega
  exact ⟨c,y,hc,hy₀,by linear_combination hy⟩

/-- Finite iteration of residue digits proves the uniformizer minimum
criterion for every lower group. In particular the valuation computed for
the wild move of π bounds the movement of *every* integral element. -/
theorem lower_bound_from_fixed_residue_digits {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (σ : K →+* K) (hv : ∀ x, v(σ x)=v x)
    (π : K) (hp : v π=1)
    (rep : ∀ x : K, 0≤v x → ∃ c : K, σ c=c ∧ 1≤v(x-c))
    (n : ℕ) (hn : (n:WithTop ℤ)≤v(σ π-π)) :
    ∀ x : K, 0≤v x → (n:WithTop ℤ)≤v(σ x-x) := by
  induction n with
  | zero =>
    intro x hx
    exact v.map_le_sub (by simpa [hv] using hx) (by simpa using hx)
  | succ n ih =>
    intro x hx
    obtain ⟨c,y,hc,hy,hx'⟩ := one_fixed_uniformizer_digit v σ π hp rep x hx
    have hn' : (n:WithTop ℤ)≤v(σ π-π) := by
      exact le_trans (by exact_mod_cast Nat.le_succ n) hn
    have first : ((n+1:ℕ):WithTop ℤ)≤v((σ π-π)*σ y) := by
      rw [v.map_mul,hv]
      simpa using add_le_add hn hy
    have second : ((n+1:ℕ):WithTop ℤ)≤v(π*(σ y-y)) := by
      rw [v.map_mul,hp]
      have h := add_le_add_left (ih hn' y hy) (1:WithTop ℤ)
      simpa [add_comm] using h
    have eq : σ x-x=(σ π-π)*σ y+π*(σ y-y) := by
      rw [hx',map_add,map_mul,hc]; ring
    rw [eq]
    exact v.map_le_add first second

/-- In a totally ramified extension the residue field is unchanged; choosing
a preimage of a residue in the fixed base supplies the exact hypothesis for
the digit argument. -/
theorem fixed_representatives_of_residue_surjection {K O F k : Type*}
    [Field K] [CommRing O] [CommRing F] [Field k]
    (v : AddValuation K (WithTop ℤ)) (σ : K →+* K) (incl : O →+* K)
    (base : F →+* O) (red : O →+* k) (hintegral : ∀ x : K, 0≤v x → ∃ y, incl y=x)
    (hres : Function.Surjective (red.comp base)) (hf : ∀ y, σ (incl (base y))=incl (base y))
    (hker : ∀ y, red y=0 → 1≤v(incl y)) :
    ∀ x : K, 0≤v x → ∃ c : K, σ c=c ∧ 1≤v(x-c) := by
  intro x hx
  obtain ⟨y,rfl⟩ := hintegral x hx
  obtain ⟨z,hz⟩ := hres (red y)
  have he : red (y-base z)=0 := by rw [map_sub]; exact sub_eq_zero.mpr hz.symm
  exact ⟨incl (base z),hf z,by simpa using hker _ he⟩

/-- Exact break three from the geometric values v(r-c)=4, v(σr-r)=6
after clearing four uniformizer powers. The lower bound on the unit factor
is now a *consequence* of the residue-field hypothesis. -/
theorem wild_number_three_from_residue {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (σ : K →+* K) (hv : ∀ x, v(σ x)=v x) (π u : K) (hp : v π=1) (hu : v u=0)
    (h₃ : 0<v (3:K)) (i : ℕ) (hi : 1<i) (hd : v(σ π-π)=(i:WithTop ℤ))
    (rep : ∀ x : K, 0≤v x → ∃ c : K, σ c=c ∧ 1≤v(x-c))
    (hmove : v(σ (π^4*u)-π^4*u)=6) : i=3 := by
  have hm := lower_bound_from_fixed_residue_digits v σ hv π hp rep i hd.ge u (by rw [hu])
  have hσ : v (σ π)=1 := (hv π).trans hp
  have di : v(σ π-π)=((i:ℤ):WithTop ℤ) := by simpa using hd
  have hci : ((i:ℤ):WithTop ℤ)≤v(σ u-u) := by simpa using hm
  have he := three_wild_ramification_number v π (σ π) u (σ u) (i:ℤ)
    (two_value_above_three v h₃) hp hσ hu (by exact_mod_cast hi) di hci (by simpa using hmove)
  exact_mod_cast he

#print axioms lower_bound_from_fixed_residue_digits
#print axioms fixed_representatives_of_residue_surjection
#print axioms wild_number_three_from_residue
end BealCM
