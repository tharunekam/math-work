import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic

namespace BealCM

/-- The lower-numbered ramification groups for a valuation-preserving action:
g is in G_n if every integral element moves by valuation at least n+1. -/
def lowerInertiaGroup {K G : Type*} [Field K] [Group G] [MulSemiringAction G K]
    (v : AddValuation K (WithTop ℤ)) (hi : ∀ g : G, ∀ x : K, v(g • x)=v x)
    (n : ℕ) : Subgroup G where
  carrier := {g | ∀ x : K, 0≤v x → ((n+1:ℕ):WithTop ℤ)≤v(g • x-x)}
  one_mem' := by intro x _; simp
  mul_mem' {g h} hg hh := by
    intro x hx
    have hhx : 0≤v(h • x) := by rw [hi]; exact hx
    have he : (g*h) • x-x=(g • (h • x)-h • x)+(h • x-x) := by rw [mul_smul]; ring
    rw [he]
    exact v.map_le_add (hg _ hhx) (hh _ hx)
  inv_mem' {g} hg := by
    intro x hx
    have hy : 0≤v(g⁻¹ • x) := by rw [hi]; exact hx
    have hz := hg _ hy
    rw [smul_inv_smul] at hz
    rw [v.map_sub_swap]
    exact hz

theorem two_value_above_three {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (h : 0<v (3:K)) : v (2:K)=0 := by
  have hh : v (-1:K)<v (3:K) := by simpa using h
  rw [show (2:K)=3+(-1) by ring,v.map_add_eq_of_lt_right hh]
  simp

/-- In a residue-characteristic-three extension, a wild move of a uniformizer
π by valuation i>1 changes its fourth power by exact valuation i+3.
The two factors of the fourth-power difference have valuations one and two. -/
theorem fourth_power_wild_difference {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (π π' : K) (i : ℤ)
    (h₂ : v (2:K)=0) (hp : v π=1) (hi : 1<i) (hd : v(π'-π)=(i:WithTop ℤ)) :
    v(π'^4-π^4)=((i+3:ℤ):WithTop ℤ) := by
  have hfirst : v(2*π)=1 := by simp [v.map_mul,h₂,hp]
  have hsmall : v(2*π)<v(π'-π) := by rw [hfirst,hd]; exact_mod_cast hi
  have hsum : v(π'+π)=1 := by
    rw [show π'+π=2*π+(π'-π) by ring,v.map_add_eq_of_lt_left hsmall,hfirst]
  have hsecond : v(2*π^2)=2 := by
    rw [v.map_mul,v.map_pow,h₂,hp]
    norm_num
  have hdiff : v((π'-π)*(π'+π))=((i+1:ℤ):WithTop ℤ) := by
    rw [v.map_mul,hd,hsum]
    norm_cast
  have hlt : v(2*π^2)<v((π'-π)*(π'+π)) := by
    rw [hsecond,hdiff]
    exact_mod_cast (by omega : (2:ℤ)<i+1)
  have hsquares : v(π'^2+π^2)=2 := by
    rw [show π'^2+π^2=2*π^2+(π'-π)*(π'+π) by ring,v.map_add_eq_of_lt_left hlt,hsecond]
  rw [show π'^4-π^4=(π'-π)*(π'+π)*(π'^2+π^2) by ring,v.map_mul,hdiff,hsquares]
  norm_cast
  <;> omega

/-- At the wild branch, use x=π⁴*u (unit u), whose actual normalized
displacement is six. The displacement bound on units and the noncancelling
leading term then determine the ramification number i(g)=3. -/
theorem three_wild_ramification_number {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (π π' u u' : K) (i : ℤ)
    (h₂ : v (2:K)=0) (hp : v π=1) (hp' : v π'=1) (hu : v u=0)
    (hi : 1<i) (hd : v(π'-π)=(i:WithTop ℤ)) (hunit : (i:WithTop ℤ)≤v(u'-u))
    (hmove : v(π'^4*u'-π^4*u)=6) : i=3 := by
  have hpow := fourth_power_wild_difference v π π' i h₂ hp hi hd
  have first : v((π'^4-π^4)*u)=((i+3:ℤ):WithTop ℤ) := by rw [v.map_mul,hpow,hu,add_zero]
  have hfour : v(π'^4)=4 := by rw [v.map_pow,hp']; norm_num
  have lo : ((i+4:ℤ):WithTop ℤ)≤v(π'^4*(u'-u)) := by
    rw [v.map_mul,hfour]
    have h := add_le_add_left hunit (4:WithTop ℤ)
    simpa [add_comm] using h
  have lt₀ : ((i+3:ℤ):WithTop ℤ)<((i+4:ℤ):WithTop ℤ) := by exact_mod_cast (by omega : i+3<i+4)
  have lt : v((π'^4-π^4)*u)<v(π'^4*(u'-u)) := by rw [first]; exact lt₀.trans_le lo
  rw [show π'^4*u'-π^4*u=(π'^4-π^4)*u+π'^4*(u'-u) by ring,
    v.map_add_eq_of_lt_left lt,first] at hmove
  have hh : i+3=6 := by exact_mod_cast hmove
  omega

/-- When the uniformizer witnesses the minimum movement of every integral
element, the computed value three is exactly membership in G₁ and G₂ and
nonmembership in G₃. -/
theorem three_wild_lower_filtration {K G : Type*} [Field K] [Group G] [MulSemiringAction G K]
    (v : AddValuation K (WithTop ℤ)) (hi : ∀ g : G, ∀ x : K, v(g • x)=v x)
    (g : G) (π : K) (hp : v π=1) (hg : v(g • π-π)=3)
    (hmin : ∀ x : K, 0≤v x → v(g • π-π)≤v(g • x-x)) :
    g∈lowerInertiaGroup v hi 1 ∧ g∈lowerInertiaGroup v hi 2 ∧ g∉lowerInertiaGroup v hi 3 := by
  constructor
  · intro x hx
    have h := hmin x hx
    rw [hg] at h
    exact (by norm_num : ((1+1:ℕ):WithTop ℤ)≤3).trans h
  constructor
  · intro x hx
    have h := hmin x hx
    simpa [hg] using h
  · intro h
    have bad := h π (by rw [hp]; norm_num)
    rw [hg] at bad
    norm_num at bad

#print axioms lowerInertiaGroup
#print axioms fourth_power_wild_difference
#print axioms three_wild_ramification_number
#print axioms three_wild_lower_filtration
end BealCM
