import OddFootprintObserverAxis

noncomputable section
namespace Erdos132.DiameterObserverReflection
open Finset
open scoped Classical ComplexConjugate BigOperators

/-- Rotations permuting a nonempty footprint of nonzero complex sites have
order dividing its cardinality, by taking the product of the retained sites. -/
theorem retained_rotation_power (T : Finset ℂ) {u : ℂ} (un : u≠0)
    (nz : ∀z∈T,z≠0) (keep : ∀z∈T,u*z∈T) : u^T.card=1 := by
  classical
  have sub : T.image (fun z=>u*z)⊆T := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact keep _ hv
  have inj : Function.Injective (fun z : ℂ=>u*z) := fun _ _ eq=>mul_left_cancel₀ un eq
  have whole : T.image (fun z=>u*z)=T := eq_of_subset_of_card_le sub
    (by rw [card_image_of_injective _ inj])
  have perm : (∏z∈T,u*z)=∏z∈T,z := by
    have h := congrArg (fun A : Finset ℂ=>∏z∈A,z) whole
    rw [prod_image (fun a _ b _ e=>inj e)] at h
    exact h
  rw [prod_mul_distrib,prod_const] at perm
  exact mul_right_cancel₀ (prod_ne_zero_iff.mpr nz) (perm.trans (one_mul _).symm)

/-- A finite odd-order footprint with coprime occupancy admits at most one
noncentral observer whose doubled spokes fill a prescribed finite palette. -/
theorem unique_doubled_odd_observer (n : ℕ) (odd : Odd n) (T : Finset ℂ) (B : Finset ℝ)
    (coprime : Nat.Coprime n T.card) (broad : 1<B.card) (size : T.card=2*B.card)
    (circle : ∀z∈T,‖z‖=1) (roots : ∀z∈T,z^n=1)
    (w v : ℂ) (wn : w≠0) (vn : v≠0) (left : ∀z∈T,dist z w^2∈B)
    (right : ∀z∈T,dist z v^2∈B) : w=v := by
  classical
  have nonempty : T.Nonempty := card_pos.mp (by omega)
  have nz (z : ℂ) (hz : z∈T) : z≠0 := norm_ne_zero_iff.mp (by rw [circle z hz];norm_num)
  obtain ⟨wr,wm⟩ := saturated_root_reflection T B wn nonempty size circle roots left
  obtain ⟨vr,vm⟩ := saturated_root_reflection T B vn nonempty size circle roots right
  let k := w/conj w
  let l := v/conj v
  let u := k*conj l
  have lw : l*conj l=1 := by
    have vc : conj v≠0 := by intro eq; apply vn; simpa using congrArg (fun z : ℂ=>conj z) eq
    simp only [l,map_div₀,Complex.conj_conj]
    field_simp [vn,vc]
  have power : u^n=1 := by
    change ((w/conj w)*conj (v/conj v))^n=1
    rw [mul_pow,wr,←map_pow,vr,map_one,one_mul]
  have nonzero : u≠0 := by
    intro eq
    have np : n≠0 := fun e=>by simpa [e] using odd
    rw [eq,zero_pow np] at power
    exact zero_ne_one power
  have kept (z : ℂ) (hz : z∈T) : u*z∈T := by
    have mem := (wm _ (vm z hz).1).1
    simpa only [mirror,map_mul,Complex.conj_conj,k,l,u,mul_assoc] using mem
  have cardinal := retained_rotation_power T nonzero nz kept
  have divides := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one power) (orderOf_dvd_of_pow_eq_one cardinal)
  rw [coprime.gcd_eq_one] at divides
  have trivial : u=1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one divides)
  have same : k=l := by
    calc
      k = k*(l*conj l) := by rw [lw,mul_one]
      _ = u*l := by dsimp [u];ring
      _ = l := by rw [trivial,one_mul]
  have sw := saturated_spoke_image T B wn circle size left
  have sv := saturated_spoke_image T B vn circle size right
  rcases same_axis_positions T B broad circle w v wn vn same sw sv with yes|anti
  · exact yes.symm
  obtain ⟨p,hp⟩ := nonempty
  have label := right p hp
  obtain ⟨q,hq,hit⟩ := mem_image.mp (sw.symm ▸ label)
  have equal : dist (-p) w=dist q w := by
    have d : dist p v^2=dist (-p) w^2 := by rw [anti,←dist_neg_neg p (-w),neg_neg]
    simpa only [Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt (d.symm.trans hit.symm)
  have forbidden : (-p)^n≠1 := by
    rw [odd.neg_pow,roots _ hp]
    norm_num
  by_cases existsEq : -p=q
  · exact (forbidden (existsEq.symm ▸ roots q hq)).elim
  have reflected := mirror_mate wn (circle q hq) (by simpa using circle p hp) existsEq equal
  exact (forbidden (reflected.symm ▸ roots _ (wm q hq).1)).elim

end Erdos132.DiameterObserverReflection
#print axioms Erdos132.DiameterObserverReflection.retained_rotation_power
#print axioms Erdos132.DiameterObserverReflection.unique_doubled_odd_observer
