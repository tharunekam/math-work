import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.KloTrace
import Mathlib

namespace MathFleet.W23.A401119

section

open scoped BigOperators
variable {K : Type*}

def kloConicForm [Field K] (u v : K) : K := u^2+u*v+v^2

theorem klo_conic_symm [Field K] (u v : K) : kloConicForm u v=kloConicForm v u := by
  unfold kloConicForm
  ring

theorem klo_conic_shear [Field K] [CharP K 2] (u v : K) :
    kloConicForm u (v+u)=kloConicForm u v := by
  have hs : (v+u)^2=v^2+u^2 := by
    change (v+u)^(2^1)=v^(2^1)+u^(2^1)
    rw [add_pow_char_pow]
  calc
    _=kloConicForm u v+(u^2+u^2) := by unfold kloConicForm; rw [hs]; ring
    _=_ := by rw [CharTwo.add_self_eq_zero,add_zero]

theorem klo_conic_zero_iff [Field K] [CharP K 2] (v : K) :
    kloConicForm 0 v=1 ↔ v=1 := by
  constructor
  · intro h
    have hv : v^2=1 := by simpa [kloConicForm] using h
    have hmul : (v-1)*(v+1)=0 := by
      calc
        _=v^2-1 := by ring
        _=0 := by rw [hv,sub_self]
    rcases mul_eq_zero.mp hmul with h | h
    · exact sub_eq_zero.mp h
    · exact CharTwo.add_eq_zero.mp h
  · rintro rfl
    simp [kloConicForm]

theorem klo_conic_scale_iff [Field K] [CharP K 2] {u : K} (hu : u≠0) (t : K) :
    kloConicForm u (u*t)=1 ↔ t^2+t=1+(u⁻¹)^2 := by
  have hse : (1+(u⁻¹)^2)*u^2=u^2+1 := by
    rw [add_mul,one_mul,← mul_pow,inv_mul_cancel₀ hu,one_pow]
  constructor
  · intro h
    apply mul_right_cancel₀ (pow_ne_zero 2 hu)
    calc
      _=(u^2+u^2)+(t^2+t)*u^2 := by rw [CharTwo.add_self_eq_zero,zero_add]
      _=u^2+kloConicForm u (u*t) := by unfold kloConicForm; ring
      _=u^2+1 := by rw [h]
      _=_ := hse.symm
  · intro h
    calc
      _=u^2+(t^2+t)*u^2 := by unfold kloConicForm; ring
      _=u^2+(u^2+1) := by rw [h,hse]
      _=1 := by rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem klo_as_fiber_size [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (χ : K → ℤ) (hs : ∀ x, χ x=1 ∨ χ x= -1)
    (hA : ∀ z, (∃ y : K, y^2+y=z) ↔ χ z=1) (z : K) :
    (∑ v : K, if v^2+v=z then (1:ℤ) else 0)=1+χ z := by
  by_cases h : ∃ y : K, y^2+y=z
  · have hz := (hA z).mp h
    obtain ⟨y,hy⟩ := h
    have hn : y≠y+1 := fun h => zero_ne_one (add_left_cancel ((add_zero y).trans h))
    have hp (v : K) : v^2+v=z ↔ v=y ∨ v=y+1 := by
      rw [← klo_denominator_equal,inv_inj,←hy]
      constructor <;> intro h
      · linear_combination -h
      · linear_combination -h
    calc
      _=∑ v : K, ((if v=y then (1:ℤ) else 0)+(if v=y+1 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hp]
        by_cases h0 : v=y
        · subst v
          simp [hn]
        by_cases h1 : v=y+1
        · subst v
          simp [Ne.symm hn]
        simp [h0,h1]
      _=_ := by rw [Finset.sum_add_distrib,hz]; simp
  · have hz : χ z= -1 := (hs z).resolve_left (fun hh => h ((hA z).mpr hh))
    have hne (v : K) : v^2+v≠z := fun hv => h ⟨v,hv⟩
    simp [hne,hz]

theorem klo_AS_sign_square_input [Field K] (χ : K → ℤ)
    (ha : ∀ x y, χ (x+y)=χ x*χ y) (hs : ∀ x, χ x=1 ∨ χ x= -1)
    (hA : ∀ z, (∃ y : K, y^2+y=z) ↔ χ z=1) (x : K) : χ (x^2)=χ x := by
  have hh := (hA (x^2+x)).mp ⟨x,rfl⟩
  rw [ha] at hh
  rcases hs x with h|h <;> rw [h] at hh ⊢ <;> omega

theorem klo_conic_row [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (χ : K → ℤ) (ha : ∀ x y, χ (x+y)=χ x*χ y) (hs : ∀ x, χ x=1 ∨ χ x= -1)
    (hA : ∀ z, (∃ y : K, y^2+y=z) ↔ χ z=1) (u : K) :
    (∑ v : K, if kloConicForm u v=1 then (1:ℤ) else 0) = 1+χ 1*kloInvPhase χ u := by
  by_cases hu : u=0
  · subst u
    simp [klo_conic_zero_iff,kloInvPhase]
  calc
    _=∑ t : K, if kloConicForm u (u*t)=1 then (1:ℤ) else 0 :=
      ((Equiv.mulLeft₀ u hu).sum_comp (fun v : K => if kloConicForm u v=1 then (1:ℤ) else 0)).symm
    _=∑ t : K, if t^2+t=1+(u⁻¹)^2 then (1:ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [klo_conic_scale_iff hu]
    _=1+χ (1+(u⁻¹)^2) := klo_as_fiber_size χ hs hA _
    _=_ := by rw [ha,klo_AS_sign_square_input χ ha hs hA,kloInvPhase,if_neg hu]

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def kloConicSum (w : K → K → ℤ) : ℤ :=
  ∑ u : K, ∑ v : K, if kloConicForm u v=1 then w u v else 0

def kloGoodConic (χ : K → ℤ) : Finset (K × K) :=
  Finset.univ.filter (fun p => kloConicForm p.1 p.2=1 ∧ χ p.1=1 ∧ χ p.2=1)

theorem klo_good_conic_card_sum (χ : K → ℤ) :
    ((kloGoodConic χ).card:ℤ)=
      ∑ u : K, ∑ v : K, if kloConicForm u v=1 ∧ χ u=1 ∧ χ v=1 then (1:ℤ) else 0 := by
  calc
    _=∑ p ∈ kloGoodConic χ, (1:ℤ) := by simp
    _=∑ p : K × K, if kloConicForm p.1 p.2=1 ∧ χ p.1=1 ∧ χ p.2=1 then (1:ℤ) else 0 := by
      rw [kloGoodConic,Finset.sum_filter]
    _=_ := Finset.sum_finset_product' Finset.univ Finset.univ (fun _ => Finset.univ) (fun _ => by simp)

theorem klo_conic_sum_first [CharP K 2] (χ : K → ℤ)
    (ha : ∀ x y, χ (x+y)=χ x*χ y) (hs : ∀ x, χ x=1 ∨ χ x= -1)
    (hA : ∀ z, (∃ y : K, y^2+y=z) ↔ χ z=1) (f : K → ℤ) :
    kloConicSum (fun u _ => f u)=∑ u, f u*(1+χ 1*kloInvPhase χ u) := by
  unfold kloConicSum
  apply Finset.sum_congr rfl
  intro u _
  rw [←klo_conic_row χ ha hs hA u,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> ring

theorem klo_inverse_phase_sum (χ : K → ℤ) (h0 : χ 0=1) (hz : (∑ x : K, χ x)=0) :
    (∑ x : K, kloInvPhase χ x)= -1 := by
  have hp (x : K) : kloInvPhase χ x=χ x⁻¹-(if x=0 then (1:ℤ) else 0) := by
    by_cases hx : x=0
    · subst x
      simp [kloInvPhase,h0]
    · simp [kloInvPhase,hx]
  simp_rw [hp,Finset.sum_sub_distrib]
  rw [show (∑ x : K, χ x⁻¹)=(∑ x : K, χ x) from (Equiv.inv K).sum_comp χ,hz]
  simp

theorem klo_conic_affine_count [CharP K 2] (χ : K → ℤ)
    (h0 : χ 0=1) (ha : ∀ x y, χ (x+y)=χ x*χ y)
    (hs : ∀ x, χ x=1 ∨ χ x= -1) (hz : (∑ x : K, χ x)=0)
    (hA : ∀ z, (∃ y : K, y^2+y=z) ↔ χ z=1) :
    kloConicSum (fun (_ _ : K) => 1)=(Fintype.card K:ℤ)-χ 1 := by
  rw [klo_conic_sum_first χ ha hs hA (fun _ => 1)]
  simp only [one_mul,Finset.sum_add_distrib,←Finset.mul_sum,klo_inverse_phase_sum χ h0 hz]
  simp
  ring

theorem klo_conic_first_character [CharP K 2] (χ : K → ℤ)
    (ha : ∀ x y, χ (x+y)=χ x*χ y) (hs : ∀ x, χ x=1 ∨ χ x= -1)
    (hz : (∑ x : K, χ x)=0) (hA : ∀ z, (∃ y : K, y^2+y=z) ↔ χ z=1) :
    kloConicSum (fun u _ => χ u)=χ 1*binaryKloosterman χ 1 := by
  rw [klo_conic_sum_first χ ha hs hA χ]
  calc
    _=(∑ u : K, χ u)+χ 1*(∑ u : K, kloInvPhase χ u*χ u) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _=_ := by simp only [hz,zero_add,binaryKloosterman,kloSpectral,id_eq,one_mul]

theorem klo_conic_swap_sum (f : K → ℤ) :
    kloConicSum (fun _ v => f v)=kloConicSum (fun u _ => f u) := by
  unfold kloConicSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [klo_conic_symm v u]

theorem klo_conic_shear_sum [CharP K 2] (f : K → ℤ) :
    kloConicSum (fun u v => f (u+v))=kloConicSum (fun _ v => f v) := by
  unfold kloConicSum
  apply Finset.sum_congr rfl
  intro u _
  calc
    _=∑ v : K, if kloConicForm u (v+u)=1 then f (v+u) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [klo_conic_shear,add_comm u v]
    _=_ := (Equiv.addRight u).sum_comp (fun v : K => if kloConicForm u v=1 then f v else 0)

theorem klo_conic_sum_add (f g : K → K → ℤ) :
    kloConicSum (fun u v => f u v+g u v)=kloConicSum f+kloConicSum g := by
  unfold kloConicSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> ring

theorem klo_conic_count_identity [CharP K 2] (χ : K → ℤ)
    (h0 : χ 0=1) (ha : ∀ x y, χ (x+y)=χ x*χ y)
    (hs : ∀ x, χ x=1 ∨ χ x= -1) (hz : (∑ x : K, χ x)=0)
    (hA : ∀ z, (∃ y : K, y^2+y=z) ↔ χ z=1) :
    4*((kloGoodConic χ).card:ℤ)=(Fintype.card K:ℤ)-χ 1+3*χ 1*binaryKloosterman χ 1 := by
  calc
    _=kloConicSum (fun u v => 1+χ u+χ v+χ (u+v)) := by
      rw [klo_good_conic_card_sum,Finset.mul_sum]
      unfold kloConicSum
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [ha]
      rcases hs u with hu|hu <;> rcases hs v with hv|hv <;>
        rw [hu,hv] <;> split_ifs <;> omega
    _=kloConicSum (fun (_ _ : K) => 1)+kloConicSum (fun u _ => χ u)+
        kloConicSum (fun _ v => χ v)+kloConicSum (fun u v => χ (u+v)) := by
      rw [klo_conic_sum_add (fun u v => 1+χ u+χ v) (fun u v => χ (u+v)),
        klo_conic_sum_add (fun u _ => 1+χ u) (fun _ v => χ v),
        klo_conic_sum_add (fun _ _ => 1) (fun u _ => χ u)]
    _=_ := by
      rw [klo_conic_shear_sum,klo_conic_swap_sum,klo_conic_first_character χ ha hs hz hA,
        klo_conic_affine_count χ h0 ha hs hz hA]
      ring

end

section

open scoped BigOperators

theorem klo_trace_sign_one_iff (m : ℕ) (x : GaloisField 2 m) :
    kloTraceSign m x=1 ↔ Algebra.trace (ZMod 2) (GaloisField 2 m) x=0 := by
  unfold kloTraceSign
  split_ifs with h <;> simp [h]

theorem klo_trace_sign_cases (m : ℕ) (x : GaloisField 2 m) :
    kloTraceSign m x=1 ∨ kloTraceSign m x= -1 := by
  unfold kloTraceSign
  split_ifs <;> simp

noncomputable def kloTraceZeroConic (m : ℕ) [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] :
    Finset (GaloisField 2 m × GaloisField 2 m) :=
  Finset.univ.filter (fun p => kloConicForm p.1 p.2=1 ∧
    Algebra.trace (ZMod 2) (GaloisField 2 m) p.1=0 ∧ Algebra.trace (ZMod 2) (GaloisField 2 m) p.2=0)

noncomputable def kloTraceSumConic (m : ℕ) [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] :
    Finset (GaloisField 2 m × GaloisField 2 m) :=
  Finset.univ.filter (fun p => kloConicForm p.1 p.2=1 ∧ asTraceSum m p.1=0 ∧ asTraceSum m p.2=0)

theorem klo_good_eq_trace_conic (m : ℕ) [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] :
    kloGoodConic (kloTraceSign m)=kloTraceZeroConic m := by
  ext p
  simp only [kloGoodConic,kloTraceZeroConic,Finset.mem_filter,klo_trace_sign_one_iff]

theorem klo_trace_conic_eq_trace_sum {m : ℕ} (hm : m≠0) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] : kloTraceZeroConic m=kloTraceSumConic m := by
  have h (x : GaloisField 2 m) :
      Algebra.trace (ZMod 2) (GaloisField 2 m) x=0 ↔ asTraceSum m x=0 :=
    (galoisField_artinSchreier_iff_algebraTrace hm x).symm.trans (galoisField_artinSchreier_iff hm x)
  ext p
  simp only [kloTraceZeroConic,kloTraceSumConic,Finset.mem_filter,h]

theorem galois_conic_character_identity {m : ℕ} (hm : m≠0) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] :
    4*((kloTraceZeroConic m).card:ℤ) =
      (2:ℤ)^m-kloTraceSign m 1+3*kloTraceSign m 1*binaryKloosterman (kloTraceSign m) 1 := by
  have hzero : (∑ u : GaloisField 2 m, kloTraceSign m u)=0 := by
    simpa using klo_trace_sign_orthogonal m 1
  have hA (z : GaloisField 2 m) : (∃ y : GaloisField 2 m, y^2+y=z) ↔ kloTraceSign m z=1 :=
    (galoisField_artinSchreier_iff_algebraTrace hm z).trans (klo_trace_sign_one_iff m z).symm
  have h := klo_conic_count_identity (kloTraceSign m) (klo_trace_sign_zero m)
    (klo_trace_sign_add m) (klo_trace_sign_cases m) hzero hA
  have hc : Fintype.card (GaloisField 2 m)=2^m := by
    simpa only [Nat.card_eq_fintype_card] using GaloisField.card 2 m hm
  have hcz : (Fintype.card (GaloisField 2 m):ℤ)=(2:ℤ)^m := by exact_mod_cast hc
  rw [klo_good_eq_trace_conic,hcz] at h
  exact h

theorem galois_trace_zero_conic_at_least_ten {m : ℕ} (hm : 9 ≤ m)
    [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] :
    10 ≤ (kloTraceZeroConic m).card :=
  galois_klo_ten_pairs_of_identity hm (klo_trace_sign_cases m 1) (galois_conic_character_identity (by omega))

theorem galois_trace_sum_conic_at_least_ten {m : ℕ} (hm : 9 ≤ m)
    [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] :
    10 ≤ (kloTraceSumConic m).card := by
  rw [←klo_trace_conic_eq_trace_sum (by omega : m≠0)]
  exact galois_trace_zero_conic_at_least_ten hm

end

end MathFleet.W23.A401119
