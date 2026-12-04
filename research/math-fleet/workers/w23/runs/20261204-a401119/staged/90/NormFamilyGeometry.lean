import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.NormFamilyAnalytic
import FleetResearch.W23.A401119.NormFamilyCounting
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]
open Polynomial

noncomputable def conicCubicZeros (K : Type*) [Field K] : Finset K := by
  classical
  exact (Polynomial.X^3+Polynomial.X+1 : K[X]).roots.toFinset

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem conic_square_one {u : K} (h : u^2=1) : u=1 := by
  have h2 : (u+1)^2=0 := by
    change (u+1)^(2^1)=0
    rw [add_pow_char_pow,one_pow,show u^(2^1)=1 from h,CharTwo.add_self_eq_zero]
  exact CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero h2)

theorem conic_boundary_three [DecidableEq K] {u v : K}
    (h : u^2+u*v+v^2=1) (hb : u=0 ∨ v=0 ∨ u=v) :
    (u,v) ∈ ({(0,1),(1,0),(1,1)} : Finset (K×K)) := by
  rcases hb with e|e|e
  · subst u
    have j : v=1 := conic_square_one (by simpa using h)
    simp [j]
  · subst v
    have j : u=1 := conic_square_one (by simpa using h)
    simp [j]
  · subst v
    have j : u=1 := conic_square_one (by simpa only [←pow_two,CharTwo.add_self_eq_zero,zero_add] using h)
    simp [j]

end

section

variable {K : Type*} [Field K] [CharP K 2]
open Polynomial

omit [CharP K 2] in
theorem conic_cubic_poly_degree :
    (X^3+X+1 : K[X]).natDegree=3 := by compute_degree!

omit [CharP K 2] in
theorem conic_cubic_roots_le : (conicCubicZeros K).card ≤ 3 := by
  classical
  calc
    _ ≤ (X^3+X+1 : K[X]).roots.card := Multiset.toFinset_card_le _
    _ ≤ _ := (Polynomial.card_roots' _).trans_eq conic_cubic_poly_degree

omit [CharP K 2] in
theorem conic_cubic_bad_set [DecidableEq K] :
    (conicCubicZeros K).offDiag.card ≤ 6 := by
  rw [Finset.offDiag_card,show (conicCubicZeros K).card*(conicCubicZeros K).card-(conicCubicZeros K).card = (conicCubicZeros K).card*((conicCubicZeros K).card-1) by rw [Nat.mul_sub,Nat.mul_one]]
  have h := conic_cubic_roots_le (K:=K)
  have h' : (conicCubicZeros K).card - 1 ≤ 2 := by omega
  exact Nat.mul_le_mul h h'

omit [CharP K 2] in
theorem conic_cubic_root_mem {u : K} (h : 1+u+u^3=0) : u∈conicCubicZeros K := by
  classical
  let P : K[X] := X^3+X+1
  have hn : P≠0 := by
    intro e
    have hd : P.natDegree=3 := conic_cubic_poly_degree
    rw [e,natDegree_zero] at hd
    omega
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hn).mpr
  change P.eval u=0
  simpa [P,add_comm,add_left_comm,add_assoc] using h

theorem norm_eight_good_pair_of_ten [DecidableEq K] (good : Finset (K×K))
    (hcount : 10 ≤ good.card)
    (hc : ∀ p∈good, p.1^2+p.1*p.2+p.2^2=1) :
    ∃ p∈good, p.1≠0 ∧ p.2≠0 ∧ p.1≠p.2 ∧ 1+p.1+p.1^3≠0 := by
  classical
  let B : Finset (K×K) := {(0,1),(1,0),(1,1)}
  have hB : B.card ≤ 3 := by
    dsimp [B]
    calc
      _ ≤ ({(1,0),(1,1)} : Finset (K×K)).card+1 := Finset.card_insert_le _ _
      _ ≤ 3 := by have h:=Finset.card_insert_le (1,0) ({(1,1)} : Finset (K×K))
                  simp only [Finset.card_singleton] at h
                  omega
  by_contra! h
  have sub : good ⊆ B ∪ (conicCubicZeros K).offDiag := by
    intro p hp
    obtain ⟨u,v⟩:=p
    have eqC := hc (u,v) hp
    by_cases bd : u=0 ∨ v=0 ∨ u=v
    · exact Finset.mem_union_left _ (conic_boundary_three eqC bd)
    · push_neg at bd
      have hu := h (u,v) hp bd.1 bd.2.1 bd.2.2
      have hv : 1+v+v^3=0 := by
        change 1+u+u^3=0 at hu
        have e : 1+u+u^3=1+v+v^3 := by
          linear_combination (u-v)*eqC+CharTwo.add_self_eq_zero (u-v)
        exact e.symm.trans hu
      exact Finset.mem_union_right _ (Finset.mem_offDiag.mpr
        ⟨conic_cubic_root_mem hu,conic_cubic_root_mem hv,bd.2.2⟩)
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have six := conic_cubic_bad_set (K:=K)
  omega

end

section



theorem norm_eight_trace_pairs_mem (m : ℕ) (p : GaloisField 2 m × GaloisField 2 m) :
    p∈normEightTracePairs m ↔
    p.1^2+p.1*p.2+p.2^2=1 ∧ Algebra.trace (ZMod 2) (GaloisField 2 m) p.1=0 ∧
      Algebra.trace (ZMod 2) (GaloisField 2 m) p.2=0 := by
  classical
  simp [normEightTracePairs]

theorem norm_eight_diffUnif_from_ten {m : ℕ} (hm : 0 < m)
    (hn : 10 ≤ (normEightTracePairs m).card) :
    8 ≤ OMA.S_oeis_a401119.diffUnif (2*m) (2^m+9) := by
  classical
  obtain ⟨p,hp,hu,hv,hd,hs⟩ := norm_eight_good_pair_of_ten _ hn
    (fun a ha => ((norm_eight_trace_pairs_mem _ _).mp ha).1)
  obtain ⟨hc,ht,ht'⟩ := (norm_eight_trace_pairs_mem _ _).mp hp
  exact norm_eight_conic_lift hm ht ht' hu hv hd hc hs

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]

def kloInvPhase (χ : K → ℤ) (x : K) : ℤ := if x=0 then 0 else χ x⁻¹

end

section

open scoped BigOperators
variable {K I : Type*}

def kloSpectral [Field K] [Fintype I] (χ : K → ℤ) (g : I → K) (f : I → ℤ) (a : K) : ℤ :=
  ∑ i, f i * χ (a * g i)

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]

def binaryKloosterman [Fintype K] (χ : K → ℤ) (a : K) : ℤ :=
  kloSpectral χ id (kloInvPhase χ) a

end

section

open scoped BigOperators

noncomputable def kloTraceSign (m : ℕ) (x : GaloisField 2 m) : ℤ :=
  if Algebra.trace (ZMod 2) (GaloisField 2 m) x=0 then 1 else -1

end

section

open scoped BigOperators
variable {K : Type*}

def kloConicForm [Field K] (u v : K) : K := u^2+u*v+v^2

end

section

open scoped BigOperators

noncomputable def kloTraceZeroConic (m : ℕ) [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] :
    Finset (GaloisField 2 m × GaloisField 2 m) :=
  Finset.univ.filter (fun p => kloConicForm p.1 p.2=1 ∧
    Algebra.trace (ZMod 2) (GaloisField 2 m) p.1=0 ∧ Algebra.trace (ZMod 2) (GaloisField 2 m) p.2=0)

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def kloConicSum (w : K → K → ℤ) : ℤ :=
  ∑ u : K, ∑ v : K, if kloConicForm u v=1 then w u v else 0

def kloGoodConic (χ : K → ℤ) : Finset (K × K) :=
  Finset.univ.filter (fun p => kloConicForm p.1 p.2=1 ∧ χ p.1=1 ∧ χ p.2=1)

end

section

open scoped BigOperators
variable {K : Type*}

theorem klo_AS_sign_square_input [Field K] (χ : K → ℤ)
    (ha : ∀ x y, χ (x+y)=χ x*χ y) (hs : ∀ x, χ x=1 ∨ χ x= -1)
    (hA : ∀ z, (∃ y : K, y^2+y=z) ↔ χ z=1) (x : K) : χ (x^2)=χ x := by
  have hh := (hA (x^2+x)).mp ⟨x,rfl⟩
  rw [ha] at hh
  rcases hs x with h|h <;> rw [h] at hh ⊢ <;> omega

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]

theorem klo_denominator_equal [CharP K 2] (u v : K) :
    (u*(u+1))⁻¹=(v*(v+1))⁻¹ ↔ v=u ∨ v=u+1 := by
  rw [inv_inj]
  constructor
  · intro h
    have hp : (v-u)*(v+u+1)=0 := by
      calc
        _=v*(v+1)-u*(u+1) := by ring
        _=0 := sub_eq_zero.mpr h.symm
    rcases mul_eq_zero.mp hp with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (CharTwo.add_eq_zero.mp (by simpa only [add_assoc] using h))
  · rintro (rfl | rfl)
    · rfl
    · rw [CharTwo.add_cancel_right,mul_comm]

end

section

open scoped BigOperators
variable {K : Type*}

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

end

section

open scoped BigOperators
variable {K : Type*}

theorem klo_conic_shear [Field K] [CharP K 2] (u v : K) :
    kloConicForm u (v+u)=kloConicForm u v := by
  have hs : (v+u)^2=v^2+u^2 := by
    change (v+u)^(2^1)=v^(2^1)+u^(2^1)
    rw [add_pow_char_pow]
  calc
    _=kloConicForm u v+(u^2+u^2) := by unfold kloConicForm; rw [hs]; ring
    _=_ := by rw [CharTwo.add_self_eq_zero,add_zero]

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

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

end

section

open scoped BigOperators
variable {K : Type*}

theorem klo_conic_symm [Field K] (u v : K) : kloConicForm u v=kloConicForm v u := by
  unfold kloConicForm
  ring

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem klo_conic_swap_sum (f : K → ℤ) :
    kloConicSum (fun _ v => f v)=kloConicSum (fun u _ => f u) := by
  unfold kloConicSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [klo_conic_symm v u]

theorem klo_good_conic_card_sum (χ : K → ℤ) :
    ((kloGoodConic χ).card:ℤ)=
      ∑ u : K, ∑ v : K, if kloConicForm u v=1 ∧ χ u=1 ∧ χ v=1 then (1:ℤ) else 0 := by
  calc
    _=∑ p ∈ kloGoodConic χ, (1:ℤ) := by simp
    _=∑ p : K × K, if kloConicForm p.1 p.2=1 ∧ χ p.1=1 ∧ χ p.2=1 then (1:ℤ) else 0 := by
      rw [kloGoodConic,Finset.sum_filter]
    _=_ := Finset.sum_finset_product' Finset.univ Finset.univ (fun _ => Finset.univ) (fun _ => by simp)

end

end MathFleet.W23.A401119
