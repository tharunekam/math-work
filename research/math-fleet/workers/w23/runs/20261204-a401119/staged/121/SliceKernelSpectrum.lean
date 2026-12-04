import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.CarlitzMonicTrace
import FleetResearch.W23.A401119.CarlitzConicCharacter
import FleetResearch.W23.A401119.CarlitzClosedFactors
import Mathlib

namespace MathFleet.W23.A401119

section

open scoped BigOperators

def carlitzConicPrefix (m : ℕ) : ℕ := [0,0,3,6,3,0,9,42,87,132,213,462,1059].getD m 0

end

section

open scoped BigOperators

theorem carlitz_trace_one {m : ℕ} (hm : 0 < m) : kloTraceSign m 1 = (-1:ℤ)^m := by
  have h : Algebra.trace (ZMod 2) (GaloisField 2 m) 1=m • (1:ZMod 2) := by
    simpa only [map_one,GaloisField.finrank 2 (by omega : m≠0)] using
      (Algebra.trace_algebraMap (R := ZMod 2) (S := GaloisField 2 m) 1)
  change carlitzBit (Algebra.trace (ZMod 2) (GaloisField 2 m) 1) = _
  rw [h,carlitz_bit_smul,show carlitzBit 1 = -1 by decide]

end

section

open scoped BigOperators

theorem carlitz_as_field_sum (m : ℕ) [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] :
    carlitzK m = carlitzFieldSum m := by
  have h (F G : Fintype (GaloisField 2 m)) (D E : DecidableEq (GaloisField 2 m)) :
      @carlitzFieldSum m F D = @carlitzFieldSum m G E := by
    rw [Subsingleton.elim F G,Subsingleton.elim D E]
  exact h _ _ _ _

end

section

open scoped BigOperators

theorem carlitz_kloosterman_eq {m : ℕ} (hm : 0 < m) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] : binaryKloosterman (kloTraceSign m) 1 = carlitzLucas m := by
  rw [←carlitz_exact m hm,carlitz_as_field_sum]
  unfold binaryKloosterman kloSpectral carlitzFieldSum
  rw [←Finset.sum_erase_add Finset.univ (fun x : GaloisField 2 m => kloInvPhase (kloTraceSign m) x *
    kloTraceSign m (1*id x)) (Finset.mem_univ 0)]
  have hz : kloInvPhase (kloTraceSign m) (0:GaloisField 2 m)=0 := by simp [kloInvPhase]
  rw [hz,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro x hx
  have hn := (Finset.mem_erase.mp hx).1
  simp only [kloInvPhase,if_neg hn,id_eq,one_mul,←klo_trace_sign_add,add_comm x⁻¹ x]
  rfl

end

section

open scoped BigOperators

theorem carlitz_conic_exact {m : ℕ} (hm : 0 < m) [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] :
    4*((kloTraceZeroConic m).card:ℤ) = (2:ℤ)^m-(-1:ℤ)^m+3*(-1:ℤ)^m*carlitzLucas m := by
  rw [galois_conic_character_identity (by omega),carlitz_trace_one hm,carlitz_kloosterman_eq hm]

end

section

open scoped BigOperators

theorem carlitz_small_conic_counts {m : ℕ} (hm : 0 < m) (hu : m ≤ 12) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] : (kloTraceZeroConic m).card=carlitzConicPrefix m := by
  have he : ∀ i : Fin 13, 0 < i.val → 4*(carlitzConicPrefix i.val:ℤ) =
      (2:ℤ)^i.val-(-1:ℤ)^i.val+3*(-1:ℤ)^i.val*carlitzLucas i.val := by decide +kernel
  have hh := he ⟨m,by omega⟩ hm
  have ht := carlitz_conic_exact hm
  change 4*(carlitzConicPrefix m:ℤ) = _ at hh
  omega

end

section

open scoped BigOperators

theorem carlitz_lucas_norm (m : ℕ) :
    carlitzLucas (m+1)^2+carlitzLucas (m+1)*carlitzLucas m+2*carlitzLucas m^2 = 7*(2:ℤ)^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    change (-carlitzLucas (m+1)-2*carlitzLucas m)^2+
      (-carlitzLucas (m+1)-2*carlitzLucas m)*carlitzLucas (m+1)+2*carlitzLucas (m+1)^2=_
    rw [pow_succ]
    nlinarith only [ih]

end

section

open scoped BigOperators

theorem carlitz_lucas_square_bound (m : ℕ) : carlitzLucas m^2 ≤ 4*(2:ℤ)^m := by
  nlinarith only [carlitz_lucas_norm m,sq_nonneg (2*carlitzLucas (m+1)+carlitzLucas m)]

end

section

open scoped BigOperators

theorem carlitz_ten_iff {m : ℕ} (hm : 0 < m) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] : 10 ≤ (kloTraceZeroConic m).card ↔ 7 ≤ m := by
  constructor
  · intro hh
    by_contra! h
    rw [carlitz_small_conic_counts hm (by omega)] at hh
    have hs : ∀ i : Fin 7, carlitzConicPrefix i.val < 10 := by decide +kernel
    exact (Nat.not_lt_of_ge hh) (hs ⟨m,by omega⟩)
  · intro h
    let q : ℤ := 2^m
    let k := carlitzLucas m
    have hq : (128:ℤ) ≤ q := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) h
    have hk : k^2 ≤ 4*q := carlitz_lucas_square_bound m
    have hqq : (5*k)^2 ≤ q^2 := by
      nlinarith only [hk,mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ q-100 by omega)]
    have hk1 : -q ≤ 5*k := by
      by_contra! hx
      have ht := mul_pos (show 0 < -5*k-q by omega) (show 0 < -5*k+q by omega)
      nlinarith only [hqq,ht]
    have hk2 : 5*k ≤ q := by
      by_contra! hx
      have ht := mul_pos (show 0 < 5*k-q by omega) (show 0 < 5*k+q by omega)
      nlinarith only [hqq,ht]
    have he := carlitz_conic_exact hm
    have hs : (-1:ℤ)^m=1 ∨ (-1:ℤ)^m= -1 := by
      rcases Nat.even_or_odd m with hp|hp
      · exact Or.inl (hp.neg_one_pow)
      · exact Or.inr (hp.neg_one_pow)
    change 4*((kloTraceZeroConic m).card:ℤ)=q-(-1:ℤ)^m+3*(-1:ℤ)^m*k at he
    rcases hs with hs|hs <;> rw [hs] at he <;> omega

end

section

variable {K : Type*} [Field K] [CharP K 2]

def normEightLinear (T h : K) : K := (T+1)*h^8+h^2+T*h

end

section

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def sliceLinearKernel [Fintype K] [DecidableEq K] (T : K) : Finset K :=
  Finset.univ.filter (fun h => normEightLinear T h=0)

end

section

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def sliceEightParameters (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  Finset.univ.filter (fun T => (sliceLinearKernel T).card=8)

end

section

open Polynomial

def sliceEightPrefix (m : ℕ) : ℕ :=
  ([0,0,0,0,0,0,0,7,14,21,35,77,175] : List ℕ).getD m 0

end

section

open Polynomial
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def sliceGoodConic (L : K →+ ZMod 2) [Fintype K] [DecidableEq K] : Finset (K×K) :=
  Finset.univ.filter (fun p => kloConicForm p.1 p.2=1 ∧ L p.1=0 ∧ L p.2=0 ∧ p.1≠0 ∧ p.2≠0 ∧ p.1≠p.2)

end

section

variable {K : Type*} [Field K] [CharP K 2]

def normEightCubic (u : K) : K := 1+u+u^3

end

section

open Polynomial
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def sliceCubicRoots (L : K →+ ZMod 2) [Fintype K] [DecidableEq K] (c : K) : Finset K :=
  Finset.univ.filter (fun u => u ≠ 0 ∧ L u = 0 ∧ normEightCubic u = c)

end

section

open Polynomial
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def sliceTriples (L : K →+ ZMod 2) [Fintype K] [DecidableEq K] : Finset K :=
  Finset.univ.filter (fun c => (sliceCubicRoots L c).card=3)

end

section

open Polynomial
variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem slice_cubic_mem [Fintype K] [DecidableEq K] (L : K →+ ZMod 2) (u c : K) :
    u ∈ sliceCubicRoots L c ↔ u ≠ 0 ∧ L u = 0 ∧ normEightCubic u = c := by
  simp [sliceCubicRoots]

end

section

open Polynomial
variable {K : Type*} [Field K] [CharP K 2]

theorem slice_cubic_conic_iff {u v : K} (huv : u ≠ v) :
    normEightCubic u = normEightCubic v ↔ kloConicForm u v = 1 := by
  have e : (u-v)*(kloConicForm u v-1)=normEightCubic u-normEightCubic v := by
    unfold kloConicForm normEightCubic
    linear_combination -CharTwo.add_self_eq_zero (u-v)
  constructor
  · intro h
    rw [h,sub_self] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr huv))
  · intro h
    rw [h,sub_self,mul_zero] at e
    exact sub_eq_zero.mp e.symm

end

section

open Polynomial
variable {K : Type*} [Field K] [CharP K 2]

theorem slice_good_conic_fiber [Fintype K] [DecidableEq K] (L : K →+ ZMod 2) (c : K) :
    (sliceGoodConic L).filter (fun p => normEightCubic p.1=c)=(sliceCubicRoots L c).offDiag := by
  ext p
  obtain ⟨u,v⟩ := p
  simp only [sliceGoodConic,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_offDiag,slice_cubic_mem]
  constructor
  · rintro ⟨⟨hc,htu,htv,hu,hv,huv⟩,he⟩
    exact ⟨⟨hu,htu,he⟩,⟨hv,htv,((slice_cubic_conic_iff huv).mpr hc).symm.trans he⟩,huv⟩
  · rintro ⟨⟨hu,htu,he⟩,⟨hv,htv,hv'⟩,huv⟩
    exact ⟨⟨(slice_cubic_conic_iff huv).mp (he.trans hv'.symm),htu,htv,hu,hv,huv⟩,he⟩

end

section

open Polynomial
variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem slice_cubic_roots_le_three [Fintype K] [DecidableEq K] (L : K →+ ZMod 2) (c : K) :
    (sliceCubicRoots L c).card ≤ 3 := by
  classical
  let p : K[X] := X^3+X+C (1-c)
  have hd : p.natDegree=3 := by dsimp [p]; compute_degree!
  have hn : p ≠ 0 := by intro he; rw [he, natDegree_zero] at hd; omega
  have hs : sliceCubicRoots L c ⊆ p.roots.toFinset := by
    intro x hx
    have hw := ((slice_cubic_mem L x c).mp hx).2.2
    change 1+x+x^3=c at hw
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hn).mpr
    change p.eval x=0
    simpa only [p,eval_add,eval_pow,eval_X,eval_C] using
      (show x^3+x+(1-c)=0 by linear_combination hw)
  exact (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans_eq hd))

end

section

open Polynomial
variable {K : Type*} [Field K] [CharP K 2]

theorem slice_cubic_roots_three_of_two [Fintype K] [DecidableEq K] (L : K →+ ZMod 2) (c : K)
    (h : 1 < (sliceCubicRoots L c).card) : (sliceCubicRoots L c).card=3 := by
  classical
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp h
  obtain ⟨hu0,htu,hcu⟩ := (slice_cubic_mem L u c).mp hu
  obtain ⟨hv0,htv,hcv⟩ := (slice_cubic_mem L v c).mp hv
  have hc := (slice_cubic_conic_iff huv).mp (hcu.trans hcv.symm)
  have hw0 : u+v ≠ 0 := fun he => huv (CharTwo.add_eq_zero.mp he)
  have hwn : u+v ≠ u := by intro he; exact hv0 (by simpa using he)
  have hwv : u+v ≠ v := by intro he; exact hu0 (by simpa using he)
  have hcw : kloConicForm u (u+v)=1 := by
    unfold kloConicForm at hc ⊢
    linear_combination hc+u*CharTwo.add_self_eq_zero (u+v)
  have hw : u+v ∈ sliceCubicRoots L c :=
    (slice_cubic_mem L _ _).mpr ⟨hw0,by rw [map_add,htu,htv,add_zero],
      ((slice_cubic_conic_iff (Ne.symm hwn)).mpr hcw).symm.trans hcu⟩
  have hsub : ({u+v,u,v} : Finset K) ⊆ sliceCubicRoots L c := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact hw
    · exact hu
    · exact hv
  have hb := Finset.card_le_card hsub
  simp [hwn,hwv,huv] at hb
  exact le_antisymm (slice_cubic_roots_le_three L c) hb

end

section

open Polynomial
variable {K : Type*} [Field K] [CharP K 2]

theorem slice_offdiag_card [Fintype K] [DecidableEq K] (L : K →+ ZMod 2) (c : K) :
    (sliceCubicRoots L c).offDiag.card=if (sliceCubicRoots L c).card=3 then 6 else 0 := by
  rw [Finset.offDiag_card]
  by_cases h : 1 < (sliceCubicRoots L c).card
  · norm_num [slice_cubic_roots_three_of_two L c h]
  · have h01 : (sliceCubicRoots L c).card=0 ∨ (sliceCubicRoots L c).card=1 := by omega
    rcases h01 with h0|h1
    · norm_num [h0]
    · norm_num [h1]

end

section

open Polynomial
variable {K : Type*} [Field K] [CharP K 2]

theorem slice_good_conic_card [Fintype K] [DecidableEq K] (L : K →+ ZMod 2) :
    (sliceGoodConic L).card=6*(sliceTriples L).card := by
  classical
  have hmap : ∀ p ∈ sliceGoodConic L, normEightCubic p.1 ∈ (Finset.univ : Finset K) :=
    fun _ _ => Finset.mem_univ _
  calc
    _ = ∑ c : K, ((sliceGoodConic L).filter (fun p => normEightCubic p.1=c)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ = ∑ c : K, if c ∈ sliceTriples L then 6 else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      rw [slice_good_conic_fiber,slice_offdiag_card]
      simp [sliceTriples]
    _ = _ := by rw [Fintype.sum_ite_mem]; simp [Nat.mul_comm]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem conic_square_one {u : K} (h : u^2=1) : u=1 := by
  have h2 : (u+1)^2=0 := by
    change (u+1)^(2^1)=0
    rw [add_pow_char_pow,one_pow,show u^(2^1)=1 from h,CharTwo.add_self_eq_zero]
  exact CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero h2)

end

section

variable {K : Type*} [Field K] [CharP K 2]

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

open Polynomial

theorem slice_trace_one_zero {m : ℕ} (hm : 0 < m) :
    Algebra.trace (ZMod 2) (GaloisField 2 m) 1=0 ↔ 2 ∣ m := by
  have he : Algebra.trace (ZMod 2) (GaloisField 2 m) 1=m • (1:ZMod 2) := by
    simpa only [map_one,GaloisField.finrank 2 hm.ne'] using
      (Algebra.trace_algebraMap (R := ZMod 2) (S := GaloisField 2 m) 1)
  rw [he,nsmul_one]
  exact ZMod.natCast_eq_zero_iff _ _

end

section

open Polynomial

theorem slice_boundary_card {m : ℕ} (hm : 0 < m) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] :
    ((kloTraceZeroConic m).filter (fun p => p.1=0 ∨ p.2=0 ∨ p.1=p.2)).card=
      if 2 ∣ m then 3 else 0 := by
  classical
  let B : Finset (GaloisField 2 m × GaloisField 2 m) := {(0,1),(1,0),(1,1)}
  let F := (kloTraceZeroConic m).filter (fun p => p.1=0 ∨ p.2=0 ∨ p.1=p.2)
  have hsub : F ⊆ B := by
    rintro ⟨u,v⟩ h
    obtain ⟨hp,hb⟩ := Finset.mem_filter.mp h
    have hc := (Finset.mem_filter.mp hp).2.1
    exact conic_boundary_three hc hb
  by_cases he : 2 ∣ m
  · have ht := (slice_trace_one_zero hm).mpr he
    have hb : B ⊆ F := by
      rintro p hp
      simp only [B,Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;>
        simp [F,kloTraceZeroConic,kloConicForm,ht,CharTwo.add_self_eq_zero]
    rw [if_pos he]
    change F.card=3
    rw [Finset.Subset.antisymm hsub hb]
    simp [B]
  · have ht : Algebra.trace (ZMod 2) (GaloisField 2 m) 1≠0 :=
      fun h => he ((slice_trace_one_zero hm).mp h)
    have hf : F=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hb := hsub hp
      simp only [B,Finset.mem_insert,Finset.mem_singleton] at hb
      rcases hb with rfl|rfl|rfl <;>
        simp [F,kloTraceZeroConic,ht] at hp
    rw [if_neg he]
    change F.card=0
    rw [hf,Finset.card_empty]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem slice_as_fiber_card [Fintype K] [DecidableEq K] (u : K) (hu : ∃ y : K, y^2+y=u) :
    (Finset.univ.filter (fun h : K => h^2+h=u)).card=2 := by
  classical
  obtain ⟨y,hy⟩ := hu
  have hn : y≠y+1 := fun e => zero_ne_one (add_left_cancel ((add_zero y).trans e))
  have he : Finset.univ.filter (fun h : K => h^2+h=u)={y,y+1} := by
    ext h
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    rw [←klo_denominator_equal,inv_inj,←hy]
    constructor <;> intro e <;> linear_combination -e
  rw [he]
  simp [hn]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem slice_kernel_one [Fintype K] [DecidableEq K] :
    (sliceLinearKernel (1:K)).card=2 := by
  have he : sliceLinearKernel (1:K)=Finset.univ.filter (fun h : K => h^2+h=0) := by
    ext h
    simp only [sliceLinearKernel,Finset.mem_filter,Finset.mem_univ,true_and,normEightLinear,
      CharTwo.add_self_eq_zero,zero_mul,zero_add,one_mul]
  rw [he]
  exact slice_as_fiber_card 0 ⟨0, by simp⟩

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem norm_eight_square_add (x y : K) : (x+y)^2=x^2+y^2 := by
  change (x+y)^(2^1)=x^(2^1)+y^(2^1)
  rw [add_pow_char_pow]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem norm_eight_pair_cubic (h : K) :
    (h^2+h)*normEightCubic (h^2+h)=h^8+h := by
  have sq := norm_eight_square_add (h^2) h
  have qu := norm_eight_square_add (h^4) (h^2)
  calc
    _ = (h^2+h)+(h^2+h)^2+((h^2+h)^2)^2 := by unfold normEightCubic; ring
    _ = (h^2+h)+(h^4+h^2)+(h^8+h^4) := by
      rw [show (h^2+h)^2=h^4+h^2 by simpa only [← pow_mul] using sq]
      rw [show (h^4+h^2)^2=h^8+h^4 by simpa only [← pow_mul] using qu]
    _ = _ := by linear_combination CharTwo.add_self_eq_zero (h^2)+CharTwo.add_self_eq_zero (h^4)

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem slice_kernel_factor (T h : K) : normEightLinear T h=
    (h^2+h)*((T+1)*normEightCubic (h^2+h)+1) := by
  calc
    _=(T+1)*(h^8+h)+(h^2+h) := by
      unfold normEightLinear
      linear_combination -CharTwo.add_self_eq_zero h
    _=_ := by rw [←norm_eight_pair_cubic]; ring

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem slice_kernel_inverse_iff {t s : K} (ht : t≠0) : t*s+1=0 ↔ s=t⁻¹ := by
  rw [CharTwo.add_eq_zero]
  constructor
  · intro e
    calc
      s=(t⁻¹*t)*s := by rw [inv_mul_cancel₀ ht,one_mul]
      _=t⁻¹ := by rw [mul_assoc,e,mul_one]
  · rintro rfl
    exact mul_inv_cancel₀ ht

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem slice_kernel_iff [Fintype K] [DecidableEq K] (L : K →+ ZMod 2)
    (hL : ∀ u : K, (∃ y : K, y^2+y=u) ↔ L u=0) {T : K} (hT : T≠1) (h : K) :
    h ∈ sliceLinearKernel T ↔ h^2+h ∈ insert 0 (sliceCubicRoots L (T+1)⁻¹) := by
  have ht : T+1≠0 := fun e => hT (CharTwo.add_eq_zero.mp e)
  simp only [sliceLinearKernel,Finset.mem_filter,Finset.mem_univ,true_and,slice_kernel_factor,
    mul_eq_zero,slice_kernel_inverse_iff ht,Finset.mem_insert,slice_cubic_mem]
  have htr := (hL (h^2+h)).mp ⟨h,rfl⟩
  by_cases hz : h^2+h=0 <;> simp [hz,htr]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem slice_kernel_card [Fintype K] [DecidableEq K] (L : K →+ ZMod 2)
    (hL : ∀ u : K, (∃ y : K, y^2+y=u) ↔ L u=0) {T : K} (hT : T≠1) :
    (sliceLinearKernel T).card=2+2*(sliceCubicRoots L (T+1)⁻¹).card := by
  classical
  let Y := insert 0 (sliceCubicRoots L (T+1)⁻¹)
  have hmap : ∀ h ∈ sliceLinearKernel T, h^2+h ∈ Y :=
    fun h hh => (slice_kernel_iff L hL hT h).mp hh
  have hf (u : K) (hu : u ∈ Y) :
      ((sliceLinearKernel T).filter (fun h => h^2+h=u)).card=2 := by
    have he : (sliceLinearKernel T).filter (fun h => h^2+h=u)=
        Finset.univ.filter (fun h : K => h^2+h=u) := by
      ext h
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · exact And.right
      · intro hh
        exact ⟨(slice_kernel_iff L hL hT h).mpr (hh.symm ▸ hu),hh⟩
    have hz : L u=0 := by
      rcases Finset.mem_insert.mp hu with rfl|hh
      · exact map_zero L
      · exact ((slice_cubic_mem L u _).mp hh).2.1
    rw [he]
    exact slice_as_fiber_card u ((hL u).mpr hz)
  have hzero : (0:K) ∉ sliceCubicRoots L (T+1)⁻¹ := by simp [slice_cubic_mem]
  calc
    _=∑ u ∈ Y, ((sliceLinearKernel T).filter (fun h => h^2+h=u)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _=∑ _u ∈ Y, 2 := Finset.sum_congr rfl hf
    _=_ := by
      rw [Finset.sum_const]
      change (insert 0 (sliceCubicRoots L (T+1)⁻¹)).card • 2=_
      rw [Finset.card_insert_of_notMem hzero,nsmul_eq_mul]
      omega

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem slice_eight_parameters_card [Fintype K] [DecidableEq K] (L : K →+ ZMod 2)
    (hL : ∀ u : K, (∃ y : K, y^2+y=u) ↔ L u=0) :
    (sliceEightParameters K).card=((sliceTriples L).erase 0).card := by
  classical
  let f : K → K := fun c => c⁻¹+1
  have hfi : Function.Injective f := fun a b e => inv_inj.mp (add_right_cancel e)
  have he : sliceEightParameters K=((sliceTriples L).erase 0).image f := by
    ext T
    simp only [sliceEightParameters,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,
      Finset.mem_erase,sliceTriples]
    constructor
    · intro h
      have hn : T≠1 := by rintro rfl; rw [slice_kernel_one] at h; omega
      have hc : T+1≠0 := fun e => hn (CharTwo.add_eq_zero.mp e)
      have hh := slice_kernel_card L hL hn
      refine ⟨(T+1)⁻¹,⟨inv_ne_zero hc,by omega⟩,?_⟩
      simp only [f,inv_inv,CharTwo.add_cancel_right]
    · rintro ⟨c,⟨hc,h3⟩,rfl⟩
      have hf0 : f c≠1 := by
        intro e
        have hiz : c⁻¹=0 := add_right_cancel (show c⁻¹+1=0+1 by simpa only [zero_add] using e)
        exact hc (inv_eq_zero.mp hiz)
      rw [slice_kernel_card L hL hf0]
      simp only [f,CharTwo.add_cancel_right,inv_inv,h3]
  rw [he,Finset.card_image_of_injective _ hfi]

end

section

open Polynomial

noncomputable def sliceCubicPolynomial : (ZMod 2)[X] := X^3+X+1

end

section

open Polynomial

theorem slice_cubic_degree : sliceCubicPolynomial.natDegree=3 := by
  unfold sliceCubicPolynomial
  compute_degree!

end

section

open Polynomial

theorem slice_cubic_irreducible : Irreducible sliceCubicPolynomial := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [slice_cubic_degree]
    decide
  · intro x
    change (X^3+X+1 : (ZMod 2)[X]).eval x ≠ 0
    simp only [eval_add,eval_pow,eval_X,eval_one]
    fin_cases x <;> decide

end

section

open Polynomial

theorem slice_cubic_minpoly_mem (m : ℕ) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] (x : GaloisField 2 m) :
    x ∈ sliceCubicRoots (Algebra.trace (ZMod 2) (GaloisField 2 m)).toAddMonoidHom 0 ↔
      x≠0 ∧ minpoly (ZMod 2) x=sliceCubicPolynomial := by
  classical
  rw [slice_cubic_mem]
  have hz : normEightCubic x=0 ↔ aeval x sliceCubicPolynomial=0 := by
    simp only [normEightCubic,sliceCubicPolynomial,map_add,map_pow,aeval_X,map_one]
    constructor <;> intro h <;> linear_combination h
  constructor
  · rintro ⟨hx,_,hc⟩
    exact ⟨hx,(minpoly.eq_of_irreducible_of_monic slice_cubic_irreducible (hz.mp hc)
      (carlitz_binary_monic slice_cubic_irreducible.ne_zero)).symm⟩
  · rintro ⟨hx,hp⟩
    have hnext : sliceCubicPolynomial.nextCoeff=0 := by
      rw [Polynomial.nextCoeff,slice_cubic_degree]
      norm_num [sliceCubicPolynomial,coeff_X_pow]
    refine ⟨hx,?_,hz.mpr ?_⟩
    · change Algebra.trace (ZMod 2) (GaloisField 2 m) x=0
      rw [trace_eq_finrank_mul_minpoly_nextCoeff (ZMod 2) x,hp,hnext,neg_zero,mul_zero]
    · rw [←hp]
      exact minpoly.aeval (ZMod 2) x

end

section

open Polynomial

theorem slice_zero_cubic_card {m : ℕ} (hm : 0 < m) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] :
    (sliceCubicRoots (Algebra.trace (ZMod 2) (GaloisField 2 m)).toAddMonoidHom 0).card=
      if 3 ∣ m then 3 else 0 := by
  classical
  let L := (Algebra.trace (ZMod 2) (GaloisField 2 m)).toAddMonoidHom
  have he : sliceCubicRoots L 0=(Finset.univ.erase (0:GaloisField 2 m)).filter
      (fun x => minpoly (ZMod 2) x=sliceCubicPolynomial) := by
    ext x
    rw [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true]
    exact slice_cubic_minpoly_mem m x
  by_cases h : 3 ∣ m
  · rw [if_pos h]
    change (sliceCubicRoots L 0).card=3
    rw [he, carlitz_prime_fiber_card hm _ slice_cubic_irreducible
      (slice_cubic_degree.symm ▸ h) (by simp [sliceCubicPolynomial]),slice_cubic_degree]
  · rw [if_neg h,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hp := ((slice_cubic_minpoly_mem m x).mp hx).2
    have hd := minpoly.degree_dvd (IsIntegral.of_finite (ZMod 2) x)
    rw [GaloisField.finrank 2 hm.ne',hp,slice_cubic_degree] at hd
    exact h hd

end

section

open Polynomial

theorem slice_eight_conic_count {m : ℕ} (hm : 0 < m) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] :
    6*(sliceEightParameters (GaloisField 2 m)).card +
      (if 2 ∣ m then 3 else 0) + (if 3 ∣ m then 6 else 0)=(kloTraceZeroConic m).card := by
  classical
  let L := (Algebra.trace (ZMod 2) (GaloisField 2 m)).toAddMonoidHom
  let P := kloTraceZeroConic m
  let B := fun p : GaloisField 2 m × GaloisField 2 m => p.1=0 ∨ p.2=0 ∨ p.1=p.2
  have he : P.filter (fun p => ¬B p)=sliceGoodConic L := by
    ext p
    obtain ⟨u,v⟩ := p
    simp only [P,B,kloTraceZeroConic,sliceGoodConic,Finset.mem_filter,Finset.mem_univ,
      true_and,not_or,L]
    change ((kloConicForm u v=1 ∧ _ ∧ _) ∧ u≠0 ∧ v≠0 ∧ u≠v) ↔
      (kloConicForm u v=1 ∧ Algebra.trace (ZMod 2) (GaloisField 2 m) u=0 ∧
        Algebra.trace (ZMod 2) (GaloisField 2 m) v=0 ∧ u≠0 ∧ v≠0 ∧ u≠v)
    tauto
  have hsum : (P.filter B).card+(P.filter (fun p => ¬B p)).card=P.card :=
    Finset.card_filter_add_card_filter_not _ _
  rw [he,slice_good_conic_card] at hsum
  have hb : (P.filter B).card=if 2 ∣ m then 3 else 0 := slice_boundary_card hm
  rw [hb] at hsum
  have h8 := slice_eight_parameters_card L (galoisField_artinSchreier_iff_algebraTrace hm.ne')
  have h0 : (sliceCubicRoots L 0).card=if 3 ∣ m then 3 else 0 := slice_zero_cubic_card hm
  change _=P.card
  by_cases h3 : 3 ∣ m
  · rw [if_pos h3] at h0 ⊢
    have hz : (0:GaloisField 2 m) ∈ sliceTriples L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩
    have hr := Finset.card_erase_add_one hz
    omega
  · rw [if_neg h3] at h0 ⊢
    have hz : (0:GaloisField 2 m) ∉ sliceTriples L := by
      intro he0
      have hh := (Finset.mem_filter.mp he0).2
      change (sliceCubicRoots L 0).card=3 at hh
      omega
    rw [Finset.erase_eq_of_notMem hz] at h8
    omega

end

section

open Polynomial

theorem slice_eight_small_counts {m : ℕ} (hm : 0 < m) (hu : m ≤ 12) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] :
    (sliceEightParameters (GaloisField 2 m)).card=sliceEightPrefix m := by
  have ht := slice_eight_conic_count hm
  rw [carlitz_small_conic_counts hm hu] at ht
  have he : ∀ i : Fin 13, 0 < i.val → 6*sliceEightPrefix i.val+
      (if 2 ∣ i.val then 3 else 0)+(if 3 ∣ i.val then 6 else 0)=carlitzConicPrefix i.val := by decide +kernel
  have hh := he ⟨m,by omega⟩ hm
  change 6*sliceEightPrefix m+(if 2 ∣ m then 3 else 0)+(if 3 ∣ m then 6 else 0)=carlitzConicPrefix m at hh
  omega

end

section

open Polynomial

theorem slice_eight_carlitz_exact {m : ℕ} (hm : 0 < m) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] :
    24*((sliceEightParameters (GaloisField 2 m)).card:ℤ)=
      (2:ℤ)^m-(-1:ℤ)^m+3*(-1:ℤ)^m*carlitzLucas m -
      (if 2 ∣ m then 12 else 0) - (if 3 ∣ m then 24 else 0) := by
  have h0 := slice_eight_conic_count hm
  have h1 := carlitz_conic_exact hm
  split_ifs at h0 ⊢ <;> omega

end

section

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def sliceValuesOfSize (K : Type*) [Field K] [Fintype K] [DecidableEq K] (r : ℕ) :
    Finset K := Finset.univ.filter (fun T => (sliceLinearKernel T).card=r)

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem slice_kernel_size_cases [Fintype K] [DecidableEq K] (L : K →+ ZMod 2)
    (hL : ∀ u : K, (∃ y : K, y^2+y=u) ↔ L u=0) (T : K) :
    (sliceLinearKernel T).card=2 ∨ (sliceLinearKernel T).card=4 ∨ (sliceLinearKernel T).card=8 := by
  by_cases hT : T=1
  · subst T
    exact Or.inl slice_kernel_one
  · have hh := slice_kernel_card L hL hT
    by_cases h : 1 < (sliceCubicRoots L (T+1)⁻¹).card
    · have he := slice_cubic_roots_three_of_two L _ h
      omega
    · omega

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem slice_kernel_size_partition [Fintype K] [DecidableEq K] (L : K →+ ZMod 2)
    (hL : ∀ u : K, (∃ y : K, y^2+y=u) ↔ L u=0) :
    (sliceValuesOfSize K 2).card+(sliceValuesOfSize K 4).card+(sliceEightParameters K).card=Fintype.card K := by
  classical
  have piece (T : K) : (if T∈sliceValuesOfSize K 2 then 1 else 0)+
      (if T∈sliceValuesOfSize K 4 then 1 else 0)+(if T∈sliceEightParameters K then 1 else 0)=(1:ℕ) := by
    simp only [sliceValuesOfSize,sliceEightParameters,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases slice_kernel_size_cases L hL T with h|h|h <;> rw [h] <;> decide
  have h : (∑ T : K, ((if T∈sliceValuesOfSize K 2 then 1 else 0)+
      (if T∈sliceValuesOfSize K 4 then 1 else 0)+(if T∈sliceEightParameters K then 1 else 0)))=
      ∑ _T : K, (1:ℕ) := Finset.sum_congr rfl (fun T _ => piece T)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Fintype.sum_ite_mem,Fintype.sum_ite_mem,
    Fintype.sum_ite_mem] at h
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ] using h

end

section

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def sliceSingleCubic [Fintype K] [DecidableEq K] (L : K →+ ZMod 2) : Finset K :=
  Finset.univ.filter (fun c => (sliceCubicRoots L c).card=1)

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem slice_weighted_cubic_count [Fintype K] [DecidableEq K] (L : K →+ ZMod 2)
    (hL : ∀ u : K, (∃ y : K, y^2+y=u) ↔ L u=0) :
    2+2*(sliceSingleCubic L).card+6*(sliceTriples L).card=Fintype.card K := by
  classical
  let Z := Finset.univ.filter (fun u : K => L u=0)
  let U := Z.erase 0
  have hm : ∀ h ∈ (Finset.univ : Finset K), h^2+h ∈ Z := by
    intro h _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hL _).mp ⟨h,rfl⟩⟩
  have hq : (Finset.univ : Finset K).card=∑ u ∈ Z, (Finset.univ.filter (fun h : K => h^2+h=u)).card :=
    Finset.card_eq_sum_card_fiberwise hm
  have hsum : (∑ u ∈ Z, (Finset.univ.filter (fun h : K => h^2+h=u)).card)=∑ _u ∈ Z, 2 :=
    Finset.sum_congr rfl fun u hu => slice_as_fiber_card u ((hL _).mpr (Finset.mem_filter.mp hu).2)
  rw [hsum,Finset.card_univ,Finset.sum_const] at hq
  have h0 : (0:K)∈Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,map_zero L⟩
  have her : U.card+1=Z.card := Finset.card_erase_add_one h0
  have hmap : ∀ u ∈ U, normEightCubic u ∈ (Finset.univ : Finset K) := fun _ _ => Finset.mem_univ _
  have hub : U.card=∑ c : K,(U.filter (fun u => normEightCubic u=c)).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  have hef (c : K) : U.filter (fun u => normEightCubic u=c)=sliceCubicRoots L c := by
    ext u
    simp only [U,Z,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and,slice_cubic_mem]
    tauto
  have hw (c : K) : (U.filter (fun u => normEightCubic u=c)).card=
      (if c∈sliceSingleCubic L then 1 else 0)+(if c∈sliceTriples L then 3 else 0) := by
    rw [hef]
    simp only [sliceSingleCubic,sliceTriples,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases h : 1 < (sliceCubicRoots L c).card
    · norm_num [slice_cubic_roots_three_of_two L c h]
    · have h01 : (sliceCubicRoots L c).card=0 ∨ (sliceCubicRoots L c).card=1 := by omega
      rcases h01 with hz|ho
      · norm_num [hz]
      · norm_num [ho]
  simp_rw [hw] at hub
  rw [Finset.sum_add_distrib,Fintype.sum_ite_mem,Fintype.sum_ite_mem,
    Finset.sum_const,Finset.sum_const] at hub
  simp only [nsmul_eq_mul,mul_one] at hq hub
  omega

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem slice_four_parameters_card [Fintype K] [DecidableEq K] (L : K →+ ZMod 2)
    (hL : ∀ u : K, (∃ y : K, y^2+y=u) ↔ L u=0) :
    (sliceValuesOfSize K 4).card=((sliceSingleCubic L).erase 0).card := by
  classical
  let f : K → K := fun c => c⁻¹+1
  have hfi : Function.Injective f := fun a b e => inv_inj.mp (add_right_cancel e)
  have he : sliceValuesOfSize K 4=((sliceSingleCubic L).erase 0).image f := by
    ext T
    simp only [sliceValuesOfSize,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,
      Finset.mem_erase,sliceSingleCubic]
    constructor
    · intro h
      have hn : T≠1 := by rintro rfl; rw [slice_kernel_one] at h; omega
      have hc : T+1≠0 := fun e => hn (CharTwo.add_eq_zero.mp e)
      have hh := slice_kernel_card L hL hn
      refine ⟨(T+1)⁻¹,⟨inv_ne_zero hc,by omega⟩,?_⟩
      simp only [f,inv_inv,CharTwo.add_cancel_right]
    · rintro ⟨c,⟨hc,h1⟩,rfl⟩
      have hf0 : f c≠1 := by
        intro e
        have hiz : c⁻¹=0 := add_right_cancel (show c⁻¹+1=0+1 by simpa only [zero_add] using e)
        exact hc (inv_eq_zero.mp hiz)
      rw [slice_kernel_card L hL hf0]
      simp only [f,CharTwo.add_cancel_right,inv_inv,h1]
  rw [he,Finset.card_image_of_injective _ hfi]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem slice_kernel_spectrum {m : ℕ} (hm : 0 < m) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] :
    (sliceValuesOfSize (GaloisField 2 m) 2).card + (sliceValuesOfSize (GaloisField 2 m) 4).card +
      (sliceEightParameters (GaloisField 2 m)).card = 2^m ∧
    2+2*(sliceValuesOfSize (GaloisField 2 m) 4).card+
      6*(sliceEightParameters (GaloisField 2 m)).card+(if 3∣m then 6 else 0)=2^m := by
  classical
  let L := (Algebra.trace (ZMod 2) (GaloisField 2 m)).toAddMonoidHom
  have hL : ∀ x : GaloisField 2 m, (∃ y : GaloisField 2 m, y^2+y=x) ↔ L x=0 :=
    galoisField_artinSchreier_iff_algebraTrace hm.ne'
  have hq : Fintype.card (GaloisField 2 m)=2^m := by
    rw [←Nat.card_eq_fintype_card,GaloisField.card 2 m hm.ne']
  refine ⟨(slice_kernel_size_partition L hL).trans hq,?_⟩
  have hw := (slice_weighted_cubic_count L hL).trans hq
  have hh := slice_eight_parameters_card L hL
  have hz : (sliceCubicRoots L 0).card=if 3 ∣ m then 3 else 0 := slice_zero_cubic_card hm
  have hn : (0:GaloisField 2 m) ∉ sliceSingleCubic L := by
    intro h
    have he := (Finset.mem_filter.mp h).2
    change (sliceCubicRoots L 0).card=1 at he
    split_ifs at hz <;> omega
  rw [slice_four_parameters_card L hL,Finset.erase_eq_of_notMem hn]
  by_cases h3 : 3 ∣ m
  · rw [if_pos h3] at hz ⊢
    have h0 : (0:GaloisField 2 m) ∈ sliceTriples L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
    have he := Finset.card_erase_add_one h0
    omega
  · rw [if_neg h3] at hz ⊢
    have h0 : (0:GaloisField 2 m) ∉ sliceTriples L := by
      intro hc
      have he := (Finset.mem_filter.mp hc).2
      change (sliceCubicRoots L 0).card=3 at he
      omega
    rw [Finset.erase_eq_of_notMem h0] at hh
    omega

end

end MathFleet.W23.A401119
