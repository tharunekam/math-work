import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.DescentTrace
import FleetResearch.W23.A401119.DescentTransfer
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

def pairCenter (x : K) : K := x^2+x

theorem pair_center_translate (x : K) : pairCenter (x+1)=pairCenter x := by
  have hs : (x+1)^2=x^2+1 := by
    change (x+1)^(2^1)=x^(2^1)+1
    rw [add_pow_char_pow,one_pow]
  unfold pairCenter
  rw [hs,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]

theorem dickson_pair_eval (x : K) (d : ℕ) :
    dicksonPairValue (pairCenter x) d = (x+1)^d+x^d := by
  induction d using Nat.twoStepInduction with
  | zero => simp [dicksonPairValue,CharTwo.add_self_eq_zero]
  | one => simp [dicksonPairValue,add_right_comm,CharTwo.add_self_eq_zero]
  | more d h0 h1 =>
    have H (a : K) : a + pairCenter a = a^2 := by
      unfold pairCenter
      rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]
    have hs (a : K) : a^(d+1)+pairCenter a*a^d=a^(d+2) := by
      calc
        a^(d+1)+pairCenter a*a^d = a^d*(a+pairCenter a) := by rw [pow_succ a d]; ring
        _ = a^(d+2) := by rw [H,pow_add]
    rw [dicksonPairValue,h1,h0]
    calc
      (x+1)^(d+1)+x^(d+1)+pairCenter x*((x+1)^d+x^d) =
          ((x+1)^(d+1)+pairCenter (x+1)*(x+1)^d)+(x^(d+1)+pairCenter x*x^d) := by
            rw [pair_center_translate]; ring
      _ = _ := by rw [hs,hs]

theorem pair_center_eq_iff {x y : K} : pairCenter x=pairCenter y ↔ x=y ∨ x=y+1 := by
  constructor
  · intro h
    have hh : pairCenter x+pairCenter y=0 := CharTwo.add_eq_zero.mpr h
    have hs : (x+y)^2=x^2+y^2 := by
      change (x+y)^(2^1)=x^(2^1)+y^(2^1)
      rw [add_pow_char_pow]
    have hprod : (x+y)*(x+y+1)=0 := by
      calc
        (x+y)*(x+y+1) = (x+y)^2+(x+y) := by ring
        _ = pairCenter x+pairCenter y := by rw [hs]; unfold pairCenter; ring
        _ = 0 := hh
    rcases mul_eq_zero.mp hprod with h0 | h1
    · exact Or.inl (CharTwo.add_eq_zero.mp h0)
    · rw [add_assoc] at h1
      exact Or.inr (CharTwo.add_eq_zero.mp h1)
  · intro h
    rcases h with h | h
    · rw [h]
    · rw [h,pair_center_translate]

end

section

open OMA.S_oeis_a401119

theorem pair_center_fiber_twice {K : Type*} [Field K] [Finite K] [CharP K 2]
    (d : ℕ) (b : K) :
    Set.ncard {x : K | (x+1)^d+x^d=b} =
      2 * Set.ncard {u : K | (∃ x : K, pairCenter x=u) ∧ dicksonPairValue u d=b} := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let C := Finset.univ.filter (fun x : K => (x+1)^d+x^d=b)
  let U := C.image pairCenter
  have hC : (C : Set K) = {x : K | (x+1)^d+x^d=b} := by ext x; simp [C]
  have hU : (U : Set K) = {u : K | (∃ x : K, pairCenter x=u) ∧ dicksonPairValue u d=b} := by
    ext u
    constructor
    · intro hu
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      refine ⟨⟨x,rfl⟩,?_⟩
      rw [dickson_pair_eval]
      exact (Finset.mem_filter.mp hx).2
    · rintro ⟨⟨x,rfl⟩, hx⟩
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(dickson_pair_eval x d).symm.trans hx⟩,rfl⟩
  have hmaps : ∀ x ∈ C, pairCenter x ∈ U := fun x hx => Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have hcount : ∀ u ∈ U, (C.filter (fun x => pairCenter x=u)).card=2 := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    have hx1 : x+1 ∈ C := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [CharTwo.add_cancel_right,add_comm]
      exact (Finset.mem_filter.mp hx).2
    have hset : C.filter (fun y => pairCenter y=pairCenter x) = {x,x+1} := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,pair_center_eq_iff]
      constructor
      · exact And.right
      · intro hy
        refine ⟨?_,hy⟩
        rcases hy with rfl | rfl
        · exact hx
        · exact hx1
    have hne : x≠x+1 := by
      intro h
      exact zero_ne_one (add_left_cancel (show x+0=x+1 by simpa only [add_zero] using h))
    rw [hset,Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hne),
      Finset.card_singleton]
  rw [← hC,← hU,Set.ncard_coe_finset,Set.ncard_coe_finset]
  calc
    C.card = ∑ u ∈ U, (C.filter (fun x => pairCenter x=u)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _u ∈ U, 2 := Finset.sum_congr rfl hcount
    _ = 2*U.card := by simp [Nat.mul_comm]

theorem normalized_trace_polynomial_fiber {n : ℕ} (hn : n≠0) (d : ℕ) (b : GaloisField 2 n) :
    Set.ncard {x : GaloisField 2 n | (x+1)^d+x^d=b} =
      2*Set.ncard {u : GaloisField 2 n |
        Algebra.trace (ZMod 2) (GaloisField 2 n) u=0 ∧ dicksonPairValue u d=b} := by
  rw [pair_center_fiber_twice]
  congr 2
  ext u
  change ((∃ x : GaloisField 2 n, x^2+x=u) ∧ dicksonPairValue u d=b) ↔ _
  rw [galoisField_artinSchreier_iff_algebraTrace hn]
  rfl

theorem diffUnif_le_four_iff_trace_polynomial_two {n : ℕ} (hn : n≠0) (d : ℕ) :
    diffUnif n d≤4 ↔ ∀ b : GaloisField 2 n,
      Set.ncard {u : GaloisField 2 n | Algebra.trace (ZMod 2) (GaloisField 2 n) u=0 ∧
        dicksonPairValue u d=b} ≤ 2 := by
  constructor
  · intro h b
    have hh := (ncard_differenceFiber_le_diffUnif n d 1 b one_ne_zero).trans h
    change Set.ncard {x : GaloisField 2 n | (x+1)^d+x^d=b} ≤ 4 at hh
    rw [normalized_trace_polynomial_fiber hn] at hh
    omega
  · intro h
    rw [diffUnif_eq_normalized]
    apply csSup_le
    · exact ⟨_,0,rfl⟩
    · rintro k ⟨b,rfl⟩
      rw [normalized_trace_polynomial_fiber hn]
      have hh := h b
      omega

end

section

open OMA.S_oeis_a401119
open Polynomial

noncomputable def finiteValuePolynomial {K:Type*} [Field K] [Fintype K] (f:K→K) : K[X] :=
  ∑ b:K,C (f b)*(1-(X-C b)^(Fintype.card K-1))

theorem finite_subset_quadratic_iff {K:Type*} [Field K] [Fintype K] (s:Set K) :
    s.ncard ≤ 2 ↔ ∃ a b:K, ∀ x∈s,x^2=a+x*b := by
  classical
  constructor
  · intro hc
    have hsmall : s.toFinset.card ≤ 2:=by simpa using hc
    obtain ⟨u,hu,_,h2⟩:=Finset.exists_subsuperset_card_eq (Finset.subset_univ s.toFinset)
      hsmall (by simpa only [Finset.card_univ] using (Fintype.one_lt_card : 1 < Fintype.card K))
    obtain ⟨p,q,_,he⟩:=Finset.card_eq_two.mp h2
    refine ⟨-(p*q),p+q,?_⟩
    intro x hx
    have H:=hu (Set.mem_toFinset.mpr hx)
    rw [he] at H
    rcases Finset.mem_insert.mp H with rfl|H
    · ring
    · have e:=Finset.mem_singleton.mp H
      rw [e];ring
  · rintro ⟨a,b,h⟩
    let P:K[X]:=X^2-X*C b-C a
    have hd:P.natDegree=2:=by dsimp [P];compute_degree!
    have hn:P≠0:=by intro e;rw [e,natDegree_zero] at hd;omega
    have hs : s ⊆ (P.roots.toFinset:Set K):=by
      intro x hx
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hn).mpr
      simp only [P,eval_sub,eval_mul,eval_C,eval_X,eval_pow]
      linear_combination h x hx
    exact (Set.ncard_le_ncard hs).trans (by
      rw [Set.ncard_coe_finset]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hd))

theorem finite_value_polynomial_eval {K:Type*} [Field K] [Fintype K] (f:K→K) (x:K) :
    (finiteValuePolynomial f).eval x=f x := by
  classical
  have hp : Fintype.card K-1≠0 := by have h:=Fintype.one_lt_card (α:=K);omega
  simp only [finiteValuePolynomial,eval_finsetSum,eval_mul,eval_C,eval_sub,eval_one,eval_pow,eval_X]
  rw [Finset.sum_eq_single x]
  · simp [hp]
  · intro y _ hy
    rw [FiniteField.pow_card_sub_one_eq_one (x-y) (sub_ne_zero.mpr hy.symm),sub_self,mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem paired_quadratic_polynomial_certificate {n:ℕ} (hn:n≠0) (d:ℕ) :
    diffUnif n d ≤ 4 ↔ ∃ A B:(GaloisField 2 n)[X], ∀ u:GaloisField 2 n,
      Algebra.trace (ZMod 2) (GaloisField 2 n) u=0 →
        u^2=A.eval (dicksonPairValue u d)+u*B.eval (dicksonPairValue u d) := by
  classical
  let K:=GaloisField 2 n
  let _ : Fintype K:=Fintype.ofFinite _
  let S:=fun b:K=>{u:K | Algebra.trace (ZMod 2) K u=0 ∧ dicksonPairValue u d=b}
  rw [diffUnif_le_four_iff_trace_polynomial_two hn]
  change (∀ b:K,(S b).ncard≤2) ↔ _
  constructor
  · intro h
    have he (b:K) : ∃ a c:K,∀ u∈S b,u^2=a+u*c:=
      (finite_subset_quadratic_iff (S b)).mp (h b)
    choose a c hac using he
    refine ⟨finiteValuePolynomial a,finiteValuePolynomial c,?_⟩
    intro u hu
    rw [finite_value_polynomial_eval,finite_value_polynomial_eval]
    exact hac _ u ⟨hu,rfl⟩
  · rintro ⟨A,B,h⟩ b
    apply (finite_subset_quadratic_iff (S b)).mpr
    refine ⟨A.eval b,B.eval b,?_⟩
    rintro u ⟨hu,e⟩
    simpa only [e] using h u hu

end

section

open Polynomial OMA.S_oeis_a401119

theorem binary_quadratic_certificate_sound {n:ℕ} (hn:n≠0) (d:ℕ) (A B:(ZMod 2)[X])
    (h:binaryTracePolynomial n ∣ X^2 - A.comp (binaryPairPolynomial d) -
      X * B.comp (binaryPairPolynomial d)) : diffUnif n d ≤ 4 := by
  let K:=GaloisField 2 n
  let f:=algebraMap (ZMod 2) K
  apply (paired_quadratic_polynomial_certificate hn d).mpr
  refine ⟨A.map f,B.map f,?_⟩
  intro u hu
  have ht : (binaryTracePolynomial n).eval₂ f u=0 := by
    rw [binary_trace_polynomial_eval,←algebraMap_trace_eq_asTraceSum hn,hu,map_zero]
  obtain ⟨Q,hQ⟩:=h
  have hv:=congrArg (fun p:(ZMod 2)[X]=>p.eval₂ f u) hQ
  simp only [eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_comp,binary_pair_polynomial_eval,
    ht,zero_mul] at hv
  simp only [eval_map]
  linear_combination hv

end

section

open Polynomial OMA.S_oeis_a401119
variable {F K:Type*} [Field F] [Field K] [Algebra F K]

noncomputable def coeffRetraction (l:K→ₗ[F]F) (p:K[X]) : F[X] :=
  p.sum (fun i a=>monomial i (l a))

end

end MathFleet.W23.A401119
