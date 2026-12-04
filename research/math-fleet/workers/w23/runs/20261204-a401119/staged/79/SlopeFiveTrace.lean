import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

/-- Absolute trace polynomial evaluated at x; defined without a finiteness assumption. -/
def asTraceSum (n : ℕ) (x : K) : K := ∑ i ∈ Finset.range n, x^(2^i)

theorem as_square_add (a b : K) : (a+b)^2=a^2+b^2 := by
  change (a+b)^(2^1)=a^(2^1)+b^(2^1)
  rw [add_pow_char_pow]

omit [CharP K 2] in
theorem as_frob_succ (x : K) (n : ℕ) : (x^(2^n))^2=x^(2^(n+1)) := by
  rw [←pow_mul,pow_succ 2 n]

omit [CharP K 2] in
theorem asTraceSum_succ (n : ℕ) (x : K) :
    asTraceSum (n+1) x=asTraceSum n x+x^(2^n) := Finset.sum_range_succ _ _

theorem asTraceSum_shift (n : ℕ) (x : K) :
    (asTraceSum n x)^2+x=asTraceSum (n+1) x := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    calc
      (asTraceSum (n+1) x)^2+x=
          ((asTraceSum n x)^2+x)+x^(2^(n+1)) := by
        rw [asTraceSum_succ,as_square_add,as_frob_succ]
        ring
      _ = _ := by rw [ih,asTraceSum_succ (n+1)]

theorem asTraceSum_square (n : ℕ) (x : K) :
    asTraceSum n (x^2)=(asTraceSum n x)^2 := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    rw [asTraceSum_succ,asTraceSum_succ,as_square_add,ih]
    have h : (x^2)^(2^n)=(x^(2^n))^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    rw [h]

theorem asTraceSum_artinSchreier (n : ℕ) (x : K) :
    asTraceSum n (x^2+x)=x^(2^n)+x := by
  induction n with
  | zero => simp [asTraceSum,CharTwo.add_self_eq_zero]
  | succ n ih =>
    calc
      asTraceSum (n+1) (x^2+x)=((x^(2^n)+x)^2)+(x^2+x) := by
        rw [←asTraceSum_shift,ih]
      _ = (x^(2^(n+1))+(x^2+x^2))+x := by
        rw [as_square_add,as_frob_succ]
        ring
      _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

omit [CharP K 2] in
theorem asTraceSum_add_length (m n : ℕ) (x : K) :
    asTraceSum (m+n) x=asTraceSum m x+asTraceSum n (x^(2^m)) := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    have h : (x^(2^m))^(2^n)=x^(2^(m+n)) := by rw [←pow_mul,pow_add]
    rw [Nat.add_succ,asTraceSum_succ,ih,asTraceSum_succ,h,add_assoc]

theorem asTraceSum_double_of_fixed {m : ℕ} {x : K} (hx : x^(2^m)=x) :
    asTraceSum (m+m) x=0 := by rw [asTraceSum_add_length,hx,CharTwo.add_self_eq_zero]

/-- Explicit right inverse on the trace-zero subspace once beta has trace one.
The ith weight is a partial trace of beta. -/
def asWeighted (a β : K) : ℕ → K
  | 0 => 0
  | n+1 => asWeighted a β n + asTraceSum n β * a^(2^n)

theorem as_weight_step {W B T b X : K} (ih : W^2+W=B*X+b*T^2) :
    (W+B*X)^2+(W+B*X)=(B^2+b)*X^2+b*(T+X)^2 := by
  have hcancel (u v : K) : (u+v)+u=v := by
    rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  calc
    (W+B*X)^2+(W+B*X)=((W^2+W)+B*X)+(B*X)^2 := by rw [as_square_add]; ring
    _ = b*T^2+B^2*X^2 := by rw [ih,hcancel,mul_pow]
    _ = (B^2*X^2+b*T^2)+(b*X^2+b*X^2) := by
      rw [CharTwo.add_self_eq_zero,add_zero,add_comm]
    _ = (B^2+b)*X^2+b*(T+X)^2 := by rw [as_square_add]; ring

theorem asWeighted_artinSchreier (a β : K) (n : ℕ) :
    (asWeighted a β n)^2+asWeighted a β n=
      asTraceSum n β*a^(2^n)+β*(asTraceSum n a)^2 := by
  induction n with
  | zero => simp [asWeighted,asTraceSum]
  | succ n ih =>
    have hs:=as_weight_step ih
    rw [asTraceSum_shift,as_frob_succ,←asTraceSum_succ] at hs
    exact hs

/-- The Artin–Schreier map has image the trace-zero elements. A trace-one
coefficient supplies an explicit preimage via asWeighted. -/
theorem exists_artinSchreier_iff_trace_zero {n : ℕ} {β : K}
    (hfix : ∀ x : K, x^(2^n)=x) (hβ : asTraceSum n β=1) (a : K) :
    (∃ y : K, y^2+y=a) ↔ asTraceSum n a=0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [asTraceSum_artinSchreier,hfix,CharTwo.add_self_eq_zero]
  · intro ha
    refine ⟨asWeighted a β n,?_⟩
    rw [asWeighted_artinSchreier,hβ,hfix,ha]
    simp

theorem algebraMap_trace_eq_asTraceSum {n : ℕ} (hn : n≠0) (x : GaloisField 2 n) :
    algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) x)=
      asTraceSum n x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,GaloisField.finrank 2 hn,Nat.card_zmod,asTraceSum]

theorem galoisField_artinSchreier_iff {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ asTraceSum n a=0 := by
  obtain ⟨β,hβ⟩ := Algebra.trace_surjective (ZMod 2) (GaloisField 2 n) 1
  have hβ' : asTraceSum n β=1 := by rw [←algebraMap_trace_eq_asTraceSum hn,hβ,map_one]
  apply exists_artinSchreier_iff_trace_zero (β:=β) _ hβ'
  intro x
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  rw [←GaloisField.card 2 n hn,Nat.card_eq_fintype_card,FiniteField.pow_card]

theorem galoisField_artinSchreier_iff_algebraTrace {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ Algebra.trace (ZMod 2) (GaloisField 2 n) a=0 := by
  rw [galoisField_artinSchreier_iff hn,←algebraMap_trace_eq_asTraceSum hn]
  constructor
  · intro h
    apply (algebraMap (ZMod 2) (GaloisField 2 n)).injective
    simpa only [map_zero] using h
  · intro h
    rw [h,map_zero]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem asInverse_interior_derivative {x : K} (hx : x≠0) (hy : x+1≠0) :
    x⁻¹+(x+1)⁻¹=(x^2+x)⁻¹ := by
  have hp : x^2+x=x*(x+1) := by ring
  rw [hp]
  apply mul_right_cancel₀ (mul_ne_zero hx hy)
  calc
    (x⁻¹+(x+1)⁻¹)*(x*(x+1))=x⁻¹*x*(x+1)+(x+1)⁻¹*(x+1)*x := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hx,inv_mul_cancel₀ hy,one_mul,one_mul,add_right_comm,
      CharTwo.add_self_eq_zero,zero_add]
    _ = _ := (inv_mul_cancel₀ (mul_ne_zero hx hy)).symm

theorem asInverse_interior_iff {x b : K} (hx : x≠0) (hy : x+1≠0) :
    x⁻¹+(x+1)⁻¹=b ↔ x^2+x=b⁻¹ := by
  rw [asInverse_interior_derivative hx hy]
  constructor
  · intro h
    simpa only [inv_inv] using congrArg (fun z:K=>z⁻¹) h
  · intro h
    rw [h,inv_inv]

theorem as_nonzero_root_interior {x c : K} (hc : c≠0) (hx : x^2+x=c) :
    x≠0 ∧ x+1≠0 := by
  constructor
  · intro h
    apply hc
    simpa [h] using hx.symm
  · intro h
    have h1 : x=1 := CharTwo.add_eq_zero.mp h
    apply hc
    simpa [h1,CharTwo.add_self_eq_zero] using hx.symm

theorem as_quadratic_same_pair {x y : K} (h : x^2+x=y^2+y) :
    x=y ∨ x=y+1 := by
  have hp : (x+y)*(x+y+1)=0 := calc
    (x+y)*(x+y+1) = ((x^2+x)+(y^2+y))+(x*y+x*y) := by ring
    _ = 0 := by rw [h,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,zero_add]
  rcases mul_eq_zero.mp hp with e|e
  · exact Or.inl (CharTwo.add_eq_zero.mp e)
  · rw [add_assoc] at e
    exact Or.inr (CharTwo.add_eq_zero.mp e)

theorem asInverse_no_zero_fiber (x : K) : x⁻¹+(x+1)⁻¹≠0 := by
  intro e
  have hi : x⁻¹=(x+1)⁻¹ := CharTwo.add_eq_zero.mp e
  have he : x=x+1 := by simpa only [inv_inv] using congrArg (fun z:K=>z⁻¹) hi
  exact zero_ne_one (add_left_cancel (show x+0=x+1 by rw [add_zero]; exact he))

/-- The boundary pair gives output one, independently of the field degree. -/
theorem asInverse_boundary_pair :
    (0:K)⁻¹+(0+1)⁻¹=1 ∧ (1:K)⁻¹+(1+1)⁻¹=1 := by
  simp [CharTwo.add_self_eq_zero]

/-- At nonzero output, all interior pairs are detected by the single
absolute trace bit. This excludes the exceptional boundary pair by construction. -/
theorem asInverse_exists_interior_iff {m : ℕ} (hm : m≠0) {b : GaloisField 2 m} (hb : b≠0) :
    (∃ x : GaloisField 2 m, x≠0 ∧ x+1≠0 ∧ x⁻¹+(x+1)⁻¹=b) ↔
      asTraceSum m b⁻¹=0 := by
  rw [←galoisField_artinSchreier_iff hm]
  constructor
  · rintro ⟨x,hx,hy,he⟩
    exact ⟨x,(asInverse_interior_iff hx hy).mp he⟩
  · rintro ⟨x,he⟩
    obtain ⟨hx,hy⟩ := as_nonzero_root_interior (inv_ne_zero hb) he
    exact ⟨x,hx,hy,(asInverse_interior_iff hx hy).mpr he⟩

/-- All nonboundary inputs at the requested output are exactly the pair
t,t+1. In particular b=1 contributes this pair in addition to {0,1}
precisely when the subfield trace of one is zero. -/
theorem asInverse_unique_interior_pair {m : ℕ} (hm : m≠0) {b : GaloisField 2 m}
    (hb : b≠0) (htr : asTraceSum m b⁻¹=0) :
    ∃ t : GaloisField 2 m, t≠0 ∧ t+1≠0 ∧ t⁻¹+(t+1)⁻¹=b ∧
      ((t+1)⁻¹+(t+1+1)⁻¹=b) ∧
      ∀ x : GaloisField 2 m, x≠0 → x+1≠0 → x⁻¹+(x+1)⁻¹=b → (x=t ∨ x=t+1) := by
  obtain ⟨t,ht,ht',he⟩ := (asInverse_exists_interior_iff hm hb).mpr htr
  refine ⟨t,ht,ht',he,?_,?_⟩
  · rw [CharTwo.add_cancel_right,add_comm,he]
  · intro x hx hy ex
    exact as_quadratic_same_pair (((asInverse_interior_iff hx hy).mp ex).trans
      ((asInverse_interior_iff ht ht').mp he).symm)

theorem asInverse_exceptional_pair_even {m : ℕ} (hm : m≠0) (hev : Even m) :
    ∃ t : GaloisField 2 m, t≠0 ∧ t+1≠0 ∧ t⁻¹+(t+1)⁻¹=1 := by
  apply (asInverse_exists_interior_iff hm one_ne_zero).mpr
  rw [inv_one]
  obtain ⟨k,hk⟩ := hev
  have hf : (1:GaloisField 2 m)^(2^k)=1 := one_pow _
  simpa only [←hk] using (asTraceSum_double_of_fixed hf)

theorem asInverse_boundary_iff {x b : K} (h : x=0 ∨ x=1) :
    x⁻¹+(x+1)⁻¹=b ↔ b=1 := by
  rcases h with rfl|rfl
  · rw [asInverse_boundary_pair.1,eq_comm]
  · rw [asInverse_boundary_pair.2,eq_comm]

/-- The Artin–Schreier subfield criterion, directly inside the canonical
quadratic extension, avoids choosing an embedding between two GaloisField types. -/
theorem as_exists_fixed_root_iff {m : ℕ} (hm : 0 < m) {c : GaloisField 2 (m+m)}
    (hc : c^(2^m)=c) :
    (∃ y : GaloisField 2 (m+m), y^(2^m)=y ∧ y^2+y=c) ↔ asTraceSum m c=0 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [asTraceSum_artinSchreier,hy]
    exact CharTwo.add_self_eq_zero y
  · intro htr
    obtain ⟨y,hy⟩ := (galoisField_artinSchreier_iff (n:=m+m) (by omega) c).mpr
      (asTraceSum_double_of_fixed hc)
    have hyadd : y^(2^m)+y=0 := by rw [←asTraceSum_artinSchreier,hy,htr]
    exact ⟨y,CharTwo.add_eq_zero.mp hyadd,hy⟩

/-- The interior base pair is produced inside the exact same field as the
circle lifts. Both inputs are Frobenius-fixed and the unique pair at this
output, except for the extra boundary pair at b=1. -/
theorem asInverse_fixed_pair_of_trace_zero {m : ℕ} (hm : 0 < m) {b : GaloisField 2 (m+m)}
    (hb : b≠0) (hfix : b^(2^m)=b) (htr : asTraceSum m b⁻¹=0) :
    ∃ t : GaloisField 2 (m+m), t^(2^m)=t ∧ (t+1)^(2^m)=t+1 ∧ t≠0 ∧ t+1≠0 ∧
      t⁻¹+(t+1)⁻¹=b ∧ ∀ x : GaloisField 2 (m+m),
        x≠0 → x+1≠0 → x⁻¹+(x+1)⁻¹=b → x=t ∨ x=t+1 := by
  have hc : (b⁻¹)^(2^m)=b⁻¹ := by rw [inv_pow,hfix]
  obtain ⟨t,ht,he⟩ := (as_exists_fixed_root_iff hm hc).mpr htr
  obtain ⟨ht0,ht1⟩ := as_nonzero_root_interior (inv_ne_zero hb) he
  refine ⟨t,ht,?_,ht0,ht1,(asInverse_interior_iff ht0 ht1).mpr he,?_⟩
  · rw [add_pow_char_pow,one_pow,ht]
  · intro x hx hy e
    exact as_quadratic_same_pair (((asInverse_interior_iff hx hy).mp e).trans he.symm)

end

section

/-- A half-sized subset of the whole field that omits zero must meet its
inverse inside the multiplicative group, which has one fewer element. -/
theorem exists_inverse_pair_in_half_finset {K : Type*} [Field K] [Fintype K]
    (A : Finset K) (hzero : 0 ∉ A) (hhalf : Fintype.card K ≤ A.card+A.card) :
    ∃ u ∈ A, u⁻¹ ∈ A := by
  classical
  let B:=A.image (fun u : K => u⁻¹)
  have hB : B.card=A.card := Finset.card_image_of_injective _ inv_injective
  by_contra h
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hxb
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hxb
    exact h ⟨u,hu,he.symm ▸ hx⟩
  have hnot : (0:K)∉A∪B := by
    intro hz
    rcases Finset.mem_union.mp hz with hz|hz
    · exact hzero hz
    · obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hz
      exact hzero ((inv_eq_zero.mp he) ▸ hu)
  have hlt:=Finset.card_lt_univ_of_notMem hnot
  rw [Finset.card_union_of_disjoint hdis,hB] at hlt
  exact (Nat.not_lt_of_ge hhalf) hlt

theorem asTraceSum_add {K : Type*} [Field K] [CharP K 2] (m : ℕ) (a b : K) :
    asTraceSum m (a+b)=asTraceSum m a+asTraceSum m b := by
  simp only [asTraceSum,add_pow_char_pow,Finset.sum_add_distrib]

theorem asTraceSum_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (m : ℕ) (x : K) : f (asTraceSum m x)=asTraceSum m (f x) := by
  simp only [asTraceSum,map_sum,map_pow]

theorem asTraceSum_one_zero_even {K : Type*} [Field K] [CharP K 2] {m : ℕ}
    (hm : Even m) : asTraceSum m (1:K)=0 := by
  obtain ⟨r,hr⟩:=hm
  rw [hr]
  exact asTraceSum_double_of_fixed (one_pow (2^r))

/-- Both an element and its reciprocal have absolute trace one, for any
positive binary extension degree. Surjectivity gives the half-size estimate
by translation; no Kloosterman bound is needed. -/
theorem exists_mutual_trace_one {m : ℕ} (hm : m≠0) :
    ∃ u : GaloisField 2 m, asTraceSum m u=1 ∧ asTraceSum m u⁻¹=1 := by
  classical
  let K:=GaloisField 2 m
  let _ : Fintype K:=Fintype.ofFinite _
  let T:=Algebra.trace (ZMod 2) K
  let A:Finset K:=Finset.univ.filter (fun x=>T x=1)
  obtain ⟨v,hv⟩ := Algebra.trace_surjective (ZMod 2) K 1
  have hv' : T v=1 := hv
  have memA (x : K) : x∈A ↔ T x=1 := by simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
  have hzero : 0∉A := by rw [memA,map_zero]; exact zero_ne_one
  have bits (z : ZMod 2) : z=0 ∨ z=1 := by fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
  let B:=A.image (fun x : K=>x+v)
  have sub : (Finset.univ : Finset K) ⊆ A∪B := by
    intro x _
    rcases bits (T x) with hx|hx
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_image.mpr
      refine ⟨x+v,(memA _).mpr ?_,?_⟩
      · rw [map_add,hx,hv',zero_add]
      · rw [CharTwo.add_cancel_right]
    · exact Finset.mem_union.mpr (Or.inl ((memA _).mpr hx))
  have hi : Function.Injective (fun x : K => x+v) := fun _ _ e => add_right_cancel e
  have hb : B.card=A.card := Finset.card_image_of_injective _ hi
  have hhalf := (Finset.card_le_card sub).trans (Finset.card_union_le A B)
  rw [Finset.card_univ,hb] at hhalf
  obtain ⟨u,hu,hu'⟩ := exists_inverse_pair_in_half_finset A hzero hhalf
  have trans (x : K) (hx : x∈A) : asTraceSum m x=1 := by
    rw [←algebraMap_trace_eq_asTraceSum hm]
    have e:= (memA x).mp hx
    change Algebra.trace (ZMod 2) K x=1 at e
    rw [e,map_one]
  exact ⟨u,trans u hu,trans u⁻¹ hu'⟩

end

section

theorem slope_five_scaled_half {K : Type*} [Field K] [Fintype K] (w : K) (hw : w≠0)
    (A : Finset K) (hzero : 0 ∉ A) (hhalf : Fintype.card K ≤ A.card+A.card) :
    ∃ x ∈ A, w*x ∈ A := by
  classical
  let B:=A.image (fun x : K=>w*x)
  have hi : Function.Injective (fun x : K=>w*x) := fun _ _ h=>mul_left_cancel₀ hw h
  have hb : B.card=A.card := Finset.card_image_of_injective _ hi
  by_contra bad
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp hy'
    exact bad ⟨x,hx,e.symm ▸ hy⟩
  have hnot : (0:K)∉A∪B := by
    intro z
    rcases Finset.mem_union.mp z with z|z
    · exact hzero z
    · obtain ⟨x,hx,e⟩:=Finset.mem_image.mp z
      exact hzero (((mul_eq_zero.mp e).resolve_left hw) ▸ hx)
  have hl:=Finset.card_lt_univ_of_notMem hnot
  rw [Finset.card_union_of_disjoint hd,hb] at hl
  exact (Nat.not_lt_of_ge hhalf) hl

theorem slope_five_half_trace_count {m : ℕ} (hm : m≠0)
    [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] :
    let C:Finset (GaloisField 2 m):=Finset.univ.filter (fun z=>asTraceSum m z=1)
    Fintype.card (GaloisField 2 m) ≤ C.card+C.card := by
  classical
  let K:=GaloisField 2 m
  let C:Finset K:=Finset.univ.filter (fun z=>asTraceSum m z=1)
  change Fintype.card K ≤ C.card+C.card
  have memC (x : K) : x∈C ↔ asTraceSum m x=1 := by simp only [C,Finset.mem_filter,Finset.mem_univ,true_and]
  let T:=Algebra.trace (ZMod 2) K
  obtain ⟨v,hv⟩:=Algebra.trace_surjective (ZMod 2) K 1
  have hv' : asTraceSum m v=1 := by rw [←algebraMap_trace_eq_asTraceSum hm,hv,map_one]
  have bits (x : K) : asTraceSum m x=0 ∨ asTraceSum m x=1 := by
    have eb : T x=0 ∨ T x=1 := by generalize (T x)=z;fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
    rw [←algebraMap_trace_eq_asTraceSum hm]
    rcases eb with e|e
    · exact Or.inl (show (algebraMap (ZMod 2) K) (T x)=0 by rw [e,map_zero])
    · exact Or.inr (show (algebraMap (ZMod 2) K) (T x)=1 by rw [e,map_one])
  let B:=C.image (fun z : K=>z+v)
  have sub : (Finset.univ:Finset K)⊆C∪B := by
    intro x _
    rcases bits x with hx|hx
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨x+v,(memC _).mpr ?_,?_⟩
      · rw [asTraceSum_add,hx,hv',zero_add]
      · rw [CharTwo.add_cancel_right]
    · exact Finset.mem_union_left _ ((memC _).mpr hx)
  have hi : Function.Injective (fun z : K=>z+v) := fun _ _ e=>add_right_cancel e
  have hb : B.card=C.card := Finset.card_image_of_injective _ hi
  have hs:=(Finset.card_le_card sub).trans (Finset.card_union_le C B)
  rwa [Finset.card_univ,hb] at hs

/-- The trace-one inverse translate intersects every nonzero multiplicative
translate. This avoids enumerating or counting explicit cube cosets. -/
theorem slope_five_two_coordinates {m : ℕ} (hm : m≠0) (hev : Even m)
    (w : GaloisField 2 m) (hw : w≠0) :
    ∃ x : GaloisField 2 m, x≠0 ∧ asTraceSum m (1+x)⁻¹=1 ∧
      asTraceSum m (1+w*x)⁻¹=1 := by
  classical
  let K:=GaloisField 2 m
  let _ : Fintype K:=Fintype.ofFinite _
  let C:Finset K:=Finset.univ.filter (fun z=>asTraceSum m z=1)
  let g:K→K:=fun z=>1+z⁻¹
  let A:=C.image g
  have gi : Function.Injective g := fun x y e=>inv_injective (add_left_cancel e)
  have hk : A.card=C.card := Finset.card_image_of_injective _ gi
  have memC (x : K) : x∈C ↔ asTraceSum m x=1 := by simp only [C,Finset.mem_filter,Finset.mem_univ,true_and]
  have trA (x : K) (hx : x∈A) : asTraceSum m (1+x)⁻¹=1 := by
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
    change asTraceSum m (1+(1+z⁻¹))⁻¹=1
    rw [←add_assoc,CharTwo.add_self_eq_zero (1:K),zero_add,inv_inv]
    exact (memC _).mp hz
  have h0 : (0:K)∉A := by
    intro h
    have hh:=trA 0 h
    rw [add_zero,inv_one,asTraceSum_one_zero_even hev] at hh
    exact zero_ne_one hh
  have hhalf : Fintype.card K≤A.card+A.card := by rw [hk];exact slope_five_half_trace_count hm
  obtain ⟨x,hx,hwx⟩:=slope_five_scaled_half w hw A h0 hhalf
  exact ⟨x,fun e=>h0 (e ▸ hx),trA x hx,trA _ hwx⟩

theorem slope_five_trace_zero_of_fourth_fixed {K : Type*} [Field K] [CharP K 2]
    {m : ℕ} (hm : 4∣m) {x : K} (hx : x^4=x) : asTraceSum m x=0 := by
  obtain ⟨r,rfl⟩:=hm
  have fix (i : ℕ) : x^(2^(2*i))=x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,pow_add,pow_mul,ih]
      exact hx
  have he : 4*r=2*r+2*r := by omega
  rw [he]
  exact asTraceSum_double_of_fixed (fix r)

theorem slope_five_output_nonzero {K : Type*} [Field K] [CharP K 2] {m : ℕ}
    (hm : 4∣m) {x : K} (ht : asTraceSum m (1+x)⁻¹=1) : 1+x^3≠0 := by
  intro he
  have hc : x^3=1 := (CharTwo.add_eq_zero.mp he).symm
  have hf : x^4=x := calc
    x^4=x^3*x := pow_succ x 3
    _ = x := by rw [hc,one_mul]
  have hg : ((1+x)⁻¹)^4=(1+x)⁻¹ := by
    rw [inv_pow]
    change ((1+x)^(2^2))⁻¹=_
    rw [add_pow_char_pow,one_pow]
    change (1+x^4)⁻¹=(1+x)⁻¹
    rw [hf]
  have hz:=slope_five_trace_zero_of_fourth_fixed hm hg
  exact zero_ne_one (hz.symm.trans ht)

end

end MathFleet.W23.A401119
