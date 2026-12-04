import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.TwoNormFiniteFourier
import FleetResearch.W23.A401119.TwoNormPointCount
import FleetResearch.W23.A401119.TwoNormFieldWitness
import Mathlib

namespace MathFleet.W23.A401119

section

open scoped BigOperators

theorem klo_ten_pairs_of_identity {q k s : ℤ} {N : ℕ} (hq : 512≤ q)
    (hk : -q≤4*k ∧ 4*k≤ q) (hs : s=1 ∨ s= -1)
    (he : 4*(N : ℤ)=q-s+3*s*k) : 10 ≤ N := by
  rcases hs with rfl|rfl <;> omega

theorem galois_klo_ten_pairs_of_identity {m N : ℕ} {s : ℤ} (hm : 9 ≤ m)
    [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)]
    (hs : s=1 ∨ s= -1)
    (he : 4*(N : ℤ)=(2:ℤ)^m-s+3*s*binaryKloosterman (kloTraceSign m) 1) :
    10 ≤ N := by
  have hc : Fintype.card (GaloisField 2 m)=2^m := by
    simpa only [Nat.card_eq_fintype_card] using GaloisField.card 2 m (by omega)
  have hcz : (Fintype.card (GaloisField 2 m):ℤ)=(2:ℤ)^m := by exact_mod_cast hc
  have hq : (512 : ℤ) ≤ 2^m := by
    calc
      512=(2:ℤ)^9 := by decide
      _≤(2:ℤ)^m := pow_le_pow_right₀ (by decide) hm
  have hk := binary_kloosterman_at_one_bound (klo_trace_sign_zero m) (klo_trace_sign_add m)
    (klo_trace_sign_nontrivial m) (by simpa only [hcz] using hq)
  rw [hcz] at hk
  exact klo_ten_pairs_of_identity hq hk hs he

theorem galois_trace_zero_conic_at_least_ten {m : ℕ} (hm : 9 ≤ m)
    [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] :
    10 ≤ (kloTraceZeroConic m).card :=
  galois_klo_ten_pairs_of_identity hm (klo_trace_sign_cases m 1) (galois_conic_character_identity (by omega))

end

section



noncomputable def normEightTracePairs (m : ℕ) : Finset (GaloisField 2 m × GaloisField 2 m) := by
  classical
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  exact Finset.univ.filter (fun p : GaloisField 2 m × GaloisField 2 m =>
    p.1^2+p.1*p.2+p.2^2=1 ∧ Algebra.trace (ZMod 2) (GaloisField 2 m) p.1=0 ∧
      Algebra.trace (ZMod 2) (GaloisField 2 m) p.2=0)

theorem norm_eight_geometric_count {m : ℕ} (hm : 9 ≤ m) :
    10 ≤ (normEightTracePairs m).card := by
  classical
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have eq : normEightTracePairs m=kloTraceZeroConic m := by
    ext p
    simp [normEightTracePairs,kloTraceZeroConic,kloConicForm]
  rw [eq]
  exact galois_trace_zero_conic_at_least_ten hm

end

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

variable {K : Type*} [Field K] [CharP K 2]

def normEightCenter (z : K) : K := z^2+z

def normEightCubic (u : K) : K := 1+u+u^3

def normEightShifts (h k : K) : Fin 4 → K := ![0,h,k,h+k]

theorem norm_eight_square_add (x y : K) : (x+y)^2=x^2+y^2 := by
  change (x+y)^(2^1)=x^(2^1)+y^(2^1)
  rw [add_pow_char_pow]

theorem norm_eight_center_add (x y : K) :
    normEightCenter (x+y)=normEightCenter x+normEightCenter y := by
  simp only [normEightCenter,norm_eight_square_add]
  ring

theorem norm_eight_center_add_one (x : K) : normEightCenter (x+1)=normEightCenter x := by
  rw [norm_eight_center_add]
  simp [normEightCenter,CharTwo.add_self_eq_zero]

theorem norm_eight_centers_injective {h k : K} (hh : normEightCenter h≠0)
    (hk : normEightCenter k≠0) (hne : normEightCenter h≠normEightCenter k) :
    Function.Injective (fun i => normEightCenter (normEightShifts h k i)) := by
  let u:=normEightCenter h
  let v:=normEightCenter k
  change u≠0 at hh
  change v≠0 at hk
  change u≠v at hne
  have hv : u+v≠0 := fun e => hne (CharTwo.add_eq_zero.mp e)
  have hu1 : u+v≠u := fun e => hk (add_left_cancel (show u+v=u+0 by simpa using e))
  have hv1 : u+v≠v := fun e => hh (add_right_cancel (show u+v=0+v by simpa using e))
  have hf (i : Fin 4) : normEightCenter (normEightShifts h k i)=![0,u,v,u+v] i := by
    fin_cases i
    · change (0:K)^2+0=0
      simp
    · rfl
    · rfl
    · exact norm_eight_center_add h k
  intro i j e
  rw [hf,hf] at e
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hh,Ne.symm hk,Ne.symm hne,Ne.symm hv,
    Ne.symm hu1,Ne.symm hv1]

theorem norm_eight_add_pow (x y : K) : (x+y)^8=x^8+y^8 := by
  change (x+y)^(2^3)=x^(2^3)+y^(2^3)
  rw [add_pow_char_pow]

theorem norm_eight_linear_add (T h k : K) :
    normEightLinear T (h+k)=normEightLinear T h+normEightLinear T k := by
  simp only [normEightLinear,norm_eight_add_pow,norm_eight_square_add]
  ring

theorem norm_eight_four_shifts {T h k : K} (hh : normEightLinear T h=0)
    (hk : normEightLinear T k=0) (i : Fin 4) : normEightLinear T (normEightShifts h k i)=0 := by
  fin_cases i
  · simp [normEightShifts,normEightLinear]
  · exact hh
  · exact hk
  · change normEightLinear T (h+k)=0
    rw [norm_eight_linear_add,hh,hk,add_zero]

theorem norm_eight_linear_one (T : K) : normEightLinear T 1=0 := by
  simp only [normEightLinear,one_pow,mul_one,CharTwo.add_cancel_right,CharTwo.add_self_eq_zero]

theorem norm_eight_kernel_of_two_pairs [Finite K] {h k T : K}
    (hh : normEightCenter h≠0) (hk : normEightCenter k≠0)
    (hne : normEightCenter h≠normEightCenter k)
    (ha : normEightLinear T h=0) (hb : normEightLinear T k=0) :
    8 ≤ Nat.card {y : K // normEightLinear T y=0} := by
  classical
  let f : Fin 4 × Bool → {y : K // normEightLinear T y=0} := fun p =>
    if p.2 then ⟨normEightShifts h k p.1+1,by
      rw [norm_eight_linear_add,norm_eight_four_shifts ha hb,norm_eight_linear_one,zero_add]⟩
    else ⟨normEightShifts h k p.1,norm_eight_four_shifts ha hb p.1⟩
  have hj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    have E := congrArg Subtype.val e
    cases a <;> cases b
    · have equal : i=j := norm_eight_centers_injective hh hk hne (congrArg normEightCenter E)
      exact Prod.ext equal rfl
    · change normEightShifts h k i=normEightShifts h k j+1 at E
      obtain rfl : i=j := norm_eight_centers_injective hh hk hne
        ((congrArg normEightCenter E).trans (norm_eight_center_add_one _))
      exact False.elim (zero_ne_one (add_left_cancel (show normEightShifts h k i+0=normEightShifts h k i+1 by simpa using E)))
    · change normEightShifts h k i+1=normEightShifts h k j at E
      obtain rfl : i=j := norm_eight_centers_injective hh hk hne
        ((norm_eight_center_add_one _).symm.trans (congrArg normEightCenter E))
      exact False.elim (zero_ne_one (add_left_cancel (show normEightShifts h k i+0=normEightShifts h k i+1 by simpa using E.symm)))
    · change normEightShifts h k i+1=normEightShifts h k j+1 at E
      have equal := norm_eight_centers_injective hh hk hne (congrArg normEightCenter (add_right_cancel E))
      exact Prod.ext equal rfl
  have bound := Nat.card_le_card_of_injective f hj
  simpa using bound

theorem norm_eight_conic_same {u v : K} (hc : u^2+u*v+v^2=1) :
    normEightCubic u=normEightCubic v := by
  unfold normEightCubic
  linear_combination (u-v)*hc+CharTwo.add_self_eq_zero (u-v)

theorem norm_eight_parameter {u v : K} (hc : u^2+u*v+v^2=1) (hz : normEightCubic u≠0) :
    ∃ T : K, (T+1)*normEightCubic u=1 ∧ (T+1)*normEightCubic v=1 := by
  refine ⟨(normEightCubic u)⁻¹+1,?_,?_⟩
  · rw [CharTwo.add_cancel_right,inv_mul_cancel₀ hz]
  · rw [←norm_eight_conic_same hc,CharTwo.add_cancel_right,inv_mul_cancel₀ hz]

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

theorem norm_eight_root_of_cubic (T h : K)
    (ht : (T+1)*normEightCubic (h^2+h)=1) : normEightLinear T h=0 := by
  have e : (T+1)*(h^8+h)=h^2+h := by
    rw [←norm_eight_pair_cubic]
    linear_combination (h^2+h)*ht
  unfold normEightLinear
  linear_combination e+CharTwo.add_self_eq_zero (h^2)

theorem norm_eight_kernel_of_conic {m : ℕ} (hm : 0 < m) {u v : GaloisField 2 m}
    (htu : Algebra.trace (ZMod 2) (GaloisField 2 m) u=0)
    (htv : Algebra.trace (ZMod 2) (GaloisField 2 m) v=0)
    (hu : u≠0) (hv : v≠0) (hne : u≠v) (hC : u^2+u*v+v^2=1)
    (hS : normEightCubic u≠0) :
    ∃ T : GaloisField 2 m, 8 ≤ Nat.card {y : GaloisField 2 m // normEightLinear T y=0} := by
  obtain ⟨h,hh⟩ := (galoisField_artinSchreier_iff_algebraTrace hm.ne' u).mpr htu
  obtain ⟨k,hk⟩ := (galoisField_artinSchreier_iff_algebraTrace hm.ne' v).mpr htv
  obtain ⟨T,h1,h2⟩ := norm_eight_parameter hC hS
  change normEightCenter h=u at hh
  change normEightCenter k=v at hk
  refine ⟨T,norm_eight_kernel_of_two_pairs (h:=h) (k:=k) (by rwa [hh]) (by rwa [hk]) ?_ ?_ ?_⟩
  · rwa [hh,hk]
  · apply norm_eight_root_of_cubic
    change (T+1)*normEightCubic (normEightCenter h)=1
    rwa [hh]
  · apply norm_eight_root_of_cubic
    change (T+1)*normEightCubic (normEightCenter k)=1
    rwa [hk]

end

section



theorem norm_eight_trace_pairs_mem (m : ℕ) (p : GaloisField 2 m × GaloisField 2 m) :
    p∈normEightTracePairs m ↔
    p.1^2+p.1*p.2+p.2^2=1 ∧ Algebra.trace (ZMod 2) (GaloisField 2 m) p.1=0 ∧
      Algebra.trace (ZMod 2) (GaloisField 2 m) p.2=0 := by
  classical
  simp [normEightTracePairs]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem norm_eight_has_big_kernel {m : ℕ} (hm : 7 ≤ m) :
    ∃ T : GaloisField 2 m, 8 ≤ Nat.card {y : GaloisField 2 m // normEightLinear T y=0} := by
  classical
  by_cases h : 9 ≤ m
  · obtain ⟨p,hp,hu,hv,hd,hs⟩ := norm_eight_good_pair_of_ten _ (norm_eight_geometric_count h)
      (fun a ha => ((norm_eight_trace_pairs_mem _ _).mp ha).1)
    obtain ⟨hc,ht,ht'⟩ := (norm_eight_trace_pairs_mem _ _).mp hp
    exact norm_eight_kernel_of_conic (by omega) ht ht' hu hv hd hc hs
  · rcases (show m=7 ∨ m=8 by omega) with rfl|rfl
    · obtain ⟨u,v,h1,h2,h3,h4,h5,h6,h7⟩ := norm_eight_conic_base_seven
      exact norm_eight_kernel_of_conic (by decide) h1 h2 h3 h4 h5 h6 h7
    · obtain ⟨u,v,h1,h2,h3,h4,h5,h6,h7⟩ := norm_eight_conic_base_eight
      exact norm_eight_kernel_of_conic (by decide) h1 h2 h3 h4 h5 h6 h7

def normFourCompDelta (Q : K →+* K) (x : K) : K :=
  (x+1)*((x+1)*Q (x+1))^4+x*(x*Q x)^4

end

section



theorem direction_circle_unit_generator {m : ℕ} (hm : 0 < m) :
    ∃ a : (GaloisField 2 (m+m))ˣ, orderOf a=2^m+1 := by
  let K:=GaloisField 2 (m+m)
  let q:=2^m
  have qp : 0 < q := Nat.pow_pos (by decide) _
  have hp : 0 < m+m := by omega
  obtain ⟨g,hg⟩:=(isCyclic_iff_exists_orderOf_eq_natCard (α:=Kˣ)).mp inferInstance
  have order : orderOf g=q*q-1 := by rw [hg,Nat.card_units,GaloisField.card 2 (m+m) hp.ne',pow_add]
  have fact : q*q-1=(q+1)*(q-1) := by
    have a : q-1+1=q := Nat.sub_add_cancel qp
    have paired : (q+1)*(q-1)+1=q*q := calc
      _ = q*(q-1)+(q-1+1) := by ring
      _ = q*(q-1)+q := by rw [a]
      _ = q*(q-1+1) := by rw [mul_add,mul_one]
      _ = q*q := by rw [a]
    omega
  refine ⟨g^(orderOf g/(q+1)),orderOf_pow_orderOf_div ?_ ?_⟩
  · rw [hg];exact Nat.card_pos.ne'
  · exact ⟨q-1,order.trans fact⟩

theorem direction_from_circle_generator {K : Type*} [Field K] [CharP K 2] {m : ℕ} {w : K}
    (hw : w^(2^m+1)=1) (hne : w≠1) : ∃ u : K, u^(2^m)=u+1 ∧ (u+1)/u=w := by
  have hw0 : w≠0 := by intro e;rw [e,zero_pow (Nat.succ_ne_zero _)] at hw;exact zero_ne_one hw
  have hf : w^(2^m)=w⁻¹ := by
    apply mul_right_cancel₀ hw0
    rw [←pow_succ,hw,inv_mul_cancel₀ hw0]
  have hd : w+1≠0 := fun e=>hne (CharTwo.add_eq_zero.mp e)
  let u:=(w+1)⁻¹
  have up : u+1=w/(w+1) := calc
    _ = (1+(w+1))/(w+1) := by rw [add_div,div_self hd,one_div]
    _ = _ := by rw [add_comm w 1,←add_assoc,CharTwo.add_self_eq_zero (1:K),zero_add]
  have hi : w⁻¹+1=(w+1)/w := by rw [add_div,div_self hw0,one_div,add_comm]
  refine ⟨u,?_,?_⟩
  · calc
      u^(2^m)=(w⁻¹+1)⁻¹ := by rw [show u=(w+1)⁻¹ from rfl,inv_pow,add_pow_char_pow,one_pow,hf]
      _=u+1 := by rw [hi,inv_div,up]
  · rw [up,show u=(w+1)⁻¹ from rfl]
    simp only [div_eq_mul_inv,inv_inv]
    rw [mul_assoc,inv_mul_cancel₀ hd,mul_one]

theorem norm_eight_exists_trace_one {m : ℕ} (hm : 0 < m) :
    ∃ z : GaloisField 2 (m+m), z^(2^m)=z+1 := by
  obtain ⟨a,ha⟩:=direction_circle_unit_generator hm
  have hc : (a.val : GaloisField 2 (m+m))^(2^m+1)=1 := by
    have h:=pow_orderOf_eq_one a
    rw [ha] at h
    exact congrArg Units.val h
  have hw : a.val≠1 := by
    intro e
    have he : a=1 := Units.ext e
    rw [he,orderOf_one] at ha
    have hp : 0 < (2:ℕ)^m := by positivity
    omega
  obtain ⟨z,hz,_⟩:=direction_from_circle_generator (m:=m) hc hw
  exact ⟨z,hz⟩

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem norm_four_comp_power (m : ℕ) (x : K) :
    normFourCompDelta (iterateFrobenius K 2 m) x =
      (x+1)^(4*2^m+5)+x^(4*2^m+5) := by
  simp only [normFourCompDelta,iterateFrobenius_def,pow_add,mul_pow,
    show 4*2^m=2^m*4 by omega,pow_mul]
  ring

theorem norm_four_comp_add (x y : K) : (x+y)^4=x^4+y^4 := by
  change (x+y)^(2^2)=x^(2^2)+y^(2^2)
  rw [add_pow_char_pow]

theorem norm_four_comp_closed (Q : K →+* K) (x : K) :
    normFourCompDelta Q x=(x*Q x)^4+(x+Q x+1)^4*(x+1) := by
  have hn : (x+1)*Q (x+1)=x*Q x+(x+Q x+1) := by rw [map_add,map_one]; ring
  rw [normFourCompDelta,hn,norm_four_comp_add]
  linear_combination (x*(x*Q x)^4)*CharTwo.add_self_eq_zero (1:K)

theorem norm_four_comp_slice (Q : K →+* K) (x h : K) (hf : Q h=h) :
    normFourCompDelta Q (x+h)=normFourCompDelta Q x+
      (h^8+(x+Q x)^4*h^4+(x+Q x+1)^4*h) := by
  have ht : (x+h)+Q (x+h)=x+Q x := by
    rw [map_add,hf]
    linear_combination CharTwo.add_self_eq_zero h
  have hn : (x+h)*Q (x+h)=x*Q x+(x+Q x)*h+h^2 := by rw [map_add,hf]; ring
  rw [norm_four_comp_closed,norm_four_comp_closed,ht,hn,norm_four_comp_add,norm_four_comp_add,mul_pow]
  ring

theorem norm_four_comp_from_kernel {m : ℕ} (hm : 0 < m) (U : GaloisField 2 m)
    (hK : 8 ≤ Nat.card {h : GaloisField 2 m // h^8+U^4*h^4+(U+1)^4*h=0}) :
    8 ≤ OMA.S_oeis_a401119.diffUnif (2*m) (4*2^m+5) := by
  classical
  rw [two_mul]
  obtain ⟨z,hz⟩:=norm_eight_exists_trace_one hm
  obtain ⟨ι⟩:=galoisField_subfield_embeds (t:=m) (n:=m+m) hm.ne' (by omega) (dvd_add (dvd_refl m) (dvd_refl m))
  let Q:=iterateFrobenius (GaloisField 2 (m+m)) 2 m
  have fixed (a : GaloisField 2 m) : Q (ι a)=ι a := by
    have h : a^(2^m)=a := by
      let _ : Fintype (GaloisField 2 m):=Fintype.ofFinite _
      rw [←GaloisField.card 2 m hm.ne',Nat.card_eq_fintype_card,FiniteField.pow_card]
    change (ι a)^(2^m)=ι a
    rw [←map_pow,h]
  let x:=ι U*z
  have ht : x+Q x=ι U := by
    dsimp only [x]
    rw [map_mul,fixed,show Q z=z+1 from hz,←mul_add,CharTwo.add_cancel_left,mul_one]
  let b:=normFourCompDelta Q x
  let f : {h : GaloisField 2 m // h^8+U^4*h^4+(U+1)^4*h=0} →
      differenceFiber (4*2^m+5) (1 : GaloisField 2 (m+m)) b := fun h => ⟨x+ι h.val,by
    change (x+ι h.val+1)^(4*2^m+5)+(x+ι h.val)^(4*2^m+5)=b
    rw [←norm_four_comp_power]
    change normFourCompDelta Q (x+ι h.val)=normFourCompDelta Q x
    rw [norm_four_comp_slice Q _ _ (fixed h.val),ht]
    have e := congrArg ι h.property
    simp only [map_zero,map_add,map_pow,map_mul,map_one] at e
    rw [e,add_zero]⟩
  have ji : Function.Injective f := by
    intro a b' e
    have ee : x+ι a.val=x+ι b'.val := congrArg Subtype.val e
    exact Subtype.ext (ι.injective (add_left_cancel ee))
  exact hK.trans ((Nat.card_le_card_of_injective f ji).trans
    (ncard_differenceFiber_le_diffUnif (m+m) _ 1 b one_ne_zero))

end

section



theorem norm_companion_at_least_eight {m : ℕ} (hm : 7 ≤ m) :
    8 ≤ OMA.S_oeis_a401119.diffUnif (2*m) (4*2^m+5) := by
  obtain ⟨T,hT⟩:=norm_eight_has_big_kernel hm
  obtain ⟨U,hU⟩:=adjoint_norm_eight_transfer (by omega) T hT
  exact norm_four_comp_from_kernel (by omega) U hU

end

section

variable {K : Type*} [Field K] [CharP K 2]

def normEightDelta (Q : K →+* K) (x : K) : K :=
  (x+1)^8*(x+1)*Q (x+1)+x^8*x*Q x

theorem norm_eight_frobenius_delta (m : ℕ) (x : K) :
    normEightDelta (iterateFrobenius K 2 m) x=(x+1)^(2^m+9)+x^(2^m+9) := by
  simp only [normEightDelta,iterateFrobenius_def,pow_add]
  ring

theorem norm_eight_delta_eq (Q : K →+* K) (x : K) :
    normEightDelta Q x=(x+Q x+1)*x^8+x*Q x+(x+Q x+1) := by
  simp only [normEightDelta,norm_eight_add_pow,map_add,map_one,one_pow]
  linear_combination (x^8*x*Q x)*CharTwo.add_self_eq_zero (1:K)

theorem norm_eight_slice (Q : K →+* K) (x h : K) (hf : Q h=h) :
    normEightDelta Q (x+h) = normEightDelta Q x+normEightLinear (x+Q x) h := by
  have ht : (x+h)+Q (x+h)=x+Q x := by
    rw [map_add,hf]
    linear_combination CharTwo.add_self_eq_zero h
  rw [norm_eight_delta_eq,norm_eight_delta_eq,ht,map_add,hf,norm_eight_add_pow]
  unfold normEightLinear
  ring

end

section



theorem twice_index_card_le_diffUnif {ι : Type*} [Fintype ι] {n d : ℕ}
    (x : ι → GaloisField 2 n) (b : GaloisField 2 n)
    (hsep : ∀ i j, x i=x j ∨ x i=x j+1 → i=j)
    (hout : ∀ i, (x i+1)^d+(x i)^d=b) :
    2*Fintype.card ι ≤ OMA.S_oeis_a401119.diffUnif n d := by
  classical
  let f : ι × Bool → GaloisField 2 n := fun p => if p.2 then x p.1+1 else x p.1
  have hn (y : GaloisField 2 n) : y≠y+1 := by
    intro e
    exact zero_ne_one (add_left_cancel (show y+0=y+1 by rw [add_zero];exact e))
  have hinj : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    cases u <;> cases v
    · exact Prod.ext (hsep i j (Or.inl e)) rfl
    · have he : x i=x j+1 := e
      have hij := hsep i j (Or.inr he)
      subst j
      exact False.elim (hn (x i) he)
    · have he : x i+1=x j := e
      have hji := hsep j i (Or.inr he.symm)
      subst j
      exact False.elim (hn (x i) he.symm)
    · have he : x i+1=x j+1 := e
      exact Prod.ext (hsep i j (Or.inl (add_right_cancel he))) rfl
  have hmem : ∀ p ∈ (Set.univ:Set (ι × Bool)), f p ∈ differenceFiber d (1:GaloisField 2 n) b := by
    rintro ⟨i,v⟩ _
    cases v
    · exact hout i
    · change (x i+1+1)^d+(x i+1)^d=b
      rw [CharTwo.add_cancel_right,add_comm,hout]
  have hc := Set.ncard_le_ncard_of_injOn f hmem hinj.injOn
  have hi : 2*Fintype.card ι ≤ (differenceFiber d (1:GaloisField 2 n) b).ncard := by
    simpa [Nat.card_eq_fintype_card,Nat.mul_comm] using hc
  exact hi.trans (ncard_differenceFiber_le_diffUnif n d 1 b one_ne_zero)

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem norm_eight_conic_witness {m : ℕ} (x h k : GaloisField 2 (m+m))
    (hhf : h^(2^m)=h) (hkf : k^(2^m)=k)
    (hh : normEightCenter h≠0) (hk : normEightCenter k≠0)
    (hn : normEightCenter h≠normEightCenter k)
    (h1 : ((x+ x^(2^m))+1)*normEightCubic (normEightCenter h)=1)
    (h2 : ((x+ x^(2^m))+1)*normEightCubic (normEightCenter k)=1) :
    8 ≤ OMA.S_oeis_a401119.diffUnif (m+m) (2^m+9) := by
  let Q:=iterateFrobenius (GaloisField 2 (m+m)) 2 m
  have hf (i : Fin 4) : Q (normEightShifts h k i)=normEightShifts h k i := by
    fin_cases i
    · exact map_zero Q
    · exact hhf
    · exact hkf
    · change Q (h+k)=h+k
      rw [map_add,show Q h=h from hhf,show Q k=k from hkf]
  have ha := norm_eight_root_of_cubic (x+Q x) h h1
  have hb := norm_eight_root_of_cubic (x+Q x) k h2
  have H := twice_index_card_le_diffUnif (n:=m+m) (d:=2^m+9)
    (fun i : Fin 4 => x+normEightShifts h k i) (normEightDelta Q x)
  rw [show 8=2*Fintype.card (Fin 4) by decide]
  apply H
  · intro i j e
    apply norm_eight_centers_injective hh hk hn
    rcases e with e|e
    · exact congrArg normEightCenter (add_left_cancel e)
    · rw [add_assoc] at e
      rw [add_left_cancel e,norm_eight_center_add_one]
  · intro i
    rw [←norm_eight_frobenius_delta]
    change normEightDelta Q (x+normEightShifts h k i)=normEightDelta Q x
    rw [norm_eight_slice Q x _ (hf i),norm_eight_four_shifts ha hb i,add_zero]

end

section



theorem norm_eight_conic_lift {m : ℕ} (hm : 0 < m) {u v : GaloisField 2 m}
    (htu : Algebra.trace (ZMod 2) (GaloisField 2 m) u=0)
    (htv : Algebra.trace (ZMod 2) (GaloisField 2 m) v=0)
    (hu : u≠0) (hv : v≠0) (hne : u≠v) (hC : u^2+u*v+v^2=1)
    (hS : normEightCubic u≠0) :
    8 ≤ OMA.S_oeis_a401119.diffUnif (2*m) (2^m+9) := by
  rw [two_mul]
  obtain ⟨h,hh⟩ := (galoisField_artinSchreier_iff_algebraTrace hm.ne' u).mpr htu
  obtain ⟨k,hk⟩ := (galoisField_artinSchreier_iff_algebraTrace hm.ne' v).mpr htv
  obtain ⟨T,h1,h2⟩ := norm_eight_parameter hC hS
  obtain ⟨z,hz⟩ := norm_eight_exists_trace_one hm
  obtain ⟨ι⟩:= galoisField_subfield_embeds (t:=m) (n:=m+m) hm.ne' (by omega) (dvd_add (dvd_refl m) (dvd_refl m))
  have fixed (c : GaloisField 2 m) : (ι c)^(2^m)=ι c := by
    have hc : c^(2^m)=c := by
      let _ : Fintype (GaloisField 2 m):=Fintype.ofFinite _
      rw [←GaloisField.card 2 m hm.ne',Nat.card_eq_fintype_card,FiniteField.pow_card]
    rw [←map_pow,hc]
  let x:=ι T*z
  have hx : x+x^(2^m)=ι T := by
    dsimp [x]
    rw [mul_pow,fixed,hz,←mul_add,CharTwo.add_cancel_left,mul_one]
  have hhu : normEightCenter (ι h)=ι u := by
    simpa only [normEightCenter,map_add,map_pow] using congrArg ι hh
  have hkv : normEightCenter (ι k)=ι v := by
    simpa only [normEightCenter,map_add,map_pow] using congrArg ι hk
  apply norm_eight_conic_witness x (ι h) (ι k) (fixed h) (fixed k)
  · rw [hhu]
    exact (map_ne_zero ι).mpr hu
  · rw [hkv]
    exact (map_ne_zero ι).mpr hv
  · rw [hhu,hkv]
    exact fun e => hne (ι.injective e)
  · rw [hx,hhu]
    simpa only [normEightCubic,map_mul,map_add,map_one,map_pow] using congrArg ι h1
  · rw [hx,hkv]
    simpa only [normEightCubic,map_mul,map_add,map_one,map_pow] using congrArg ι h2

theorem norm_eight_diffUnif_from_ten {m : ℕ} (hm : 0 < m)
    (hn : 10 ≤ (normEightTracePairs m).card) :
    8 ≤ OMA.S_oeis_a401119.diffUnif (2*m) (2^m+9) := by
  classical
  obtain ⟨p,hp,hu,hv,hd,hs⟩ := norm_eight_good_pair_of_ten _ hn
    (fun a ha => ((norm_eight_trace_pairs_mem _ _).mp ha).1)
  obtain ⟨hc,ht,ht'⟩ := (norm_eight_trace_pairs_mem _ _).mp hp
  exact norm_eight_conic_lift hm ht ht' hu hv hd hc hs

theorem norm_plus_eight_at_least_eight {m : ℕ} (hm : 7 ≤ m) :
    8 ≤ OMA.S_oeis_a401119.diffUnif (2*m) (2^m+9) := by
  by_cases h : 9 ≤ m
  · exact norm_eight_diffUnif_from_ten (by omega) (norm_eight_geometric_count h)
  · rcases (show m=7 ∨ m=8 by omega) with rfl|rfl
    · obtain ⟨u,v,h1,h2,h3,h4,h5,h6,h7⟩ := norm_eight_conic_base_seven
      exact norm_eight_conic_lift (by decide) h1 h2 h3 h4 h5 h6 h7
    · obtain ⟨u,v,h1,h2,h3,h4,h5,h6,h7⟩ := norm_eight_conic_base_eight
      exact norm_eight_conic_lift (by decide) h1 h2 h3 h4 h5 h6 h7

theorem norm_two_cubic_families_excluded {m : ℕ} (hm : 7 ≤ m) :
    8 ≤ OMA.S_oeis_a401119.diffUnif (2*m) (2^m+9) ∧
      8 ≤ OMA.S_oeis_a401119.diffUnif (2*m) (4*2^m+5) :=
  ⟨norm_plus_eight_at_least_eight hm,norm_companion_at_least_eight hm⟩

end

section

open OMA.S_oeis_a401119

theorem norm_two_cubic_families_complete {m : ℕ} (hm : 6 ≤ m) :
    ((Nat.Coprime (2^m+9) (2^(2*m)-1) ∧ diffUnif (2*m) (2^m+9)=4) ↔ m=6) ∧
    ¬ (Nat.Coprime (4*2^m+5) (2^(2*m)-1) ∧ diffUnif (2*m) (4*2^m+5)=4) := by
  by_cases h : m=6
  · subst m
    constructor
    · constructor
      · intro _
        rfl
      · intro _
        exact ⟨by decide,diffUnif_bl_eq_four (k:=3) (by decide) (by decide)⟩
    · intro hb
      exact (by decide : ¬ Nat.Coprime 261 4095) hb.1
  · obtain ⟨ha,hb⟩:=norm_two_cubic_families_excluded (by omega : 7 ≤ m)
    constructor
    · constructor
      · rintro ⟨_,he⟩
        omega
      · exact fun e => (h e).elim
    · rintro ⟨_,he⟩
      omega

end

end MathFleet.W23.A401119
