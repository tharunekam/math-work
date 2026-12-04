import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.OppositeMomentBase
import FleetResearch.W23.A401119.OppositeCrossTerms
import FleetResearch.W23.A401119.OppositeCoordinateMoment
import Mathlib

namespace MathFleet.W23.A401119

section

open scoped BigOperators

theorem opposite_fibers_zero_or_four {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (h4 : ∀ b,(Finset.univ.filter (fun x : A => f x=b)).card≤4)
    (hM : (∑ b : B,((Finset.univ.filter (fun x : A => f x=b)).card:ℤ)^2)=4*(Fintype.card A:ℤ)) (b : B) :
    (Finset.univ.filter (fun x : A => f x=b)).card=0 ∨ (Finset.univ.filter (fun x : A => f x=b)).card=4 := by
  classical
  let n := fun c : B => (Finset.univ.filter (fun x : A => f x=c)).card
  have hm : ∀ x∈(Finset.univ:Finset A),f x∈(Finset.univ:Finset B) := fun _ _ => Finset.mem_univ _
  have hs : (Fintype.card A:ℕ)=∑ c : B,n c :=
    (Finset.card_univ.symm.trans (Finset.card_eq_sum_card_fiberwise hm))
  have hi : (Fintype.card A:ℤ)=∑ c : B,(n c:ℤ) := by exact_mod_cast hs
  have hzero : (∑ c : B,(n c:ℤ)*(4-(n c:ℤ)))=0 := calc
    _=4*(∑ c : B,(n c:ℤ))-∑ c : B,(n c:ℤ)^2 := by
      rw [Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _=0 := by rw [←hi];change 4*(Fintype.card A:ℤ)-_=0;linear_combination -hM
  have hh (x : B) : 0 ≤ (n x:ℤ)*(4-(n x:ℤ)) := by
    have hle : n x≤4 := h4 x
    exact mul_nonneg (by positivity) (by omega)
  have hle := Finset.single_le_sum (s:=Finset.univ) (f:=fun x : B => (n x:ℤ)*(4-(n x:ℤ)))
    (fun x _ => hh x) (Finset.mem_univ b)
  rw [hzero] at hle
  have he := le_antisymm hle (hh b)
  change n b=0 ∨ n b=4
  rcases mul_eq_zero.mp he with h|h <;> omega

end

section

open scoped BigOperators

theorem opposite_quadratic_model {m : ℕ} (hm : 0 < m) (k : ℕ)
    [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)]
    [Fintype (GaloisField 2 (m+m))] [DecidableEq (GaloisField 2 (m+m))] :
    ∃ c : GaloisField 2 m,kloTraceSign m c= -1 ∧
      oppositePairMoment (fun x : GaloisField 2 (m+m) =>
        (x+1)^(2^m+2^k+1)+x^(2^m+2^k+1))=
      oppositePairMoment (oppositeCoordinateMap (iterateFrobenius (GaloisField 2 m) 2 k) c) := by
  classical
  let K := GaloisField 2 m
  let E := GaloisField 2 (m+m)
  let F := iterateFrobenius E 2 k
  let F0 := iterateFrobenius K 2 k
  let Q := iterateFrobenius E 2 m
  obtain ⟨i0⟩ := galoisField_subfield_embeds (t:=m) (n:=m+m) hm.ne' (by omega) (dvd_add (dvd_refl m) (dvd_refl m))
  let i : K →+* E := i0.toRingHom
  obtain ⟨z,hz⟩ := norm_eight_exists_trace_one hm
  have fixes (a : K) : Q (i a)=i a := by
    change (i a)^(2^m)=i a
    rw [←map_pow,←GaloisField.card 2 m hm.ne',Nat.card_eq_fintype_card,FiniteField.pow_card]
  have fmap (a : K) : F (i a)=i (F0 a) := (map_pow i a (2^k)).symm
  have commute (x : E) : Q (F x)=F (Q x) := by
    change (x^(2^k))^(2^m)=(x^(2^m))^(2^k)
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have hzq : Q z=z+1 := hz
  have hsq : Q (z^2+z)=z^2+z := by
    rw [map_add,map_pow,hzq]
    linear_combination CharTwo.add_self_eq_zero (z+1)
  have hin : z^2+z∈Set.range i := by
    rw [finite_subfield_is_frobenius_fixed hm i]
    exact hsq
  obtain ⟨c,hc⟩ := hin
  have hn := opposite_origin_has_no_lower_root i Q z fixes hzq hc
  have hcneg : kloTraceSign m c= -1 := (klo_trace_sign_cases m c).resolve_left fun h =>
    hn ((galoisField_artinSchreier_iff_algebraTrace hm.ne' c).mpr ((klo_trace_sign_one_iff m c).mp h))
  let X := fun p : K×K => i p.1*z+i p.2
  let Y := fun p : K×K => i p.1*F z+i p.2
  have yi : Function.Injective Y := opposite_trace_basis_injective i Q (F z) fixes (by
    rw [commute,hzq,map_add,map_one])
  have xi : Function.Injective X := opposite_trace_basis_injective i Q z fixes hzq
  have hcard : Fintype.card (K×K)=Fintype.card E := by
    rw [Fintype.card_prod,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card]
    rw [GaloisField.card 2 m hm.ne',GaloisField.card 2 (m+m) (by omega),pow_add]
  let e : K×K ≃ E := Equiv.ofBijective X ((Fintype.bijective_iff_injective_and_card X).mpr ⟨xi,hcard⟩)
  refine ⟨c,hcneg,(opposite_moment_transport (oppositeCoordinateMap F0 c)
    (fun x : E => (x+1)^(2^m+2^k+1)+x^(2^m+2^k+1)) e Y yi ?_).symm⟩
  rintro ⟨T,u⟩
  change i (oppositeTraceMap F0 T)*F z+i (T^2*c+T+1+oppositeLinear F0 T u)=
    (X (T,u)+1)^(2^m+2^k+1)+X (T,u)^(2^m+2^k+1)
  rw [←opposite_actual_derivative k m]
  change _=oppositeDerivative F Q (i T*z+i u)
  have zadd : z+Q z=1 := by rw [hzq,CharTwo.add_cancel_left]
  rw [opposite_derivative_slice F Q _ _ (fixes u),
    opposite_origin_value F Q (i T) z (fixes T) zadd]
  have htr : i T*z+Q (i T*z)=i T := by rw [map_mul,fixes,←mul_add,zadd,mul_one]
  rw [htr]
  simp only [oppositeTraceMap,oppositeLinear,map_add,map_mul,map_pow,map_one,hc,fmap]
  ring

end

section

theorem opposite_trace_sign_frob {m : ℕ} (hm : 0 < m) (k : ℕ) (x : GaloisField 2 m) :
    kloTraceSign m (iterateFrobenius (GaloisField 2 m) 2 k x)=kloTraceSign m x := by
  change kloTraceSign m (x^(2^k))=_
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul]
    rw [klo_AS_sign_square_input (kloTraceSign m) (klo_trace_sign_add m) (klo_trace_sign_cases m)
      (fun z => (galoisField_artinSchreier_iff_algebraTrace hm.ne' z).trans (klo_trace_sign_one_iff m z).symm)]
    exact ih

end

section

theorem opposite_frobenius_fix_card {m : ℕ} (hm : 0 < m) (k : ℕ) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] :
    (oppositeFixed (iterateFrobenius (GaloisField 2 m) 2 k)).card=2^(Nat.gcd m k) := by
  classical
  let g := Nat.gcd m k
  have hg : 0 < g := Nat.gcd_pos_of_pos_left k hm
  obtain ⟨ι⟩ := galoisField_subfield_embeds hg.ne' hm.ne' (Nat.gcd_dvd_left m k)
  have he : ((oppositeFixed (iterateFrobenius (GaloisField 2 m) 2 k)):Set (GaloisField 2 m))=Set.range ι := by
    rw [finite_subfield_is_frobenius_fixed hg ι.toRingHom]
    ext x
    change x∈Finset.univ.filter (fun y : GaloisField 2 m => y^(2^k)=y) ↔ x^(2^g)=x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hx : x=0
    · subst x
      simp [zero_pow (Nat.two_pow_pos k).ne',zero_pow (Nat.two_pow_pos g).ne']
    exact ⟨frobenius_gcd_descent hm.ne' (dvd_refl g) x hx,
      frobenius_gcd_descent hm.ne' ((Nat.gcd_dvd_right m g).trans (Nat.gcd_dvd_right m k)) x hx⟩
  rw [←Set.ncard_coe_finset,he,Set.ncard_range_of_injective ι.injective,GaloisField.card 2 g hg.ne']

end

section

theorem opposite_as_one_iff_twice_fixed {K : Type*} [Field K] [CharP K 2] (F : K →+* K) :
    (∃ z : K,F z+z=1) ↔ ∃ w : K,F (F w)=w ∧ F w≠w := by
  constructor
  · rintro ⟨z,hz⟩
    have hf : F z=z+1 := by linear_combination hz-CharTwo.add_self_eq_zero z
    refine ⟨z,?_,?_⟩
    · rw [hf,map_add,map_one,hf,CharTwo.add_cancel_right]
    · intro e
      rw [e,CharTwo.add_self_eq_zero] at hz
      exact zero_ne_one hz
  · rintro ⟨w,hw,hn⟩
    have hd : F w+w≠0 := fun e => hn (CharTwo.add_eq_zero.mp e)
    have hf : F (F w+w)=F w+w := by rw [map_add,hw,add_comm]
    exact ⟨w/(F w+w),by rw [map_div₀,hf,←add_div,div_self hd]⟩

end

section

theorem opposite_gcd_double {m k : ℕ} (hm : 0 < m) :
    Nat.gcd m (k+k)=Nat.gcd m k * Nat.gcd (m/Nat.gcd m k) 2 := by
  let g := Nat.gcd m k
  have hg : 0 < g := Nat.gcd_pos_of_pos_left k hm
  have hgm : g*(m/g)=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)
  have hgk : g*(k/g)=k := Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)
  have hc : Nat.Coprime (m/g) (k/g) := Nat.coprime_div_gcd_div_gcd (m:=m) (n:=k) hg
  calc
    _=Nat.gcd (g*(m/g)) (g*((k/g)*2)) := by rw [hgm,←Nat.mul_assoc,hgk,Nat.mul_two]
    _=g*Nat.gcd (m/g) ((k/g)*2) := Nat.gcd_mul_left g _ _
    _=g*Nat.gcd (m/g) 2 := by rw [Nat.Coprime.gcd_mul_left_cancel_right 2 hc.symm]

end

section

theorem opposite_frobenius_as_one {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (∃ z : GaloisField 2 m,iterateFrobenius (GaloisField 2 m) 2 k z+z=1) ↔ 2∣m/Nat.gcd m k := by
  classical
  let K := GaloisField 2 m
  let _ : Fintype K := Fintype.ofFinite _
  let F := iterateFrobenius K 2 k
  let G := iterateFrobenius K 2 (k+k)
  let A := oppositeFixed F
  let B := oppositeFixed G
  let g := Nat.gcd m k
  let r := m/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left k hm
  have twice (x : K) : F (F x)=G x := by
    change (x^(2^k))^(2^k)=x^(2^(k+k))
    rw [←pow_mul,←pow_add]
  have memA (x : K) : x∈A ↔ F x=x := by simp [A,oppositeFixed]
  have memB (x : K) : x∈B ↔ F (F x)=x := by simp [B,oppositeFixed,twice]
  have hab : A ⊆ B := by
    intro x hx
    have he := (memA x).mp hx
    exact (memB x).mpr ((congrArg F he).trans he)
  have con : (∃ w : K,F (F w)=w ∧ F w≠w) ↔ A.card < B.card := by
    constructor
    · rintro ⟨w,hb,hna⟩
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_of_subset hab |>.mpr ⟨w,(memB w).mpr hb,fun hw => hna ((memA w).mp hw)⟩
    · intro hlt
      by_contra! hbad
      have hba : B ⊆ A := fun x hx => (memA x).mpr (hbad x ((memB x).mp hx))
      exact (Nat.not_le_of_lt hlt) (Finset.card_le_card hba)
  change (∃ z : K,F z+z=1) ↔ _
  rw [opposite_as_one_iff_twice_fixed,con]
  have ha : A.card=2^g := opposite_frobenius_fix_card hm k
  have hb : B.card=2^(g*Nat.gcd r 2) := (opposite_frobenius_fix_card hm (k+k)).trans (by rw [opposite_gcd_double hm])
  rw [ha,hb]
  by_cases he : 2∣r
  · have h2 := Nat.gcd_eq_right he
    rw [h2]
    exact ⟨fun _ => he,fun _ => Nat.pow_lt_pow_right (by decide) (by omega)⟩
  · have h1 : Nat.gcd r 2=1 := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp
      (Nat.gcd_dvd_right r 2) |>.resolve_right (fun eq => he (eq ▸ Nat.gcd_dvd_left r 2))
    rw [h1,Nat.mul_one]
    exact ⟨fun h => (Nat.lt_irrefl _ h).elim,fun h => (he h).elim⟩

end

section

open scoped BigOperators

theorem opposite_actual_second_moment {m : ℕ} (hm : 0 < m) (j : ℕ)
    [Fintype (GaloisField 2 (m+m))] [DecidableEq (GaloisField 2 (m+m))] :
    (∑ b : GaloisField 2 (m+m), ((Finset.univ.filter (fun x : GaloisField 2 (m+m) =>
      (x+1)^(2^m+2^(j+1)+1)+x^(2^m+2^(j+1)+1)=b)).card:ℤ)^2)=
      4*((2:ℤ)^m)^2-(if 2 ∣ m/Nat.gcd m (j+1) then
        (2:ℤ)^(Nat.gcd m (j+1))*((2:ℤ)^(Nat.gcd m (j+1))+1)*2^m
        else (2:ℤ)^(Nat.gcd m (j+1))*(1+(-1:ℤ)^m)*2^m) := by
  classical
  let K := GaloisField 2 m
  let _ : Fintype K := Fintype.ofFinite _
  let F := iterateFrobenius K 2 (j+1)
  let J := iterateFrobenius K 2 j
  have hF (v : K) : F v=(J v)^2 := by
    change v^(2^(j+1))=(v^(2^j))^2
    rw [pow_succ,pow_mul]
  obtain ⟨c,hc,hbridge⟩ := opposite_quadratic_model hm (j+1)
  rw [←opposite_moment_sum_fibers,hbridge]
  have hz := opposite_coordinate_complete_moment (klo_trace_sign_zero m) (klo_trace_sign_add m)
    (klo_trace_sign_cases m) (klo_trace_sign_orthogonal m) F J hF (opposite_trace_sign_frob hm (j+1))
    (opposite_trace_sign_frob hm j) c hc
  rw [opposite_frobenius_fix_card hm,opposite_frobenius_as_one hm,carlitz_trace_one hm,
    ←Nat.card_eq_fintype_card,GaloisField.card 2 m hm.ne'] at hz
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hz

end

section

open scoped BigOperators

theorem opposite_odd_full_moment {m : ℕ} (hm : 0 < m) (ho : Odd m) (j : ℕ)
    [Fintype (GaloisField 2 (m+m))] [DecidableEq (GaloisField 2 (m+m))] :
    (∑ b : GaloisField 2 (m+m), ((Finset.univ.filter (fun x : GaloisField 2 (m+m) =>
      (x+1)^(2^m+2^(j+1)+1)+x^(2^m+2^(j+1)+1)=b)).card:ℤ)^2)=4*((2:ℤ)^m)^2 := by
  have hn : ¬2∣m/Nat.gcd m (j+1) := by
    intro h
    apply Nat.not_even_iff_odd.mpr ho
    apply even_iff_two_dvd.mpr
    have hh : 2∣(m/Nat.gcd m (j+1))*Nat.gcd m (j+1) := dvd_mul_of_dvd_left h _
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left m (j+1))] at hh
  rw [opposite_actual_second_moment hm j,if_neg hn,ho.neg_one_pow]
  ring

end

section

open scoped BigOperators

theorem opposite_one_increment_four_to_one {m : ℕ} (hm : 0 < m) (ho : Odd m) (j : ℕ)
    (h4 : OMA.S_oeis_a401119.diffUnif (m+m) (2^m+2^(j+1)+1)≤4)
    [Fintype (GaloisField 2 (m+m))] [DecidableEq (GaloisField 2 (m+m))]
    (b : GaloisField 2 (m+m)) :
    (Finset.univ.filter (fun x : GaloisField 2 (m+m) =>
      (x+1)^(2^m+2^(j+1)+1)+x^(2^m+2^(j+1)+1)=b)).card=0 ∨
    (Finset.univ.filter (fun x : GaloisField 2 (m+m) =>
      (x+1)^(2^m+2^(j+1)+1)+x^(2^m+2^(j+1)+1)=b)).card=4 := by
  classical
  let E := GaloisField 2 (m+m)
  let d := 2^m+2^(j+1)+1
  let D := fun x : E => (x+1)^d+x^d
  apply opposite_fibers_zero_or_four D
  · intro c
    have hb := (ncard_differenceFiber_le_diffUnif (m+m) d (1:E) c one_ne_zero).trans h4
    have he : differenceFiber d (1:E) c=((Finset.univ.filter (fun x : E => D x=c)):Set E) := by
      ext x
      simp only [differenceFiber,Set.mem_setOf_eq,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and,D]
    rwa [he,Set.ncard_coe_finset] at hb
  · rw [←Nat.card_eq_fintype_card,GaloisField.card 2 (m+m) (by omega),Nat.cast_pow,Nat.cast_ofNat,pow_add,←pow_two]
    exact opposite_odd_full_moment hm ho j

end

end MathFleet.W23.A401119
