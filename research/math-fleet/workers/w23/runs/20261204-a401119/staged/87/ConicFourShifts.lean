import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.ConicPointCount
import FleetResearch.W23.A401119.ConicEightNorm
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

theorem norm_eight_four_shifts {T h k : K} (hh : normEightLinear T h=0)
    (hk : normEightLinear T k=0) (i : Fin 4) : normEightLinear T (normEightShifts h k i)=0 := by
  fin_cases i
  · simp [normEightShifts,normEightLinear]
  · exact hh
  · exact hk
  · change normEightLinear T (h+k)=0
    rw [norm_eight_linear_add,hh,hk,add_zero]

theorem norm_eight_frobenius_delta (m : ℕ) (x : K) :
    normEightDelta (iterateFrobenius K 2 m) x=(x+1)^(2^m+9)+x^(2^m+9) := by
  simp only [normEightDelta,iterateFrobenius_def,pow_add]
  ring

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

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem ncard_differenceFiber_le_diffUnif (n d : ℕ) (a b : GaloisField 2 n)
    (ha : a ≠ 0) :
    (differenceFiber d a b).ncard ≤ OMA.S_oeis_a401119.diffUnif n d := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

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

end MathFleet.W23.A401119
