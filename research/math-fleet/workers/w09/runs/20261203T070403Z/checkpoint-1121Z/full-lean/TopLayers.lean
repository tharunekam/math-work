import Elementary
import TopLocal

namespace MO121687.Full
open Finset MvPolynomial
open MO121687.TopHinge (bernMass fourMass slots misses localGap)

def totalSlots (q g u v : ℕ) : ℕ := q*g+2*u+v

noncomputable def topElem {σ : Type*} (a t : Poly σ) (h e k : ℕ) : Poly σ :=
  elem ((a::List.replicate h t).map (·^e)) k

theorem miss_ratio (h : ℕ) : misses (h+1) = (h:ℚ)/(h+1) := by
  simp only [TopHinge.misses,TopHinge.hit,Nat.cast_add_one]
  field_simp
  ring

private theorem count_true (h k : ℕ) :
    (((h+1).choose (k+1):ℚ))*bernMass (h+1) (k+1) true = h.choose k := by
  have hc := Nat.add_one_mul_choose_eq h k
  have hc' : ((h:ℚ)+1)*(h.choose k:ℚ) = ((h+1).choose (k+1):ℚ)*((k:ℚ)+1) := by
    exact_mod_cast hc
  simp only [bernMass,if_true,Nat.cast_add_one]
  field_simp
  nlinarith

private theorem count_false (h k : ℕ) :
    (((h+1).choose k:ℚ))*bernMass (h+1) k false = h.choose k := by
  cases k with
  | zero => simp [bernMass]
  | succ k =>
    have ht := count_true h k
    rw [show bernMass (h+1) (k+1) false = 1-bernMass (h+1) (k+1) true by rfl,
      mul_sub,mul_one]
    rw [ht,Nat.choose_succ_succ,Nat.cast_add]
    ring

/-- Closed elementary sum for one lower predecessor and h equal top entries. -/
theorem topElem_flags {σ : Type*} (a t : Poly σ) (h e k : ℕ) :
    topElem a t h e k =
    (↑((h+1).choose k) : Poly σ) * ∑ i : Bool,
      C (bernMass (h+1) k i) * a^(e*i.toNat) * t^(e*(k-i.toNat)) := by
  cases k with
  | zero => simp [topElem,bernMass]
  | succ k =>
    simp only [topElem,List.map_cons,List.map_replicate,elem,elem_replicate]
    have hf := congrArg (C (σ:=σ) (R:=ℚ)) (count_false h (k+1))
    have ht := congrArg (C (σ:=σ) (R:=ℚ)) (count_true h k)
    simp only [map_mul,map_natCast] at hf ht
    rw [Fintype.sum_bool,mul_add]
    simp only [Bool.toNat_true,Bool.toNat_false,mul_one,mul_zero,pow_zero,mul_one,Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub,←pow_mul]
    rw [← hf,← ht]
    ring

/-- Contribution of the top group after fixing both internal subset sizes. -/
noncomputable def selectedTop {σ : Type*} (a t : Poly σ) (h q u v : ℕ) : Poly σ :=
  (a*t^h)^q * topElem a t h 2 u * topElem a t h 1 v

theorem selectedTop_diag {σ : Type*} (a : Poly σ) (h q u v : ℕ) :
    selectedTop a a h q u v =
      ((h+1).choose u : Poly σ) * ((h+1).choose v : Poly σ)*a^(totalSlots q (h+1) u v) := by
  have H (e k : ℕ) : topElem a a h e k = ((h+1).choose k:Poly σ)*a^(e*k) := by
    rw [topElem,←List.replicate_succ,List.map_replicate,elem_replicate,←pow_mul]
  rw [selectedTop,H,H,totalSlots,one_mul,←pow_succ',←pow_mul]
  rw [Nat.mul_comm q (h+1),pow_add,pow_add]
  ring

private theorem slots_factor {σ : Type*} (a t : Poly σ) (h q u v : ℕ) (i j : Bool) :
    (a*t^h)^q*(C (bernMass (h+1) u i)*a^(2*i.toNat)*t^(2*(u-i.toNat)))*
      (C (bernMass (h+1) v j)*a^(1*j.toNat)*t^(1*(v-j.toNat))) =
    C (fourMass (h+1) u v (i,j))*a^(slots q (i,j))*t^(totalSlots q (h+1) u v-slots q (i,j)) := by
  by_cases hi : i.toNat ≤ u
  · by_cases hj : j.toNat ≤ v
    · have he : totalSlots q (h+1) u v - slots q (i,j) =
          h*q + 2*(u-i.toNat)+(v-j.toNat) := by
        unfold totalSlots slots
        simp only [Nat.mul_add,Nat.mul_one]
        rw [Nat.mul_comm q h]
        omega
      rw [he]
      simp only [fourMass,slots,map_mul,mul_pow,←pow_mul,pow_add,one_mul]
      ring
    · cases j <;> simp_all [fourMass,bernMass,Bool.toNat]
  · cases i <;> simp_all [fourMass,bernMass,Bool.toNat]

private theorem double_sum {A : Type*} [CommSemiring A] (B c e : A) (f g : Bool → A) :
    B*(c*∑ i,f i)*(e*∑ j,g j)=c*e*∑ i,∑ j,B*f i*g j := by
  simp only [Fintype.sum_bool]
  ring

theorem selectedTop_old {σ : Type*} (a t : Poly σ) (h q u v : ℕ) :
    selectedTop a t h q u v =
      ((h+1).choose u:Poly σ)*((h+1).choose v:Poly σ)*
      ∑ j : Bool×Bool, C (fourMass (h+1) u v j)*a^(slots q j)*t^(totalSlots q (h+1) u v-slots q j) := by
  rw [selectedTop,topElem_flags,topElem_flags,Fintype.sum_prod_type]
  let f (i : Bool) := C (bernMass (h+1) u i)*a^(2*i.toNat)*t^(2*(u-i.toNat))
  let e (j : Bool) := C (bernMass (h+1) v j)*a^(1*j.toNat)*t^(1*(v-j.toNat))
  refine (double_sum ((a*t^h)^q) ((h+1).choose u : Poly σ) ((h+1).choose v : Poly σ) f e).trans ?_
  apply congrArg (((h+1).choose u : Poly σ)*((h+1).choose v:Poly σ) * ·)
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => slots_factor a t h q u v i j

/-- After top averaging the scalar gain is exactly the four-atom local gap,
including both independent subset layers and q baseline copies per label. -/
theorem selectedTop_gain {σ : Type*} (a z : Poly σ) (h q u v : ℕ) :
    let g := h+1
    let L := totalSlots q g u v
    let t := a+C (misses g)*z
    selectedTop t t h q u v - selectedTop a (a+z) h q u v =
      (g.choose u:Poly σ)*(g.choose v:Poly σ)*
      ∑ d ∈ range (L+1), C (localGap g L d q u v)*a^(L-d)*z^d := by
  dsimp only
  rw [selectedTop_diag,selectedTop_old,←mul_sub]
  congr 1
  apply local_gain_identity
  · rfl
  · intro j _
    exact TopHinge.slots_le_or_zero _ _ _ _ (by omega) _

#print axioms selectedTop_gain
end MO121687.Full
