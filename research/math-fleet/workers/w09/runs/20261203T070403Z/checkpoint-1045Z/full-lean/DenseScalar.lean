import TopQOne
import TopOrder

namespace MO121687.Full
open Finset MO121687.TopHinge MO121687.TopOrder

private def denseCheck (g d : ℕ) : Bool := decide (
  17*d*(d-1)*g^d + 2*g*g^d*(17+31*(g-1)) ≤
  2*(g*(g-1)^d+d*g^d)*(17+31*(g-1)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem denseTable :
    (List.range 38).all (fun i => (List.range (2*(i+2)-1)).all
      (fun j => denseCheck (i+2) (j+2))) = true := by decide

private theorem denseCheck_true (g d : ℕ) (hg : 2≤g) (hg' : g<40) (hd : 2≤d) (hd' : d≤2*g) :
    denseCheck g d = true := by
  have h := List.all_eq_true.mp denseTable (g-2) (List.mem_range.mpr (by omega))
  have he : g-2+2=g := by omega
  rw [he] at h
  have h' := List.all_eq_true.mp h (d-2) (List.mem_range.mpr (by omega))
  simpa [show d-2+2=d by omega] using h'

/-- The unnormalized slope g p^d - g + d. -/
def denseSlope (g d : ℕ) : ℚ := (g:ℚ)*(misses g)^d-g+d

theorem twice_choose (n : ℕ) (hn : 1≤n) :
    ((n.choose 2:ℚ)*2) = (n:ℚ)*(n-1) := by
  have h := Nat.add_one_mul_choose_eq (n-1) 1
  rw [Nat.sub_add_cancel hn,Nat.choose_one_right] at h
  have hh : (n.choose 2:ℚ)*2=(n:ℚ)*((n-1:ℕ):ℚ) := by exact_mod_cast h.symm
  simpa only [Nat.cast_sub hn,Nat.cast_one] using hh

theorem denseSlope_bound (g d : ℕ) (hg : 2≤g) (hg' : g<40) (hd : 2≤d) (hd' : d≤2*g) :
    (d.choose 2:ℚ)*17 ≤ denseSlope g d*(17+31*((g:ℚ)-1)) := by
  have h := of_decide_eq_true (denseCheck_true g d hg hg' hd hd')
  have hd1 : 1≤d := by omega
  have hg1 : 1≤g := by omega
  have HH : 17*(d:ℚ)*(d-1)*(g:ℚ)^d + 2*g*(g:ℚ)^d*(17+31*(g-1)) ≤
      2*(g*((g:ℚ)-1)^d + d*(g:ℚ)^d)*(17+31*(g-1)) := by
    have HH := (Nat.cast_le (α:=ℚ)).mpr h
    push_cast [Nat.cast_sub hd1,Nat.cast_sub hg1] at HH
    exact HH
  have HG : (0:ℚ)<g := by positivity
  have Hgp : (0:ℚ)<(g:ℚ)^d := pow_pos HG _
  have HM : misses g * (g:ℚ)=g-1 := by unfold misses hit; field_simp
  have hm : (misses g)^d*(g:ℚ)^d=((g:ℚ)-1)^d := by rw [←mul_pow,HM]
  apply le_of_mul_le_mul_right (a:=(g:ℚ)^d) _ Hgp
  unfold denseSlope
  have h₂ := twice_choose d hd1
  linear_combination (norm := ring_nf) HH/2 + (17/2)*(g:ℚ)^d*h₂ -
    (g:ℚ)*(17+31*(g-1))*hm
  exact le_rfl

/-- An increasing scalar factor with nonnegative total signed mass
gives nonnegative mass to every upper set of a linearly ordered grid. -/
theorem upperMass_one_crossing {α : Type*} [LinearOrder α] (s : Finset α) (w f : α → ℚ)
    (hw : ∀ i∈s,0≤w i) (hf : MonotoneOn f (s:Set α)) (htot : 0≤∑i∈s,w i*f i) :
    UpperMass s (fun i=>w i*f i) := by
  classical
  intro t ht hu
  by_cases h : ∃ i∈t,f i<0
  · obtain ⟨i,hi,hneg⟩ := h
    have H : ∑j∈s\t,w j*f j ≤ 0 := by
      apply sum_nonpos
      intro j hj
      obtain ⟨hjs,hjt⟩ := mem_sdiff.mp hj
      have hji : j ≤ i := le_of_not_ge fun hij => hjt (hu hi hjs hij)
      exact mul_nonpos_of_nonneg_of_nonpos (hw _ hjs) ((hf hjs (ht hi) hji).trans hneg.le)
    have hsum := sum_sdiff ht (f:=fun j=>w j*f j)
    linarith
  · push Not at h
    exact sum_nonneg fun i hi => mul_nonneg (hw _ (ht hi)) (h i hi)

#print axioms denseSlope_bound
#print axioms upperMass_one_crossing
end MO121687.Full
