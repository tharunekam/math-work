module

prelude
public import CubicCountModulus
public import SamePrimeDrift

@[expose] public section
namespace Erdos41.BilateralDriftIntervals
open Finset CubicDilationObstruction CubicSlowVariation DirectedCountFrequency SamePrimeDrift

private theorem witness (E : ℕ→Prop) (N v R : ℕ) (vp : 0<v)
    (large : v≤R*(occurrences E N).card) :
    ∃w : ℕ,0<w ∧ w≤N ∧ v≤R*w ∧ E w := by
  classical
  let T := occurrences E N
  have nonempty : T.Nonempty := by
    by_contra h
    have eq : T=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    change v≤R*T.card at large
    simp [eq] at large
    omega
  let w := T.max' nonempty
  have wm : w∈T := max'_mem T nonempty
  obtain ⟨inside,active⟩ := mem_filter.mp wm
  obtain ⟨wp,wn⟩ := mem_Icc.mp inside
  have sub : T⊆Icc 1 w := by
    intro x hx
    obtain ⟨bounds,_⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨(mem_Icc.mp bounds).1,le_max' T x hx⟩
  have count : T.card≤w := by simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card sub
  exact ⟨w,wp,wn,large.trans (Nat.mul_le_mul_left R count),active⟩

/-- Every dense large base yields two entire consecutive blocks of opposite
excursions at one common multiplier. Their lengths and distances from the
origin are comparable to the dense base, uniformly over every B3 set. -/
theorem intervals (P : ℕ) (pp : 0<P) :
    ∃C : ℕ,∃ε : ℝ,0<C ∧ 0<ε ∧ ∀A : Set ℕ,NtupleCondition A 3 → ∀v : ℕ,C≤v →
      v≤P*count A v → ∃q u w : ℕ,(q=2 ∨ q=3) ∧
      v≤C*u ∧ u≤C*v ∧ v≤C*w ∧ w≤C*v ∧
      ∀h : ℕ,C*h≤v →
        ε≤density A (q*(u+h))-density A (u+h) ∧
        density A (q*(w+h))-density A (w+h)≤ -ε := by
  obtain ⟨H,δ,hp,δp,all⟩ := same_prime P pp
  obtain ⟨k,choice⟩ := exists_nat_gt (96/δ)
  have kreal : 96<(k:ℝ)*δ := (div_lt_iff₀ δp).mp choice
  have kp : 0<k := by
    by_contra! z
    have e : k=0 := by omega
    simp [e] at kreal
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have room : 48/(k:ℝ)≤δ/2 := (div_le_iff₀ kr).mpr (by linarith)
  let R := 2*H^2
  have rp : 0<R := Nat.mul_pos (by decide) (Nat.pow_pos hp)
  let C := H+R*k+R*k^3+4*H+1
  have Cr : R*k≤C := by unfold C; omega
  have Cs : R*k^3≤C := by unfold C; omega
  have Cw : 4*H≤C := by unfold C; omega
  have ch : H≤C := by unfold C; omega
  have cr : R≤C := by
    have one := Nat.mul_le_mul_left R (show 1≤k by omega)
    simp only [Nat.mul_one] at one
    omega
  refine ⟨C,δ/2,by omega,by positivity,?_⟩
  intro A B3 v late dense
  obtain ⟨q,prime,up,down⟩ := all A B3 v (by omega) dense
  have vp : 0<v := by omega
  obtain ⟨u,up₀,uc,vu,au⟩ := witness (Site A q true δ) (4*H*v) v R vp up
  obtain ⟨w,wp₀,wc,vw,aw⟩ := witness (Site A q false δ) (4*H*v) v R vp down
  have upC := Nat.mul_le_mul_right v Cw
  have us : k≤u := by
    by_contra! bad
    have t := Nat.mul_lt_mul_of_pos_left bad rp
    omega
  have ws : k≤w := by
    by_contra! bad
    have t := Nat.mul_lt_mul_of_pos_left bad rp
    omega
  have qp : 0<q := by rcases prime with rfl|rfl <;> decide
  refine ⟨q,u,w,prime,vu.trans (Nat.mul_le_mul_right u cr),uc.trans upC,
    vw.trans (Nat.mul_le_mul_right w cr),wc.trans upC,?_⟩
  intro h length
  have calc := Nat.mul_le_mul_right h Cs
  have spread : R*(k^3*h)≤v := by simpa only [Nat.mul_assoc] using calc.trans length
  have a : k^3*h≤u := by
    by_contra! bad
    have e := Nat.mul_lt_mul_of_pos_left bad rp
    omega
  have b : k^3*h≤w := by
    by_contra! bad
    have e := Nat.mul_lt_mul_of_pos_left bad rp
    omega
  have U := abs_le.mp (CubicCountModulus.drift A B3 q u h k qp kp us a)
  have W := abs_le.mp (CubicCountModulus.drift A B3 q w h k qp kp ws b)
  change δ≤density A (q*u)-density A u at au
  change δ≤-(density A (q*w)-density A w) at aw
  exact ⟨by linarith [U.1],by linarith [W.2]⟩

end Erdos41.BilateralDriftIntervals
#print axioms Erdos41.BilateralDriftIntervals.intervals
