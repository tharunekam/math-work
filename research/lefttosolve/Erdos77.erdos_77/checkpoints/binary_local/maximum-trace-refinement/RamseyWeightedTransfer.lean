import RamseyWeightLevels
import RamseyWeightTelescope
import Mathlib.Algebra.Order.Floor.Ring

namespace Erdos77Inverse

open SimpleGraph Finset

private theorem unit_pow {x : ℝ} (h0 : 0≤x) (h1 : x≤1) (n : ℕ) : x^n≤1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right ih h0).trans (by simpa using h1)

private theorem group_bound {V : Type*} (s : Finset V) (w : V → ℝ)
    (q l : ℕ) (u : ℝ) (nonneg : ∀ i∈s,0≤w i) (point : ∀ i∈s,w i≤u)
    (count : s.card≤l^q) (u0 : 0≤u) :
    (∑ i∈s,w i^(q+2)) ≤ (l:ℝ)^q*u^(q+2) := by
  have candidate := s.sum_le_card_nsmul (fun i => w i^(q+2)) (u^(q+2))
    (fun i hi => pow_le_pow_left₀ (nonneg i hi) (point i hi) _)
  have cast : (s.card:ℝ)≤(l:ℝ)^q := by exact_mod_cast count
  have first : (∑ i∈s,w i^(q+2))≤(s.card:ℝ)*u^(q+2) := by
    simpa only [nsmul_eq_mul] using candidate
  exact first.trans (mul_le_mul_of_nonneg_right cast (pow_nonneg u0 _))

/-- Quantitative canonical transfer: an integer uniform-weight exponent
q≥2 valid on every prefix yields the weighted exponent q+2 for every
actual graph, including ties and zero vertex weights. -/
theorem canonical_weighted_power {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (nonneg : ∀ v,0≤w v) (cap : HomogeneousWeightCap G w 1)
    (q : ℕ) (q2 : 2≤q) (profile : ∀ j≤Fintype.card V,j≤(guaranteedOrder j)^q) :
    (∑ v,w v^(q+2))≤1 := by
  classical
  by_cases empty : (univ : Finset V)=∅
  · rw [empty,sum_empty]
    norm_num
  obtain ⟨v,hv,largest⟩ := (univ : Finset V).exists_max_image w
    (Finset.nonempty_iff_ne_empty.mpr empty)
  let S := (univ : Finset V).erase v
  let d := vertexOrder w
  let D := S.image d
  let F (j : ℕ) := S.filter (fun i => d i=j)
  let X (j : ℕ) := ∑ i∈F j,w i^(q+2)
  let e : ℝ := 1-w v
  have vmax : w v≤1 := by
    have singleton : G.IsClique (({v} : Finset V) : Set V) := by
      simpa only [Finset.coe_singleton] using (SimpleGraph.isClique_singleton (G:=G) v)
    simpa using cap {v} (Or.inl singleton)
  have e0 : 0≤e := sub_nonneg.mpr vmax
  have split : w v^(q+2)+(∑ i∈S,w i^(q+2))=∑ i,w i^(q+2) :=
    Finset.add_sum_erase univ _ hv
  have collect : (∑ j∈D,X j)=∑ i∈S,w i^(q+2) :=
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem d hi) _
  have level2 (j : ℕ) (hj : j∈D) : 2≤j := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact second_level_at_least_two w (Finset.mem_erase.mp hi).1.symm (largest i (mem_univ _))
  have count (j : ℕ) : (F j).card≤j^q := level_fiber_bound w q profile S j
  have lowWeight (i : V) (hi : i∈S) : w i≤e := by
    have pair := two_weights_le G w 1 cap (Finset.mem_erase.mp hi).1
    dsimp [e]
    linarith
  have byInverse (j : ℕ) (hj : j∈D) : X j≤1/(j:ℝ)^2 := by
    have pos : 0<(j:ℝ) := by exact_mod_cast (show 0<j by have := level2 j hj; omega)
    have group := group_bound (F j) w q j (1/(j:ℝ)) (fun i _ => nonneg i) (fun i hi => by
      have capI := level_weight_cap G w 1 cap i
      have dj : vertexOrder w i=j := (mem_filter.mp hi).2
      rw [dj] at capI
      exact (le_div_iff₀ pos).mpr (by simpa only [mul_comm] using capI)) (count j) (by positivity)
    calc
      X j ≤ _ := group
      _ = 1/(j:ℝ)^2 := by rw [one_div_pow,pow_add]; field_simp [ne_of_gt pos]
  have atMostE (j : ℕ) :
      X j≤(j:ℝ)^q*e^(q+2) := group_bound (F j) w q j e (fun i _ => nonneg i)
        (fun i hi => lowWeight i (mem_filter.mp hi).1) (count j) e0
  by_cases zero : e=0
  · have ws : ∀ i∈S, w i=0 := fun i hi => le_antisymm
      ((lowWeight i hi).trans (le_of_eq zero)) (nonneg i)
    have sum0 : (∑ i∈S,w i^(q+2))=0 := Finset.sum_eq_zero (fun i hi => by simp [ws i hi])
    rw [←split,sum0,add_zero]
    exact unit_pow (nonneg v) vmax _
  have epos : 0<e := lt_of_le_of_ne e0 (Ne.symm zero)
  have exp4 : q+2=4+(q-2) := by omega
  have max4 : w v^(q+2)≤(1-e)^4 := by
    have rem := unit_pow (nonneg v) vmax (q-2)
    rw [exp4,pow_add,show 1-e=w v by dsimp [e]; ring]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left rem (pow_nonneg (nonneg v) 4)
  by_cases near : e≤1/3
  · let L := ⌊1/e⌋₊
    let small := D.filter (fun j => j≤L)
    let big := D.filter (fun j => ¬j≤L)
    have floorLe : (L:ℝ)*e≤1 := (le_div_iff₀ epos).mp (Nat.floor_le (by positivity))
    have floorLt : 1<((L:ℝ)+1)*e := (div_lt_iff₀ epos).mp (Nat.lt_floor_add_one _)
    have smallCount : small.card≤L := by
      have sub : small⊆Icc 1 L := by
        intro j hj
        have h := mem_filter.mp hj
        exact mem_Icc.mpr ⟨by have := level2 j h.1; omega,h.2⟩
      simpa using Finset.card_le_card sub
    have smallPoint (j : ℕ) (hj : j∈small) : X j≤e^2 := by
      have le : (j:ℝ)≤L := by exact_mod_cast (mem_filter.mp hj).2
      have term := unit_pow (show 0≤(j:ℝ)*e by positivity)
        ((mul_le_mul_of_nonneg_right le e0).trans floorLe) q
      calc
        X j ≤ _ := atMostE j
        _ = ((j:ℝ)*e)^q*e^2 := by rw [mul_pow,pow_add]; ring
        _ ≤ _ := by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right term (sq_nonneg e)
    have smallSum : (∑ j∈small,X j)≤e := by
      have sum := small.sum_le_card_nsmul X (e^2) smallPoint
      have bounded : (small.card:ℝ)≤L := by exact_mod_cast smallCount
      have scale := mul_le_mul_of_nonneg_right floorLe e0
      have low := mul_le_mul_of_nonneg_right bounded (sq_nonneg e)
      simp only [nsmul_eq_mul] at sum
      nlinarith only [sum,scale,low]
    have bigSum : (∑ j∈big,X j)≤(6/5)*e := by
      have tail := Erdos77WeightBudget.inverse_square_tail big (L+1) (by omega)
        (fun j hj => by have h := (mem_filter.mp hj).2; omega)
      have cmp := Finset.sum_le_sum (s:=big) (fun j hj => byInverse j (mem_filter.mp hj).1)
      simp only [Nat.cast_add,Nat.cast_one] at tail
      have denom : 0<(L:ℝ)+1-1/2 := by linarith [Nat.cast_nonneg (α:=ℝ) L]
      have finish : 1/((L:ℝ)+1-1/2)≤(6/5)*e := (div_le_iff₀ denom).mpr (by nlinarith only [floorLt,near])
      exact cmp.trans (tail.trans finish)
    have pieces : (∑ j∈small,X j)+(∑ j∈big,X j)=∑ j∈D,X j :=
      Finset.sum_filter_add_sum_filter_not D (fun j => j≤L) X
    have total : (∑ j∈D,X j)≤(1+6/5)*e := by linarith
    have finish := Erdos77WeightBudget.near_maximum_four e (∑ j∈D,X j) e0 near total
    linarith only [split,collect,max4,finish]
  · have all := (Finset.sum_le_sum (s:=D) byInverse).trans
      (Erdos77WeightBudget.inverse_square_from_two D level2)
    have x2 : w v≤2/3 := by dsimp [e] at near; linarith
    have pow3 := Erdos77WeightBudget.away_maximum_mass (w v) (∑ j∈D,X j) (nonneg v) x2 all
    have smaller : w v^4≤w v^3 := by
      rw [show w v^4=w v^3*w v by ring]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left vmax (pow_nonneg (nonneg v) 3)
    have eq : 1-e=w v := by dsimp [e]; ring
    rw [eq] at max4
    linarith only [split,collect,max4,smaller,pow3]

end Erdos77Inverse

#print axioms Erdos77Inverse.canonical_weighted_power
