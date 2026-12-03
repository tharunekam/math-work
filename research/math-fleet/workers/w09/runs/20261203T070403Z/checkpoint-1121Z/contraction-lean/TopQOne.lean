import TopLocal
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Choose.Vandermonde

namespace MO121687.TopHinge

open Finset

theorem misses_nonneg (g : ℕ) (hg : 0<g) : 0 ≤ misses g := by
  have h : (1:ℚ) ≤ g := by exact_mod_cast hg
  exact sub_nonneg.mpr ((div_le_one (by positivity : (0:ℚ)<g)).mpr h)

private theorem nat_choose_three_rat (n : ℕ) :
    6 * (n.choose 3 : ℚ) = (n:ℚ)*(n-1)*(n-2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  norm_num [Nat.descFactorial_succ, Nat.factorial_succ] at h
  cases n with
  | zero => norm_num
  | succ n =>
    cases n with
    | zero => norm_num [Nat.choose]
    | succ n =>
      push_cast
      have hn : n *((n+1)*(n+2)) = 6*(n+2).choose 3 := by simpa using h
      have hr : (n:ℚ) *((n+1)*(n+2)) = 6*((n+2).choose 3:ℚ) := by exact_mod_cast hn
      linarith only [hr]

/-- Numerator for the probability of avoiding a color with 1 or 3 copies,
with k of the L slots left undrawn. -/
private def num (g u L k : ℚ) : ℚ :=
  (g-u)*k*(L-1)*(L-2) + u*k*(k-1)*(k-2)

private theorem num_step (g u d k : ℕ) (hg : 2≤g) (hu : u≤g)
    (hk : 1≤k) (hL : k + d = g+2*u) :
    (g:ℚ)*num g u (g+2*u) (k-1) ≤ (g-1)*num g u (g+2*u) k := by
  have HG : (2:ℚ) ≤ g := by exact_mod_cast hg
  have HU : (u:ℚ) ≤ g := by exact_mod_cast hu
  have HK : (1:ℚ) ≤ k := by exact_mod_cast hk
  have HL : (k:ℚ)+d=g+2*u := by exact_mod_cast hL
  by_cases hkg : k ≤ g
  · have HKG : (k:ℚ)≤g := by exact_mod_cast hkg
    have hf : 0 ≤ ((k:ℚ)-1)*(k-2) := by
      by_cases he : k=1
      · subst k; norm_num
      · exact mul_nonneg (by linarith) (by exact_mod_cast (show 0 ≤ (k:ℤ)-2 by omega))
    have hA := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr HKG)
        (sub_nonneg.mpr HU)) (show 0 ≤ (g:ℚ)+2*u-1 by linarith))
        (show 0 ≤ (g:ℚ)+2*u-2 by linarith)
    have hB := mul_nonneg (mul_nonneg (show (0:ℚ) ≤ u by positivity)
      (show (0:ℚ) ≤ 3*g-k by linarith)) hf
    unfold num
    linarith only [add_nonneg hA hB]
  · have h1 : (0:ℚ)≤2*u-d := by exact_mod_cast (show (0:ℤ)≤2*u-d by omega)
    have h2 : (0:ℚ)≤4*u-d-3 := by exact_mod_cast (show (0:ℤ)≤4*u-d-3 by omega)
    have ha := mul_nonneg (mul_nonneg (show (0:ℚ)≤g by positivity)
        (show 0≤(g:ℚ)-1 by linarith)) (show 0≤(g:ℚ)-2 by linarith)
    have hb := mul_nonneg (mul_nonneg (show (0:ℚ)≤u by positivity) h1) h2
    have H := mul_nonneg (show (0:ℚ)≤d by positivity) (add_nonneg ha hb)
    have hk' : (k:ℚ)=g+2*u-d := by linarith
    rw [hk']
    unfold num
    linarith only [H]

private theorem num_bound (g u d : ℕ) (hg : 2≤g) (hu : u≤g) (hd : d≤g+2*u) :
    num g u (g+2*u) (g+2*u-d : ℕ) ≤
      num g u (g+2*u) (g+2*u) * (misses g)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    let k := g+2*u-d
    have hk : 0<k := by dsimp [k]; omega
    have hstep := num_step g u d k hg hu hk (by dsimp [k]; omega)
    have hcast : ((g+2*u-(d+1):ℕ):ℚ) = (k:ℚ)-1 := by
      rw [show g+2*u-(d+1)=k-1 by dsimp [k]; omega, Nat.cast_sub hk]; simp
    rw [hcast]
    calc
      _ ≤ num g u (g+2*u) k * misses g := by
        apply (le_of_mul_le_mul_left _ (by positivity : 0<(g:ℚ)))
        have ha : (g:ℚ)*misses g = g-1 := by
          unfold misses hit
          field_simp
        calc
          _ ≤ _ := hstep
          _ = _ := by rw [← ha]; ring
      _ ≤ _ := by
        rw [pow_succ, ←mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih (by omega)) (misses_nonneg _ (by omega))


/-- A single uniformly selected layer, after removal of one distinguished color. -/
def singleGain (g v d : ℕ) : ℚ :=
  (1-(v:ℚ)/g)*(v.choose d:ℚ) + ((v:ℚ)/g)*((v-1).choose d:ℚ)

/-- The layer placing one copy on every color and two extra copies on u colors. -/
def coreGain (g u d : ℕ) : ℚ :=
  (1-(u:ℚ)/g)*((g+2*u-1).choose d:ℚ) + ((u:ℚ)/g)*((g+2*u-3).choose d:ℚ)

private theorem miss_bernoulli (g d : ℕ) (hg : 0<g) :
    1-(d:ℚ)/g ≤ (misses g)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      _ ≤ (1-(d:ℚ)/g)*misses g := by
        unfold misses hit
        push_cast
        field_simp
        linarith only [show (0:ℚ)≤d by positivity]
      _ ≤ _ := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (misses_nonneg _ hg)

theorem singleGain_le (g v d : ℕ) (hg : 0<g) :
    singleGain g v d ≤ (v.choose d:ℚ)*(misses g)^d := by
  by_cases hd : d≤v
  · have hnat := disjoint_choose v 1 d
    simp only [Nat.choose_one_right] at hnat
    have h : (v:ℚ)*((v-1).choose d:ℚ) = (v.choose d:ℚ)*(v-d) := by
      rw [← Nat.cast_sub hd]
      exact_mod_cast hnat
    have eqn : singleGain g v d = (v.choose d:ℚ)*(1-d/g) := by
      unfold singleGain
      field_simp
      linear_combination h
    rw [eqn]
    exact mul_le_mul_of_nonneg_left (miss_bernoulli g d hg) (Nat.cast_nonneg _)
  · simp [singleGain, Nat.choose_eq_zero_of_lt (show v<d by omega),
      Nat.choose_eq_zero_of_lt (show v-1<d by omega)]

theorem coreGain_le (g u d : ℕ) (hg : 2≤g) (hu : u≤g) :
    coreGain g u d ≤ ((g+2*u).choose d:ℚ)*(misses g)^d := by
  by_cases hd : d≤g+2*u
  swap
  · simp [coreGain, Nat.choose_eq_zero_of_lt (show g+2*u<d by omega),
      Nat.choose_eq_zero_of_lt (show g+2*u-1<d by omega),
      Nat.choose_eq_zero_of_lt (show g+2*u-3<d by omega)]
  by_cases huz : u=0
  · subst u
    have h := singleGain_le g g d (by omega)
    simpa [singleGain,coreGain, div_self (by positivity : (g:ℚ)≠0)] using h
  let L := g+2*u
  have Ldef : (L:ℚ)=g+2*u := by dsimp [L]; push_cast; rfl
  have hL : (2:ℚ)<L := by exact_mod_cast (show 2<L by dsimp [L]; omega)
  have hg' : (0:ℚ)<g := by positivity
  have hpos : 0 < (g:ℚ)*L*(L-1)*(L-2) := by
    apply mul_pos (mul_pos (mul_pos hg' (by linarith)) (by linarith)) (by linarith)
  have H := num_bound g u d hg hu hd
  have hchoose (c : ℕ) : (L.choose c:ℚ)*((L-c).choose d:ℚ) =
      (L.choose d:ℚ)*((L-d).choose c:ℚ) := by exact_mod_cast disjoint_choose L c d
  have hone := hchoose 1
  simp only [Nat.choose_one_right] at hone
  have hthree : (L:ℚ)*(L-1)*(L-2)*((L-3).choose d:ℚ) =
      (L.choose d:ℚ)*(L-d:ℕ)*((L-d:ℕ)-1:ℚ)*((L-d:ℕ)-2:ℚ) := by
    rw [← nat_choose_three_rat L]
    calc
      _ = (L.choose d:ℚ)*(6*((L-d).choose 3:ℚ)) := by linear_combination 6 * hchoose 3
      _ = _ := by rw [nat_choose_three_rat]; ring
  have hid : (g:ℚ)*L*(L-1)*(L-2)*coreGain g u d =
      (L.choose d:ℚ)*num g u L (L-d:ℕ) := by
    unfold coreGain
    change (g:ℚ)*L*(L-1)*(L-2)*((1-(u:ℚ)/g)*((L-1).choose d:ℚ) +
      ((u:ℚ)/g)*((L-3).choose d:ℚ)) = _
    unfold num
    field_simp
    linear_combination (g-u)*(L-1)*(L-2)*hone + u*hthree
  have H' : num g u L (L-d:ℕ) ≤ ((g:ℚ)*L*(L-1)*(L-2))*(misses g)^d := by
    have lhs : num g u L (L-d:ℕ) ≤ num g u L L * (misses g)^d := by
      convert H using 1 <;> rw [Ldef]
    rw [show num g u L L = (g:ℚ)*L*(L-1)*(L-2) from by unfold num; ring] at lhs
    exact lhs
  apply le_of_mul_le_mul_left _ hpos
  rw [hid]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left H' (show 0≤(L.choose d:ℚ) by positivity)
    _ = _ := by dsimp [L]; ring


/-- Coefficient convolution for two independent layers. Atoms whose number of
removed slots exceeds the layer length are permitted when their weights vanish. -/
theorem gain_independent_layers {A B : Type*} [Fintype A] [Fintype B]
    (w : A → ℚ) (t : B → ℚ) (a : A → ℕ) (b : B → ℕ) (L N d : ℕ)
    (ha : ∀ i, a i ≤ L ∨ w i = 0) (hb : ∀ j, b j ≤ N ∨ t j = 0) :
    gain univ (fun z : A × B => w z.1*t z.2) (fun z => a z.1+b z.2) (L+N) d =
      ∑ ij ∈ antidiagonal d, gain univ w a L ij.1 * gain univ t b N ij.2 := by
  classical
  have hv (i : A) (j : B) :
      w i*t j*((L+N-(a i+b j)).choose d:ℚ) =
        ∑ ij ∈ antidiagonal d, (w i*((L-a i).choose ij.1:ℚ))*
          (t j*((N-b j).choose ij.2:ℚ)) := by
    rcases ha i with ha | hw
    swap
    · simp [hw]
    rcases hb j with hb | ht
    swap
    · simp [ht]
    rw [show L+N-(a i+b j)=(L-a i)+(N-b j) by omega, Nat.add_choose_eq]
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun ij _ => by ring
  simp only [gain,Fintype.sum_prod_type]
  simp_rw [hv]
  calc
    _ = ∑ ij ∈ antidiagonal d, ∑ i, ∑ j, (w i*((L-a i).choose ij.1:ℚ))*
          (t j*((N-b j).choose ij.2:ℚ)) := by
            conv_rhs => rw [sum_comm]
            apply sum_congr rfl
            intro i hi
            rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro ij hij
      rw [sum_mul]
      exact sum_congr rfl fun i _ => (mul_sum ..).symm

theorem qOne_gain_convolution (g u v d : ℕ) (hg : 2≤g) :
    gain univ (fourMass g u v) (slots 1) (g+2*u+v) d =
      ∑ ij ∈ antidiagonal d, coreGain g u ij.1 * singleGain g v ij.2 := by
  have ha (i : Bool) : 1+2*i.toNat ≤ g+2*u ∨ bernMass g u i=0 := by
    cases i <;> by_cases hu : u=0 <;> simp [bernMass,hu] <;> omega
  have hb (i : Bool) : i.toNat ≤ v ∨ bernMass g v i=0 := by
    cases i <;> by_cases hv : v=0 <;> simp [bernMass,hv]
    omega
  rw [show gain univ (fourMass g u v) (slots 1) (g+2*u+v) d =
      ∑ ij ∈ antidiagonal d, gain univ (bernMass g u) (fun i => 1+2*i.toNat) (g+2*u) ij.1 *
        gain univ (bernMass g v) Bool.toNat v ij.2 from
      gain_independent_layers _ _ _ _ _ _ _ ha hb]
  apply sum_congr rfl
  intro ij hij
  simp [gain, bernMass, coreGain, singleGain]
  ring

/-- The complete q=1 pointwise estimate. The proof covers all group sizes
uniformly by adjacent-degree contraction and independent-layer convolution. -/
theorem qOne_localGap_nonneg (g u v d : ℕ) (hg : 2≤g) (hu : u≤g) (hv : v≤g) :
    0 ≤ localGap g (g+2*u+v) d 1 u v := by
  unfold localGap
  apply sub_nonneg.mpr
  rw [qOne_gain_convolution _ _ _ _ hg]
  have HG : (0:ℚ)<g := by positivity
  have HV : (v:ℚ)≤g := by exact_mod_cast hv
  have Hm := misses_nonneg g (by omega)
  have hvp (k : ℕ) : 0≤singleGain g v k := by
    have h : 0≤1-(v:ℚ)/g := sub_nonneg.mpr ((div_le_one HG).mpr HV)
    unfold singleGain
    positivity
  calc
    _ ≤ ∑ ij ∈ antidiagonal d, (((g+2*u).choose ij.1:ℚ)*(misses g)^ij.1)*
          ((v.choose ij.2:ℚ)*(misses g)^ij.2) := by
            apply sum_le_sum
            intro ij hij
            exact mul_le_mul (coreGain_le _ _ _ hg hu) (singleGain_le _ _ _ (by omega))
              (hvp _) (by positivity)
    _ = _ := by
      rw [Nat.add_choose_eq, Nat.cast_sum, sum_mul]
      apply sum_congr rfl
      intro ij hij
      have h := mem_antidiagonal.mp hij
      rw [← h, pow_add, Nat.cast_mul]
      ring

end MO121687.TopHinge

#print axioms MO121687.TopHinge.coreGain_le
#print axioms MO121687.TopHinge.qOne_localGap_nonneg
