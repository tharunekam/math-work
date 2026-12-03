import TopBinomial
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

namespace MO121687.TopHinge

open Finset

/-- Rational mass of a selected/not-selected subset membership flag. -/
def bernMass (g k : ℕ) (i : Bool) : ℚ := if i then (k:ℚ)/g else 1-(k:ℚ)/g

def fourMass (g u v : ℕ) (i : Bool × Bool) : ℚ :=
  bernMass g u i.1 * bernMass g v i.2

def slots (q : ℕ) (i : Bool × Bool) : ℕ := q + 2*i.1.toNat + i.2.toNat

def hit (g : ℕ) : ℚ := 1/(g:ℚ)

def misses (g : ℕ) : ℚ := 1-hit g

def iid (g L : ℕ) : ℕ → ℚ := binMass L (hit g) (misses g)

def localGap (g L d q u v : ℕ) : ℚ :=
  (L.choose d : ℚ) * (misses g)^d - gain univ (fourMass g u v) (slots q) L d

def putGap (g L q u v j : ℕ) : ℚ :=
  put (range (L+1)) (iid g L) id j - put univ (fourMass g u v) (slots q) j

theorem iid_sum (g L : ℕ) : ∑ i ∈ range (L+1), iid g L i = 1 := by
  rw [iid, binMass_sum]
  simp [misses]

theorem iid_gain (g L d : ℕ) :
    gain (range (L+1)) (iid g L) id L d = (L.choose d : ℚ)*(misses g)^d := by
  rw [iid, binMass_gain]
  simp [misses]

theorem iid_mean (g L : ℕ) : ∑ i ∈ range (L+1), iid g L i*(i:ℚ) = (L:ℚ)*hit g := by
  have H := iid_gain g L 1
  simp only [gain,id_eq,Nat.choose_one_right,pow_one] at H
  have hsum : (∑ i ∈ range (L+1), iid g L i * ((L-i:ℕ):ℚ)) =
      (L:ℚ)*(∑ i ∈ range (L+1), iid g L i) - ∑ i ∈ range (L+1), iid g L i*(i:ℚ) := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [Nat.cast_sub (by simpa using hi : i ≤ L)]
    ring
  rw [hsum,iid_sum] at H
  unfold misses at H
  linarith

theorem four_sum (g u v : ℕ) : ∑ i, fourMass g u v i = 1 := by
  simp [Fintype.sum_prod_type, fourMass, bernMass]
  ring

theorem four_mean (g q u v : ℕ) (hg : g ≠ 0) :
    (∑ i, fourMass g u v i * (slots q i:ℚ)) = ((q*g+2*u+v:ℕ):ℚ)*hit g := by
  simp [Fintype.sum_prod_type, fourMass, bernMass, slots, hit,
    Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

theorem iid_nonneg (g L c : ℕ) (hg : 0 < g) : 0 ≤ iid g L c := by
  have h : (1:ℚ) ≤ g := by exact_mod_cast hg
  have hmiss : 0 ≤ misses g := by
    unfold misses hit
    exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < (g:ℚ))).mpr h)
  unfold iid binMass
  have : 0 ≤ hit g := by unfold hit; positivity
  positivity

/-- Every strike at or above three is automatically nonnegative for q=0. -/
theorem putGap_high (g u v j : ℕ) (hg : 0 < g) (hj : 3 ≤ j) :
    0 ≤ putGap g (2*u+v) 0 u v j := by
  unfold putGap
  apply put_ge_of_support
  · intro i hi
    exact iid_nonneg _ _ _ hg
  · rw [iid_sum, four_sum]
  · simp only [id_eq, iid_mean]
    simpa using (four_mean g 0 u v (Nat.ne_of_gt hg)).symm
  · intro i hi
    left
    obtain ⟨a,b⟩ := i
    cases a <;> cases b <;> simp [slots] <;> omega

/-- Exact gain-to-two-put interface; the weights vanish for all j≥L. -/
theorem localGap_expansion (g L q u v J k : ℕ) (hL : L ≤ J) :
    localGap g L (k+2) q u v =
      ∑ j ∈ range J, (hingeWeight L k j : ℚ) * putGap g L q u v j := by
  unfold localGap putGap
  rw [← iid_gain, gain_eq_puts _ _ _ J L k hL, gain_eq_puts _ _ _ J L k hL,
    ←sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- Explicit signed densities used in the finite-grid and analytic certificates. -/
theorem putGap_one (g L u v : ℕ) :
    putGap g L 0 u v 1 =
      misses g ^ L - (1-(u:ℚ)/g)*(1-(v:ℚ)/g) := by
  have hi : put (range (L+1)) (iid g L) id 1 = misses g ^ L := by
    unfold put
    rw [sum_eq_single 0]
    · simp [iid, binMass]
    · intro b hb hn
      have hz : 1-b=0 := by omega
      simp [hz]
    · simp
  unfold putGap
  rw [hi]
  simp [put, Fintype.sum_prod_type, slots, fourMass, bernMass]

theorem putGap_two (g L u v : ℕ) :
    putGap g L 0 u v 2 =
      2*(misses g)^L + (L:ℚ)*hit g*(misses g)^(L-1)
        - (1-(u:ℚ)/g)*(2-(v:ℚ)/g) := by
  have hi : put (range (L+1)) (iid g L) id 2 =
      2*(misses g)^L + (L:ℚ)*hit g*(misses g)^(L-1) := by
    cases L with
    | zero => simp [put, iid, binMass]
    | succ m =>
      unfold put
      rw [sum_range_succ', sum_range_succ']
      have hzero : ∀ k : ℕ, 2-(k+1+1)=0 := by intro k; omega
      simp [hzero, iid, binMass]
      ring
  unfold putGap
  rw [hi]
  simp [put,Fintype.sum_prod_type, slots, fourMass, bernMass]
  ring

theorem localGap_zero (g L q u v : ℕ) : localGap g L 0 q u v = 0 := by
  simp [localGap,gain,four_sum]

theorem slots_le_or_zero (g q u v : ℕ) (hg : 0<g) (i : Bool × Bool) :
    slots q i ≤ q*g+2*u+v ∨ fourMass g u v i = 0 := by
  have hq : q ≤ q*g := by simpa using (Nat.mul_le_mul_left q hg)
  obtain ⟨a,b⟩ := i
  cases a <;> cases b <;> by_cases hu : u=0 <;> by_cases hv : v=0 <;>
    simp [slots,fourMass,bernMass,hu,hv] <;> omega

theorem localGap_one (g q u v : ℕ) (hg : 0 < g) :
    localGap g (q*g+2*u+v) 1 q u v = 0 := by
  let L := q*g+2*u+v
  have H : gain univ (fourMass g u v) (slots q) L 1 =
      (L:ℚ)*(∑ i, fourMass g u v i) - ∑ i, fourMass g u v i*(slots q i:ℚ) := by
    simp only [gain, Nat.choose_one_right]
    rw [mul_sum, ←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rcases slots_le_or_zero g q u v hg i with h | h
    · rw [Nat.cast_sub h]; ring
    · simp [h]
  change (L.choose 1:ℚ)*(misses g)^1-gain _ _ _ _ _=0
  rw [H,four_sum,four_mean g q u v (by omega),Nat.choose_one_right,pow_one]
  change (L:ℚ)*misses g - ((L:ℚ)*1 - (L:ℚ)*hit g) = 0
  unfold misses
  ring

/-- Direct two-put reduction on the actual hypergeometric support. Only
monotonicity on the grid is needed, so zero extension beyond the support is
irrelevant. The increasing weight includes the coefficient of the exterior
polynomial at the prescribed lower monomial. -/
theorem localGap_nonneg_of_two_puts {X : Type*} [Preorder X]
    (grid : Finset X) (w f : X → ℚ) (g J : ℕ) (hg : 0<g)
    (u v : X → ℕ) (L : X → ℕ) (hdef : ∀ x ∈ grid, L x=2*u x+v x)
    (bound : ∀ x ∈ grid, L x ≤ J) (hL : MonotoneOn L (grid : Set X))
    (hw : ∀ x ∈ grid, 0≤w x) (hf : ∀ x ∈ grid, 0≤f x)
    (hfm : MonotoneOn f (grid : Set X))
    (h12 : ∀ j ∈ ({1,2}:Finset ℕ), ∀ H : X → ℚ,
      (∀ x ∈ grid, 0 ≤ H x) → MonotoneOn H (grid : Set X) →
      0 ≤ ∑ x ∈ grid, w x * H x * putGap g (L x) 0 (u x) (v x) j)
    (d : ℕ) :
    0 ≤ ∑ x ∈ grid, w x*f x*localGap g (L x) d 0 (u x) (v x) := by
  classical
  rcases d with _ | d
  · simp [localGap_zero]
  rcases d with _ | k
  · apply sum_nonneg
    intro x hx
    rw [hdef x hx,show 2*u x+v x=0*g+2*u x+v x by omega,
      localGap_one g 0 _ _ hg, mul_zero]
  have expand : (∑ x ∈ grid, w x*f x*localGap g (L x) (k+2) 0 (u x) (v x)) =
      ∑ j ∈ range J, ∑ x ∈ grid, w x*(f x*(hingeWeight (L x) k j:ℚ))*
        putGap g (L x) 0 (u x) (v x) j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [localGap_expansion _ _ _ _ _ _ _ (bound x hx), mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [expand]
  apply sum_nonneg
  intro j hj
  by_cases hsmall : j=1 ∨ j=2
  · apply h12 j (by simpa using hsmall)
    · intro x hx
      exact mul_nonneg (hf x hx) (Nat.cast_nonneg _)
    · intro x hx y hy hxy
      exact mul_le_mul (hfm hx hy hxy)
        (by exact_mod_cast hingeWeight_mono k j (hL hx hy hxy)) (Nat.cast_nonneg _) (hf y hy)
  · apply sum_nonneg
    intro x hx
    by_cases hj0 : j=0
    · subst j
      simp [putGap, put]
    · apply mul_nonneg (mul_nonneg (hw x hx) (mul_nonneg (hf x hx) (Nat.cast_nonneg _)))
      rw [hdef x hx]
      exact putGap_high _ _ _ _ hg (by omega)

end MO121687.TopHinge

#print axioms MO121687.TopHinge.localGap_expansion
#print axioms MO121687.TopHinge.putGap_high

#print axioms MO121687.TopHinge.putGap_one
#print axioms MO121687.TopHinge.putGap_two
#print axioms MO121687.TopHinge.localGap_nonneg_of_two_puts
