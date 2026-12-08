import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-! An exact certificate for the Vega13 mass stratum. The proof checks every selector row, half-mass identity and graph-energy inequality. -/

namespace W113Vega13.AffineSelectors
open scoped BigOperators
variable {V : Type*} [Fintype V]
noncomputable def line (A : V → V → ℤ) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, (A i j : ℝ) * w j
noncomputable def energy (R : V → V → Prop) [DecidableRel R] (s : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if R i j then s i * s j else 0
theorem doubled_mass (A : V → V → ℤ) (D : ℤ) (w : V → ℝ)
    (hcol : ∀ j, 2 * (∑ i, A i j) = D) :
    2 * (∑ i, line A w i) = (D : ℝ) * ∑ j, w j := by
  unfold line
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  have hc : (2 : ℝ) * (∑ i, (A i j : ℝ)) = (D : ℝ) := by exact_mod_cast hcol j
  rw [hc]
theorem energy_div (R : V → V → Prop) [DecidableRel R] (L : V → ℝ) (D : ℝ) :
    energy R (fun i => L i / D) = energy R L / D ^ 2 := by
  unfold energy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, div_mul_div_comm, pow_two]
  · simp only [if_neg h, zero_div]
theorem half_of_margin
    (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) (hw : (∑ j, w j) = 1)
    (A : V → V → ℤ) (D : ℤ) (hD : 0 < D)
    (hcol : ∀ j, 2 * (∑ i, A i j) = D)
    (hrow : ∀ i, 0 ≤ line A w i ∧ line A w i ≤ (D : ℝ) * w i)
    (hm : 0 ≤ (∑ j, w j)^2 - 25 * energy R (line A w) / (D : ℝ)^2) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  refine ⟨fun i => line A w i / (D : ℝ), ?_, ?_, ?_⟩
  · intro i
    exact ⟨div_nonneg (hrow i).1 hd.le, (div_le_iff₀ hd).2 (by
      simpa only [mul_comm (D : ℝ)] using (hrow i).2)⟩
  · rw [← Finset.sum_div]
    apply (div_eq_iff (ne_of_gt hd)).2
    have h := doubled_mass A D w hcol
    rw [hw, mul_one] at h
    linarith
  · rw [energy_div, ← mul_div_assoc]
    rw [hw, one_pow] at hm
    linarith
theorem half_of_mixture {K : Type*} [Fintype K] [Nonempty K]
    (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) (hw : (∑ j, w j) = 1)
    (A : K → V → V → ℤ) (D : K → ℤ) (a : K → ℝ)
    (hD : ∀ k, 0 < D k) (ha : ∀ k, 0 < a k)
    (hcol : ∀ k j, 2 * (∑ i, A k i j) = D k)
    (hrow : ∀ k i, 0 ≤ line (A k) w i ∧ line (A k) w i ≤ (D k : ℝ) * w i)
    (hm : 0 ≤ ∑ k, a k * ((∑ j, w j)^2 - 25 * energy R (line (A k) w) / (D k : ℝ)^2)) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  classical
  let m (k : K) := (∑ j, w j)^2 - 25 * energy R (line (A k) w) / (D k : ℝ)^2
  have hx : ∃ k, 0 ≤ m k := by
    by_contra h
    have hneg (k : K) : a k * m k < 0 :=
      mul_neg_of_pos_of_neg (ha k) (lt_of_not_ge (fun hk => h ⟨k, hk⟩))
    have hn : (∑ k, a k * m k) < ∑ _k : K, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · exact fun k _ => (hneg k).le
      · obtain ⟨k⟩ := ‹Nonempty K›
        exact ⟨k, Finset.mem_univ k, hneg k⟩
    rw [Finset.sum_const_zero] at hn
    exact (not_lt_of_ge hm) hn
  obtain ⟨k, hk⟩ := hx
  exact half_of_margin R w hw (A k) (D k) (hD k) (hcol k) (hrow k) hk
end W113Vega13.AffineSelectors

namespace W113Vega13.PackedRadix
abbrev Coeff (n : ℕ) := Fin n → ℤ
def pack (base : ℤ) : {n : ℕ} → Coeff n → ℤ
  | 0, _ => 0
  | _ + 1, f => f 0 + base * pack base (fun i => f i.succ)
theorem pack_add (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i + g i) = pack base f + pack base g := by
  induction n with
  | zero => simp only [pack, add_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_sub (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i - g i) = pack base f - pack base g := by
  induction n with
  | zero => simp only [pack, sub_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_scale (base k : ℤ) {n : ℕ} (f : Coeff n) :
    pack base (fun i => k * f i) = k * pack base f := by
  induction n with
  | zero => simp only [pack, mul_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ)]
    ring
theorem pack_zero (base : ℤ) (n : ℕ) : pack base (fun _ : Fin n => (0 : ℤ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack, ih, mul_zero, add_zero]
def linearCombination {n : ℕ} (terms : List (ℕ × Coeff n)) : Coeff n :=
  fun i => (terms.map fun t => (t.1 : ℤ) * t.2 i).sum
theorem pack_combination (base : ℤ) {n : ℕ} (terms : List (ℕ × Coeff n)) :
    pack base (linearCombination terms) =
      (terms.map fun t => (t.1 : ℤ) * pack base t.2).sum := by
  induction terms with
  | nil =>
    exact pack_zero base n
  | cons a t ih =>
    have heq : linearCombination (a :: t) =
        fun i => (a.1 : ℤ) * a.2 i + linearCombination t i := by
      funext i
      simp only [linearCombination, List.map_cons, List.sum_cons]
    rw [heq, pack_add, pack_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def checkGuards (base guard : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n + 1, value => decide (guard ≤ value % base) && checkGuards base guard n (value / base)
theorem checkGuards_sound (base guard : ℤ) {n : ℕ} (f : Coeff n)
    (hb : 0 < base) (hbound : ∀ i, 0 ≤ guard + f i ∧ guard + f i < base)
    (hc : checkGuards base guard n (pack base (fun i => guard + f i)) = true) :
    ∀ i, 0 ≤ f i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let tail : Coeff n := fun i => f i.succ
    let tv : ℤ := pack base (fun i => guard + tail i)
    change (decide (guard ≤ (guard + f 0 + base * tv) % base) &&
      checkGuards base guard n ((guard + f 0 + base * tv) / base)) = true at hc
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hc
    have hh : 0 ≤ f 0 := by
      have hh' := of_decide_eq_true hhead
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (hbound 0).1 (hbound 0).2] at hh'
      linarith
    have hq : (guard + f 0 + base * tv) / base = tv := by
      rw [Int.add_mul_ediv_left _ _ (ne_of_gt hb),
        Int.ediv_eq_zero_of_lt (hbound 0).1 (hbound 0).2, zero_add]
    rw [hq] at htail
    have htail' : ∀ i, 0 ≤ tail i := ih tail (fun i => hbound i.succ) htail
    exact Fin.cases hh (fun i => htail' i)
def sumPacked (terms : List (ℕ × ℤ)) : ℤ :=
  (terms.map fun t => (t.1 : ℤ) * t.2).sum
def totalWeight {α : Type*} (terms : List (ℕ × α)) : ℕ := (terms.map Prod.fst).sum
theorem combination_abs_bound {n : ℕ} (terms : List (ℕ × Coeff n)) (bound : ℤ)
    (_hb : 0 ≤ bound) (ht : ∀ t ∈ terms, ∀ i, -bound ≤ t.2 i ∧ t.2 i ≤ bound) :
    ∀ i, -(totalWeight terms : ℤ) * bound ≤ linearCombination terms i ∧
       linearCombination terms i ≤ (totalWeight terms : ℤ) * bound := by
  induction terms with
  | nil =>
    intro i
    simp only [totalWeight, linearCombination, List.map_nil, List.sum_nil, Int.natCast_zero,
      neg_zero, zero_mul, le_refl, and_self]
  | cons a t ih =>
    intro i
    have ha := ht a (List.mem_cons_self) i
    have hrest := ih (fun u hu => ht u (List.mem_cons_of_mem a hu)) i
    have hw : (0 : ℤ) ≤ a.1 := Int.natCast_nonneg _
    have hlo := mul_le_mul_of_nonneg_left ha.1 hw
    have hhi := mul_le_mul_of_nonneg_left ha.2 hw
    simp only [totalWeight, linearCombination, List.map_cons, List.sum_cons, Int.natCast_add]
    dsimp only [totalWeight, linearCombination] at hrest
    constructor <;> nlinarith only [hrest.1, hrest.2, hlo, hhi]
structure Entry (n : ℕ) where
  coeff : Coeff n
  value : ℤ
def entriesCoeff {n : ℕ} (ts : List (ℕ × Entry n)) : List (ℕ × Coeff n) :=
  ts.map fun t => (t.1, t.2.coeff)
def entriesValue {n : ℕ} (ts : List (ℕ × Entry n)) : List (ℕ × ℤ) :=
  ts.map fun t => (t.1, t.2.value)
def Correct {n : ℕ} (base bound : ℤ) (e : Entry n) : Prop :=
  e.value = pack base e.coeff ∧ ∀ i, -bound ≤ e.coeff i ∧ e.coeff i ≤ bound
theorem entries_pack {n : ℕ} (base bound : ℤ) (ts : List (ℕ × Entry n))
    (ht : ∀ t ∈ ts, Correct base bound t.2) :
    pack base (linearCombination (entriesCoeff ts)) = sumPacked (entriesValue ts) := by
  rw [pack_combination]
  unfold sumPacked entriesValue entriesCoeff
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t hmem
  dsimp only [Function.comp_apply]
  rw [(ht t hmem).1]
theorem entries_bound {n : ℕ} (base bound : ℤ) (ts : List (ℕ × Entry n))
    (hb : 0 ≤ bound) (ht : ∀ t ∈ ts, Correct base bound t.2) (i : Fin n) :
    -(totalWeight ts : ℤ) * bound ≤ linearCombination (entriesCoeff ts) i ∧
      linearCombination (entriesCoeff ts) i ≤ (totalWeight ts : ℤ) * bound := by
  have h := combination_abs_bound (entriesCoeff ts) bound hb
    (by
      intro t hmem j
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
      exact (ht u hu).2 j) i
  have hweight : totalWeight (entriesCoeff ts) = totalWeight ts := by
    clear h ht
    induction ts with
    | nil => rfl
    | cons u us ih =>
      change u.1 + totalWeight (entriesCoeff us) = u.1 + totalWeight us
      rw [ih]
  rw [hweight] at h
  exact h
def checkPacked {n : ℕ} (base guard bound : ℤ) (lhs rhs : List (ℕ × Entry n)) : Bool :=
  decide (0 ≤ bound ∧ bound * ((totalWeight lhs : ℤ) + (totalWeight rhs : ℤ)) < guard ∧
    2 * guard ≤ base) &&
    checkGuards base guard n (pack base (fun _ : Fin n => guard) +
      sumPacked (entriesValue lhs) - sumPacked (entriesValue rhs))
theorem checkPacked_sound {n : ℕ} (base guard bound : ℤ) (lhs rhs : List (ℕ × Entry n))
    (hl : ∀ t ∈ lhs, Correct base bound t.2) (hr : ∀ t ∈ rhs, Correct base bound t.2)
    (hc : checkPacked base guard bound lhs rhs = true) :
    ∀ i, 0 ≤ linearCombination (entriesCoeff lhs) i - linearCombination (entriesCoeff rhs) i := by
  obtain ⟨hbound', hcheck⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb, hsize, hbase⟩ := of_decide_eq_true hbound'
  let l := linearCombination (entriesCoeff lhs)
  let r := linearCombination (entriesCoeff rhs)
  have hmass : 0 ≤ (totalWeight lhs : ℤ) + (totalWeight rhs : ℤ) :=
    add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hg : 0 < guard := lt_of_le_of_lt (mul_nonneg hb hmass) hsize
  have hpos : 0 < base := by linarith
  have hlim (i : Fin n) : 0 ≤ guard + (l i - r i) ∧ guard + (l i - r i) < base := by
    have hli := entries_bound base bound lhs hb hl i
    have hri := entries_bound base bound rhs hb hr i
    change -(totalWeight lhs : ℤ) * bound ≤ l i ∧ l i ≤ (totalWeight lhs : ℤ) * bound at hli
    change -(totalWeight rhs : ℤ) * bound ≤ r i ∧ r i ≤ (totalWeight rhs : ℤ) * bound at hri
    constructor <;> nlinarith only [hsize, hbase, hli.1, hli.2, hri.1, hri.2]
  have heq : pack base (fun i => guard + (l i - r i)) =
      pack base (fun _ : Fin n => guard) + sumPacked (entriesValue lhs) -
        sumPacked (entriesValue rhs) := by
    rw [pack_add, pack_sub, entries_pack base bound lhs hl, entries_pack base bound rhs hr]
    ring
  apply checkGuards_sound base guard (fun i => l i - r i) hpos hlim
  rw [heq]
  exact hcheck
end W113Vega13.PackedRadix

namespace W113Vega13.QuadraticCertificate
open scoped BigOperators
abbrev Linear (n : ℕ) := Fin n → ℤ
abbrev Quadratic (n : ℕ) := Fin n → Fin n → ℤ
noncomputable def evalLinear {n : ℕ} (l : Linear n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (l i : ℝ) * x i
noncomputable def eval {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (q i j : ℝ) * x i * x j
def add {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j + r i j
def sub {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j - r i j
def scale {n : ℕ} (a : ℕ) (q : Quadratic n) : Quadratic n := fun i j => (a : ℤ) * q i j
def transpose {n : ℕ} (q : Quadratic n) : Quadratic n := fun i j => q j i
def outer {n : ℕ} (l m : Linear n) : Quadratic n := fun i j => l i * m j
theorem eval_add {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (add q r) x = eval q x + eval r x := by
  simp only [eval, add, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_sub {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (sub q r) x = eval q x - eval r x := by
  simp only [eval, sub, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_scale {n : ℕ} (a : ℕ) (q : Quadratic n) (x : Fin n → ℝ) :
    eval (scale a q) x = (a : ℝ) * eval q x := by
  simp only [eval, scale, Int.cast_mul, Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem eval_transpose {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) :
    eval (transpose q) x = eval q x := by
  unfold eval transpose
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem eval_outer {n : ℕ} (l m : Linear n) (x : Fin n → ℝ) :
    eval (outer l m) x = evalLinear l x * evalLinear m x := by
  calc
    _ = ∑ i, ∑ j, ((l i : ℝ) * x i) * ((m j : ℝ) * x j) := by
      unfold eval outer
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul]
      ring
    _ = _ := by
      unfold evalLinear
      symm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
theorem eval_nonneg_of_coefficients {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hq : ∀ i j, 0 ≤ q i j) : 0 ≤ eval q x := by
  unfold eval
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (Int.cast_nonneg (hq i j)) (hx i)) (hx j)
theorem eval_nonneg_of_symmetric_coefficients {n : ℕ}
    (q : Quadratic n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hq : ∀ i j, i ≤ j → 0 ≤ q i j + q j i) : 0 ≤ eval q x := by
  have hall (i j : Fin n) : 0 ≤ q i j + q j i := by
    by_cases hij : i ≤ j
    · exact hq i j hij
    · simpa only [add_comm] using hq j i (le_of_not_ge hij)
  have hs := eval_nonneg_of_coefficients (add q (transpose q)) x hx hall
  rw [eval_add, eval_transpose] at hs
  linarith
def combination {n : ℕ} (terms : List (ℕ × Quadratic n)) : Quadratic n :=
  fun i j => (terms.map fun t => (t.1 : ℤ) * t.2 i j).sum
theorem combination_cons {n : ℕ} (t : ℕ × Quadratic n)
    (terms : List (ℕ × Quadratic n)) :
    combination (t :: terms) = add (scale t.1 t.2) (combination terms) := by
  funext i j
  simp only [combination, List.map_cons, List.sum_cons, add, scale]
theorem eval_combination {n : ℕ} (terms : List (ℕ × Quadratic n)) (x : Fin n → ℝ) :
    eval (combination terms) x = (terms.map fun t => (t.1 : ℝ) * eval t.2 x).sum := by
  induction terms with
  | nil =>
    simp only [combination, List.map_nil, List.sum_nil, eval, Int.cast_zero,
      zero_mul, Finset.sum_const_zero]
  | cons t terms ih =>
    rw [combination_cons, eval_add, eval_scale, ih]
    simp only [List.map_cons, List.sum_cons]
theorem eval_combination_nonneg {n : ℕ} (terms : List (ℕ × Quadratic n))
    (x : Fin n → ℝ) (ht : ∀ t ∈ terms, 0 ≤ eval t.2 x) :
    0 ≤ eval (combination terms) x := by
  rw [eval_combination]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg t.1) (ht t ht')
abbrev ProductTerm (m : ℕ) := ℕ × Fin m × Fin m
abbrev SquareTerm (n : ℕ) := ℕ × Linear n
def products {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer (forms t.2.1) (forms t.2.2)))
def squares {n : ℕ} (terms : List (SquareTerm n)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer t.2 t.2))
def generators {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Quadratic n :=
  add (add (products forms pt) (squares st)) (scale d density)
theorem eval_products_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) : 0 ≤ eval (products forms terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_nonneg (hf u.2.1) (hf u.2.2)
theorem eval_squares_nonneg {n : ℕ} (terms : List (SquareTerm n))
    (x : Fin n → ℝ) : 0 ≤ eval (squares terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_self_nonneg _
theorem eval_generators_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) (hd : 0 ≤ eval density x) :
    0 ≤ eval (generators forms pt st d density) x := by
  rw [generators, eval_add, eval_add, eval_scale]
  exact add_nonneg (add_nonneg (eval_products_nonneg forms pt x hf)
    (eval_squares_nonneg st x)) (mul_nonneg (Nat.cast_nonneg d) hd)
def check {n m : ℕ} (lhs : Quadratic n) (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Bool :=
  decide (∀ i j : Fin n, i ≤ j →
    0 ≤ sub lhs (generators forms pt st d density) i j +
      sub lhs (generators forms pt st d density) j i)
theorem check_sound {n m : ℕ} (lhs : Quadratic n) (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ i, 0 ≤ evalLinear (forms i) x)
    (hd : 0 ≤ eval density x) (hc : check lhs forms pt st d density = true) :
    0 ≤ eval lhs x := by
  have hr : ∀ i j : Fin n, i ≤ j →
      0 ≤ sub lhs (generators forms pt st d density) i j +
        sub lhs (generators forms pt st d density) j i := of_decide_eq_true hc
  have hs := eval_nonneg_of_symmetric_coefficients
    (sub lhs (generators forms pt st d density)) x hx hr
  rw [eval_sub] at hs
  have hg := eval_generators_nonneg forms pt st d density x hf hd
  linarith
end W113Vega13.QuadraticCertificate

namespace W113Vega13.PackedMatrix
open scoped BigOperators
def pairs : List (Fin 13 × Fin 13) :=
  ((List.finRange 13).flatMap fun i => (List.finRange 13).map fun j => (i, j)).filter
    fun u => decide (u.1 ≤ u.2)
theorem pairs_length : pairs.length = 91 := by decide
def position (k : Fin 91) : Fin 13 × Fin 13 := pairs.get (k.cast pairs_length.symm)
theorem position_complete : ∀ i j : Fin 13, i ≤ j → ∃ k : Fin 91, position k = (i, j) := by
  intro i j hij
  have hmem : (i, j) ∈ pairs := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩, decide_eq_true hij⟩
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  obtain ⟨k, hk⟩ := List.get_of_mem hmem
  exact ⟨k.cast pairs_length, hk⟩
def coeffAt (q : (W113Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) : ℤ :=
  if i = j then q i i else q i j + q j i
def coeff (q : (W113Vega13.QuadraticCertificate.Quadratic 13)) (k : Fin 91) : ℤ := coeffAt q (position k).1 (position k).2
theorem coeffAt_add (q r : (W113Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.add q r) i j = coeffAt q i j + coeffAt r i j := by
  by_cases hij : i = j
  · simp only [coeffAt, if_pos hij, QuadraticCertificate.add]
  · simp only [coeffAt, if_neg hij, QuadraticCertificate.add]
    ring
theorem coeffAt_scale (a : ℕ) (q : (W113Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.scale a q) i j = (a : ℤ) * coeffAt q i j := by
  by_cases hij : i = j
  · simp only [coeffAt, if_pos hij, QuadraticCertificate.scale]
  · simp only [coeffAt, if_neg hij, QuadraticCertificate.scale, mul_add]
theorem coeffAt_combination (terms : List (ℕ × (W113Vega13.QuadraticCertificate.Quadratic 13))) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.combination terms) i j =
      (terms.map fun t => (t.1 : ℤ) * coeffAt t.2 i j).sum := by
  induction terms with
  | nil =>
    by_cases hij : i = j <;>
      simp only [coeffAt, QuadraticCertificate.combination, List.map_nil, List.sum_nil,
        add_zero, ite_self]
  | cons t ts ih =>
    rw [QuadraticCertificate.combination_cons, coeffAt_add, coeffAt_scale, ih]
    simp only [List.map_cons, List.sum_cons]
structure MatrixEntry where
  matrix : (W113Vega13.QuadraticCertificate.Quadratic 13)
  value : ℤ
def entry (e : MatrixEntry) : PackedRadix.Entry 91 := ⟨coeff e.matrix, e.value⟩
def asEntries (ts : List (ℕ × MatrixEntry)) : List (ℕ × PackedRadix.Entry 91) :=
  ts.map fun t => (t.1, entry t.2)
def asMatrices (ts : List (ℕ × MatrixEntry)) : List (ℕ × (W113Vega13.QuadraticCertificate.Quadratic 13)) :=
  ts.map fun t => (t.1, t.2.matrix)
theorem entry_coefficients (ts : List (ℕ × MatrixEntry)) (k : Fin 91) :
    PackedRadix.linearCombination (PackedRadix.entriesCoeff (asEntries ts)) k =
      coeff (QuadraticCertificate.combination (asMatrices ts)) k := by
  induction ts with
  | nil =>
    change 0 = coeffAt (QuadraticCertificate.combination []) (position k).1 (position k).2
    rw [coeffAt_combination]
    rfl
  | cons t ts ih =>
    change (t.1 : ℤ) * coeff t.2.matrix k +
        PackedRadix.linearCombination (PackedRadix.entriesCoeff (asEntries ts)) k =
      coeff (QuadraticCertificate.combination ((t.1, t.2.matrix) :: asMatrices ts)) k
    unfold coeff
    rw [QuadraticCertificate.combination_cons, coeffAt_add, coeffAt_scale, ih]
    rfl
def check (base guard bound : ℤ) (lhs rhs : List (ℕ × MatrixEntry)) : Bool :=
  PackedRadix.checkPacked base guard bound (asEntries lhs) (asEntries rhs)
theorem check_sound (base guard bound : ℤ) (lhs rhs : List (ℕ × MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct base bound (entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct base bound (entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : check base guard bound lhs rhs = true) :
    QuadraticCertificate.eval (QuadraticCertificate.combination (asMatrices rhs)) x ≤
      QuadraticCertificate.eval (QuadraticCertificate.combination (asMatrices lhs)) x := by
  have hl' (t) (ht : t ∈ asEntries lhs) : PackedRadix.Correct base bound t.2 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hl u hu
  have hr' (t) (ht : t ∈ asEntries rhs) : PackedRadix.Correct base bound t.2 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hr u hu
  have hp := PackedRadix.checkPacked_sound base guard bound (asEntries lhs) (asEntries rhs)
    hl' hr' hc
  let a := QuadraticCertificate.combination (asMatrices lhs)
  let b := QuadraticCertificate.combination (asMatrices rhs)
  have hcoeff (i j : Fin 13) (hij : i ≤ j) : 0 ≤
      QuadraticCertificate.sub a b i j + QuadraticCertificate.sub a b j i := by
    obtain ⟨k, hk⟩ := position_complete i j hij
    have h := hp k
    rw [entry_coefficients lhs k, entry_coefficients rhs k] at h
    change 0 ≤ coeffAt a (position k).1 (position k).2 -
      coeffAt b (position k).1 (position k).2 at h
    rw [hk] at h
    change 0 ≤ coeffAt a i j - coeffAt b i j at h
    change 0 ≤ (a i j - b i j) + (a j i - b j i)
    by_cases hdiag : i = j
    · subst j
      simp only [coeffAt, if_true] at h
      linarith
    · simp only [coeffAt, if_neg hdiag] at h
      linarith
  have he := QuadraticCertificate.eval_nonneg_of_symmetric_coefficients
    (QuadraticCertificate.sub a b) x hx hcoeff
  rw [QuadraticCertificate.eval_sub] at he
  exact sub_nonneg.mp he
end W113Vega13.PackedMatrix

namespace W113Vega13.QuadraticCertificate
open scoped BigOperators
structure Constraint (n : ℕ) where
  form : Linear n
  strict : Bool
abbrev Context (n : ℕ) := List (Constraint n)
def Holds {n : ℕ} (c : Constraint n) (x : Fin n → ℝ) : Prop :=
  if c.strict then 0 < evalLinear c.form x else 0 ≤ evalLinear c.form x
def Valid {n : ℕ} (ctx : Context n) (x : Fin n → ℝ) : Prop :=
  ∀ c ∈ ctx, Holds c x
theorem Holds.nonneg {n : ℕ} {c : Constraint n} {x : Fin n → ℝ}
    (h : Holds c x) : 0 ≤ evalLinear c.form x := by
  cases hc : c.strict
  · simpa only [Holds, hc, Bool.false_eq_true, if_false] using h
  · exact le_of_lt (by simpa only [Holds, hc, if_true] using h)
theorem Holds.pos {n : ℕ} {c : Constraint n} {x : Fin n → ℝ}
    (h : Holds c x) (hc : c.strict = true) : 0 < evalLinear c.form x := by
  simpa only [Holds, hc, if_true] using h
def negLinear {n : ℕ} (l : Linear n) : Linear n := fun i => -l i
theorem evalLinear_neg {n : ℕ} (l : Linear n) (x : Fin n → ℝ) :
    evalLinear (negLinear l) x = -evalLinear l x := by
  simp only [evalLinear, negLinear, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
def linearCombination {n : ℕ} (ts : List (ℕ × Constraint n)) : Linear n :=
  fun i => (ts.map fun t => (t.1 : ℤ) * t.2.form i).sum
theorem evalLinear_combination {n : ℕ} (ts : List (ℕ × Constraint n)) (x : Fin n → ℝ) :
    evalLinear (linearCombination ts) x =
      (ts.map fun t => (t.1 : ℝ) * evalLinear t.2.form x).sum := by
  induction ts with
  | nil => simp only [evalLinear, linearCombination, List.map_nil, List.sum_nil,
      Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    have hstep : evalLinear (linearCombination (t :: ts)) x =
        (t.1 : ℝ) * evalLinear t.2.form x + evalLinear (linearCombination ts) x := by
      simp only [evalLinear, linearCombination, List.map_cons, List.sum_cons,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc,
        Finset.sum_add_distrib, Finset.mul_sum]
    rw [hstep, ih]
    simp only [List.map_cons, List.sum_cons]
theorem term_values_nonneg {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (x : Fin n → ℝ) (hc : Valid ctx x) :
    ∀ a ∈ (weights.zip ctx).map (fun t => (t.1 : ℝ) * evalLinear t.2.form x), 0 ≤ a := by
  intro a ha
  obtain ⟨⟨k, c⟩, hkc, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg k) (hc c (List.of_mem_zip hkc).2).nonneg
def checkImplication {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (target : Linear n) : Bool :=
  decide (∀ i, 0 ≤ target i - linearCombination (weights.zip ctx) i)
theorem checkImplication_sound {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (target : Linear n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : Valid ctx x) (hcheck : checkImplication ctx weights target = true) :
    0 ≤ evalLinear target x := by
  have hcoef : ∀ i, 0 ≤ target i - linearCombination (weights.zip ctx) i :=
    of_decide_eq_true hcheck
  have hl : evalLinear (linearCombination (weights.zip ctx)) x ≤ evalLinear target x := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (sub_nonneg.mp (hcoef i))) (hx i)
  have hn : 0 ≤ evalLinear (linearCombination (weights.zip ctx)) x := by
    rw [evalLinear_combination]
    exact List.sum_nonneg (term_values_nonneg ctx weights x hc)
  exact le_trans hn hl
def checkClosure {n : ℕ} (ctx : Context n) (weights : List ℕ) : Bool :=
  decide (∀ i, linearCombination (weights.zip ctx) i ≤ 0) &&
    (weights.zip ctx).any (fun t => decide (0 < t.1) && t.2.strict)
theorem checkClosure_sound {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : Valid ctx x)
    (hcheck : checkClosure ctx weights = true) : False := by
  obtain ⟨hcoef', hpos'⟩ := Bool.and_eq_true_iff.mp hcheck
  have hcoef : ∀ i, linearCombination (weights.zip ctx) i ≤ 0 :=
    of_decide_eq_true hcoef'
  obtain ⟨⟨k, c⟩, hkc, hstrict⟩ := List.any_eq_true.mp hpos'
  obtain ⟨hk', hs⟩ := Bool.and_eq_true_iff.mp hstrict
  have hk : 0 < k := of_decide_eq_true hk'
  have hcv := hc c (List.of_mem_zip hkc).2
  have hn : evalLinear (linearCombination (weights.zip ctx)) x ≤ 0 := by
    unfold evalLinear
    exact Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (hcoef i)) (hx i)
  have hterm : 0 < (k : ℝ) * evalLinear c.form x :=
    mul_pos (Nat.cast_pos.mpr hk) (hcv.pos hs)
  have hm : (k : ℝ) * evalLinear c.form x ∈
      (weights.zip ctx).map (fun t => (t.1 : ℝ) * evalLinear t.2.form x) :=
    List.mem_map.mpr ⟨(k, c), hkc, rfl⟩
  have hle := List.single_le_sum (term_values_nonneg ctx weights x hc) _ hm
  rw [evalLinear_combination] at hn
  exact (not_lt_of_ge hn) (lt_of_lt_of_le hterm hle)
inductive CaseTree (n : ℕ) (Payload : Type*) where
  | leaf (payload : Payload)
  | closed (weights : List ℕ)
  | split (form : Linear n) (nonnegative negative : CaseTree n Payload)
def checkTree {n : ℕ} {Payload : Type*}
    (leafCheck : Context n → Payload → Bool) (ctx : Context n) : CaseTree n Payload → Bool
  | .leaf payload => leafCheck ctx payload
  | .closed weights => checkClosure ctx weights
  | .split l yes no =>
      checkTree leafCheck (ctx ++ [⟨l, false⟩]) yes &&
      checkTree leafCheck (ctx ++ [⟨negLinear l, true⟩]) no
theorem checkTree_sound {n : ℕ} {Payload : Type*}
    (leafCheck : Context n → Payload → Bool) (goal : (Fin n → ℝ) → Prop)
    (leafSound : ∀ ctx payload x, (∀ i, 0 ≤ x i) → Valid ctx x →
      leafCheck ctx payload = true → goal x)
    (tree : CaseTree n Payload) (ctx : Context n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : Valid ctx x) (hcheck : checkTree leafCheck ctx tree = true) :
    goal x := by
  induction tree generalizing ctx with
  | leaf p => exact leafSound ctx p x hx hc hcheck
  | closed weights => exact False.elim (checkClosure_sound ctx weights x hx hc hcheck)
  | split l yes no ihY ihN =>
    obtain ⟨hY, hN⟩ := Bool.and_eq_true_iff.mp hcheck
    by_cases hl : 0 ≤ evalLinear l x
    · apply ihY (ctx ++ [⟨l, false⟩]) _ hY
      intro c hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hc c h
      · have heq := List.mem_singleton.mp h
        subst c
        simpa only [Holds, Bool.false_eq_true, if_false] using hl
    · apply ihN (ctx ++ [⟨negLinear l, true⟩]) _ hN
      intro c hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hc c h
      · have heq := List.mem_singleton.mp h
        subst c
        have hneg : 0 < -evalLinear l x := neg_pos.mpr (lt_of_not_ge hl)
        simpa only [Holds, if_true, evalLinear_neg] using hneg
end W113Vega13.QuadraticCertificate

namespace W113Vega13.PackedLeaf
open scoped BigOperators
theorem exists_nonnegative_of_nat_mixture {α : Type*} (ts : List (ℕ × α)) (r : α → ℝ)
    (hp : ∃ t ∈ ts, 0 < t.1)
    (hm : 0 ≤ (ts.map fun t => (t.1 : ℝ) * r t.2).sum) :
    ∃ t ∈ ts, 0 < t.1 ∧ 0 ≤ r t.2 := by
  by_contra h
  have hn (t : ℕ × α) (ht : t ∈ ts) (hp' : 0 < t.1) : r t.2 < 0 :=
    lt_of_not_ge fun hr => h ⟨t, ht, hp', hr⟩
  have hall (t : ℕ × α) (ht : t ∈ ts) : (t.1 : ℝ) * r t.2 ≤ 0 := by
    by_cases hz : t.1 = 0
    · simp only [hz, Nat.cast_zero, zero_mul, le_refl]
    · exact le_of_lt (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
        (hn t ht (Nat.pos_of_ne_zero hz)))
  obtain ⟨t, ht, hp'⟩ := hp
  have hs := List.sum_lt_sum (fun u : ℕ × α => (u.1 : ℝ) * r u.2)
    (fun _ : ℕ × α => (0 : ℝ)) hall
    ⟨t, ht, mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hp') (hn t ht hp')⟩
  have hz : (ts.map (fun _ : ℕ × α => (0 : ℝ))).sum = 0 := by simp
  rw [hz] at hs
  exact (not_lt_of_ge hm) hs
theorem packed_endpoint_leaf_sound (goal : Prop) (base guard bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct base bound (PackedMatrix.entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct base bound (PackedMatrix.entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : PackedMatrix.check base guard bound lhs rhs = true)
    (hp : ∃ t ∈ lhs, 0 < t.1)
    (hgenerators : ∀ t ∈ rhs, 0 ≤ QuadraticCertificate.eval t.2.matrix x)
    (hendpoint : ∀ t ∈ lhs, 0 < t.1 → 0 ≤ QuadraticCertificate.eval t.2.matrix x → goal) :
    goal := by
  have hcmp := PackedMatrix.check_sound base guard bound lhs rhs hl hr x hx hc
  have hnon : 0 ≤ QuadraticCertificate.eval
      (QuadraticCertificate.combination (PackedMatrix.asMatrices rhs)) x := by
    apply QuadraticCertificate.eval_combination_nonneg
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hgenerators u hu
  have hmix := le_trans hnon hcmp
  rw [QuadraticCertificate.eval_combination] at hmix
  have hm : 0 ≤ (lhs.map fun t => (t.1 : ℝ) * QuadraticCertificate.eval t.2.matrix x).sum := by
    simpa only [PackedMatrix.asMatrices, List.map_map, Function.comp_def] using hmix
  obtain ⟨t, ht, hp', hval⟩ :=
    exists_nonnegative_of_nat_mixture lhs (fun e => QuadraticCertificate.eval e.matrix x) hp hm
  exact hendpoint t ht hp' hval
def scaledLinear {n : ℕ} (d : ℕ) (l : QuadraticCertificate.Linear n) :
    QuadraticCertificate.Linear n := fun i => (d : ℤ) * l i
theorem eval_scaledLinear {n : ℕ} (d : ℕ) (l : QuadraticCertificate.Linear n)
    (x : Fin n → ℝ) :
    QuadraticCertificate.evalLinear (scaledLinear d l) x =
      (d : ℝ) * QuadraticCertificate.evalLinear l x := by
  simp only [QuadraticCertificate.evalLinear, scaledLinear, Int.cast_mul,
    Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem check_scaled_implication_sound {n : ℕ} (ctx : QuadraticCertificate.Context n)
    (weights : List ℕ) (d : ℕ) (target : QuadraticCertificate.Linear n)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : QuadraticCertificate.Valid ctx x)
    (hd : 0 < d)
    (hcheck : QuadraticCertificate.checkImplication ctx weights (scaledLinear d target) = true) :
    0 ≤ QuadraticCertificate.evalLinear target x := by
  have hs := QuadraticCertificate.checkImplication_sound ctx weights (scaledLinear d target)
    x hx hc hcheck
  rw [eval_scaledLinear] at hs
  exact nonneg_of_mul_nonneg_right hs (Nat.cast_pos.mpr hd)
end W113Vega13.PackedLeaf

namespace W113Vega13.AffineCapacity
open scoped BigOperators
open QuadraticCertificate
structure Implication (m : ℕ) where
  denominator : ℕ
  terms : List (ℕ × Fin m)
def premises {m n : ℕ} (forms : Fin m → Linear n) (c : Implication m) : Context n :=
  c.terms.map fun u => ⟨forms u.2, false⟩
def checkRow {n m : ℕ} (forms : Fin m → Linear n) (target : Linear n)
    (c : Implication m) : Bool :=
  decide (0 < c.denominator) &&
    checkImplication (premises forms c) (c.terms.map Prod.fst)
      (PackedLeaf.scaledLinear c.denominator target)
theorem checkRow_sound {n m : ℕ} (forms : Fin m → Linear n) (target : Linear n)
    (c : Implication m) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hcheck : checkRow forms target c = true) :
    0 ≤ evalLinear target x := by
  obtain ⟨hd, hrow⟩ := Bool.and_eq_true_iff.mp hcheck
  apply PackedLeaf.check_scaled_implication_sound (premises forms c) (c.terms.map Prod.fst)
    c.denominator target x hx _ (of_decide_eq_true hd) hrow
  intro z hz
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
  exact hf u.2
def basis {n : ℕ} (D : ℕ) (i : Fin n) : Linear n := fun j =>
  if j = i then (D : ℤ) else 0
def upperRow {n : ℕ} (A : Quadratic n) (D : ℕ) (i : Fin n) : Linear n := fun j =>
  basis D i j - A i j
theorem eval_basis {n : ℕ} (D : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    evalLinear (basis D i) x = (D : ℝ) * x i := by
  unfold evalLinear basis
  simp only [apply_ite, Int.cast_natCast, Int.cast_zero, ite_mul, zero_mul]
  simp
theorem eval_upperRow {n : ℕ} (A : Quadratic n) (D : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    evalLinear (upperRow A D i) x = (D : ℝ) * x i - AffineSelectors.line A x i := by
  rw [← eval_basis]
  simp only [evalLinear, upperRow, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
    AffineSelectors.line]
def checkPolicy {n m : ℕ} (forms : Fin m → Linear n) (D : ℕ) (A : Quadratic n)
    (lower upper : Fin n → Implication m) : Bool :=
  decide (0 < D) && (decide (∀ j, 2 * (∑ i, A i j) = (D : ℤ)) &&
    decide (∀ i, checkRow forms (A i) (lower i) = true ∧
      checkRow forms (upperRow A D i) (upper i) = true))
theorem checkPolicy_sound {n m : ℕ} (forms : Fin m → Linear n) (D : ℕ) (A : Quadratic n)
    (lower upper : Fin n → Implication m) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (forms j) x)
    (hcheck : checkPolicy forms D A lower upper = true) :
    0 < D ∧ (∀ j, 2 * (∑ i, A i j) = (D : ℤ)) ∧
      ∀ i, 0 ≤ AffineSelectors.line A x i ∧ AffineSelectors.line A x i ≤ (D : ℝ) * x i := by
  obtain ⟨hd, rest⟩ := Bool.and_eq_true_iff.mp hcheck
  obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp rest
  refine ⟨of_decide_eq_true hd, of_decide_eq_true hc, ?_⟩
  intro i
  obtain ⟨hl, hu⟩ := (of_decide_eq_true hr) i
  have hlo := checkRow_sound forms (A i) (lower i) x hx hf hl
  have hup := checkRow_sound forms (upperRow A D i) (upper i) x hx hf hu
  rw [eval_upperRow] at hup
  exact ⟨hlo, sub_nonneg.mp hup⟩
end W113Vega13.AffineCapacity

namespace W113Vega13.AffineCodec
open QuadraticCertificate AffineCapacity
abbrev Reader := StateT (List ℕ) Option
def reject {α : Type} : Reader α := fun _ => none
def readU : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | b :: bs =>
    if b < 128 then some (b, bs)
    else if b < 256 then do
      let (tailValue, rest) ← readU bs
      return (b - 128 + 128 * tailValue, rest)
    else none
def unzigzag (n : ℕ) : ℤ :=
  if n % 2 = 0 then (n / 2 : ℕ) else -((n / 2 + 1 : ℕ) : ℤ)
def readZ : Reader ℤ := do return unzigzag (← readU)
def repeatRead {α : Type} (r : Reader α) : ℕ → Reader (List α)
  | 0 => pure []
  | n + 1 => do
      let a ← r
      return a :: (← repeatRead r n)
def readVector : Reader (Linear 13) := do
  let mask ← readU
  if mask ≥ 8192 then return ← reject
  let coeffs ← (List.finRange 13).mapM fun i =>
    if mask.testBit i.val then readZ else pure 0
  return fun i => coeffs.getD i.val 0
def readTerm (m : ℕ) : Reader (ℕ × Fin m) := do
  let i ← readU
  let q ← readU
  if hi : i < m then
    if 0 < q then return (q, ⟨i, hi⟩) else reject
  else reject
def readImplication (m : ℕ) : Reader (Implication m) := do
  let code ← readU
  let d ← if code % 2 = 1 then readU else pure 1
  if d = 0 then return ← reject
  let ts ← repeatRead (readTerm m) (code / 2)
  return ⟨d, ts⟩
def numerator {m : ℕ} (forms : Fin m → Linear 13) (c : Implication m) : Linear 13 :=
  fun i => (c.terms.map fun t => (t.1 : ℤ) * forms t.2 i).sum
structure Row (m : ℕ) where
  coefficients : Linear 13
  lower : Implication m
  upper : Implication m
def emptyRow (m : ℕ) : Row m := ⟨fun _ => 0, ⟨1, []⟩, ⟨1, []⟩⟩
def diagonalProof {m : ℕ} (i : Fin m) (k : ℕ) : Implication m :=
  ⟨1, if k = 0 then [] else [(k, i)]⟩
def diagonalRow (m D : ℕ) (i : Fin 13) (z : ℕ) : Reader (Row m) := do
  if hi : i.val < m then
    if z ≤ D then
      return ⟨basis z i, diagonalProof ⟨i.val, hi⟩ z, diagonalProof ⟨i.val, hi⟩ (D-z)⟩
    else reject
  else reject
def readRow {m : ℕ} (forms : Fin m → Linear 13) (D : ℕ) (i : Fin 13) : Reader (Row m) := do
  match ← readU with
  | 0 => diagonalRow m D i 0
  | 1 => diagonalRow m D i D
  | 2 => diagonalRow m D i (← readU)
  | 3 =>
      let low ← readImplication m
      let up ← readImplication m
      let lo := numerator forms low
      let hi := numerator forms up
      let row : Linear 13 := fun j => lo j / (low.denominator : ℤ)
      if (∀ j, lo j % (low.denominator : ℤ) = 0) ∧
          (∀ j, hi j = (up.denominator : ℤ) * (basis D i j - row j)) then
        return ⟨row, low, up⟩
      else reject
  | _ => reject
structure Policy (m : ℕ) where
  denominator : ℕ
  weight : ℕ
  matrix : Quadratic 13
  lower : Fin 13 → Implication m
  upper : Fin 13 → Implication m
def readPolicy {m : ℕ} (forms : Fin m → Linear 13) : Reader (Policy m) := do
  let D ← readU
  let a ← readU
  if D = 0 ∨ a = 0 then return ← reject
  let rows ← (List.finRange 13).mapM (readRow forms D)
  let row := fun (i : Fin 13) => rows.getD i.val (emptyRow m)
  return ⟨D, a, fun i => (row i).coefficients, fun i => (row i).lower, fun i => (row i).upper⟩
def checkDecoded {m : ℕ} (forms : Fin m → Linear 13) (p : Policy m) : Bool :=
  decide (0 < p.weight) && checkPolicy forms p.denominator p.matrix p.lower p.upper
theorem checkDecoded_sound {m : ℕ} (forms : Fin m → Linear 13) (p : Policy m)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (forms j) x)
    (h : checkDecoded forms p = true) :
    0 < p.weight ∧ 0 < p.denominator ∧ (∀ j, 2 * (∑ i, p.matrix i j) = (p.denominator : ℤ)) ∧
      ∀ i, 0 ≤ AffineSelectors.line p.matrix x i ∧
        AffineSelectors.line p.matrix x i ≤ (p.denominator : ℝ) * x i := by
  obtain ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true ha, checkPolicy_sound forms p.denominator p.matrix p.lower p.upper x hx hf hc⟩
example : readU [194, 243, 93, 11] = some (1538498, [11]) := by decide
example : readU [255] = none := by decide
example : readU [283] = none := by decide
example : readZ [3, 17] = some (-2, [17]) := by decide
example : ((readVector [5, 4, 5, 99]).map fun p => (p.1 0, p.1 1, p.1 2, p.2)) =
    some (2, 0, -3, [99]) := by decide
example : (readImplication 3 [3, 0, 0, 2]).isNone := by decide
example : (readImplication 3 [2, 3, 1]).isNone := by decide
example : (readImplication 3 [2, 0, 0]).isNone := by decide
end W113Vega13.AffineCodec

namespace W113Vega13.AffineClosure
open scoped BigOperators
open QuadraticCertificate AffineCapacity
inductive Kind where
  | negativeTotal
  | strictPositiveZero
  deriving DecidableEq
def total {n : ℕ} : Constraint n := ⟨fun _ => 1, true⟩
theorem total_holds {n : ℕ} (x : Fin n → ℝ) (hs : (∑ i, x i) = 1) :
    Holds total x := by
  simp only [Holds, total, if_true, evalLinear, Int.cast_one, one_mul, hs, zero_lt_one]
def withTotal {n : ℕ} (ctx : Context n) : Context n := total :: ctx
def cited {n : ℕ} (ctx : Context n) (c : Implication (withTotal ctx).length) :
    List (ℕ × Constraint n) :=
  c.terms.map fun t => (t.1, (withTotal ctx).get t.2)
def uses {n : ℕ} (ctx : Context n) (kind : Kind) (c : Implication (withTotal ctx).length) :
    List (ℕ × Constraint n) :=
  match kind with
  | .negativeTotal => (c.denominator, total) :: cited ctx c
  | .strictPositiveZero => cited ctx c
def check {n : ℕ} (ctx : Context n) (kind : Kind) (c : Implication (withTotal ctx).length) : Bool :=
  let u := uses ctx kind c
  decide (0 < c.denominator) && QuadraticCertificate.checkClosure (u.map Prod.snd) (u.map Prod.fst)
theorem checkClosure_sound {n : ℕ} (ctx : Context n) (kind : Kind)
    (c : Implication (withTotal ctx).length) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) = 1) (hctx : Valid ctx x)
    (hcheck : check ctx kind c = true) : False := by
  obtain ⟨_, hclose⟩ := Bool.and_eq_true_iff.mp hcheck
  have hT := total_holds x hs
  have hwith : Valid (withTotal ctx) x := by
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a; exact hT
    · exact hctx a h
  have hcit (t) (ht : t ∈ cited ctx c) : Holds t.2 x := by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact hwith _ (List.get_mem ..)
  have hu (t) (ht : t ∈ uses ctx kind c) : Holds t.2 x := by
    cases kind with
    | negativeTotal =>
      rcases List.mem_cons.mp ht with h | h
      · subst t; exact hT
      · exact hcit t h
    | strictPositiveZero => exact hcit t ht
  apply QuadraticCertificate.checkClosure_sound _ _ x hx _ hclose
  intro a ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  exact hu t ht
def readClosure {n : ℕ} (ctx : Context n) :
    AffineCodec.Reader (Kind × Implication (withTotal ctx).length) := do
  match ← AffineCodec.readU with
  | 0 => return (.negativeTotal, ← AffineCodec.readImplication _)
  | 1 => return (.strictPositiveZero, ← AffineCodec.readImplication _)
  | _ => AffineCodec.reject
def same {n : ℕ} (a b : Linear n) : Bool := decide (∀ i, a i = b i)
def strengthen {n : ℕ} (a b : Constraint n) : Constraint n :=
  ⟨a.form, a.strict || b.strict⟩
theorem strengthen_holds {n : ℕ} (a b : Constraint n) (x : Fin n → ℝ)
    (eqf : ∀ i, a.form i = b.form i) (ha : Holds a x) (hb : Holds b x) :
    Holds (strengthen a b) x := by
  have he := funext eqf
  unfold Holds at *
  rw [← he] at hb
  cases e1 : a.strict <;> cases e2 : b.strict <;> simp_all only [strengthen,
    Bool.false_or, Bool.true_or, Bool.false_eq_true, if_false, if_true]
def mergeForm {n : ℕ} (d : Constraint n) : Context n → Context n
  | [] => [d]
  | c :: cs => if same c.form d.form then strengthen c d :: cs else c :: mergeForm d cs
theorem merge_valid {n : ℕ} (d : Constraint n) (x : Fin n → ℝ) (hd : Holds d x) :
    ∀ ctx, Valid ctx x → Valid (mergeForm d ctx) x := by
  intro ctx
  induction ctx with
  | nil =>
    intro hc a ha
    have he := List.mem_singleton.mp ha
    subst a; exact hd
  | cons c cs ih =>
    intro hc a ha
    have hhead := hc c (List.mem_cons_self ..)
    have htail : Valid cs x := fun z hz => hc z (List.mem_cons_of_mem _ hz)
    rw [mergeForm] at ha
    split_ifs at ha with h
    · rcases List.mem_cons.mp ha with he | ht
      · subst a; exact strengthen_holds c d x (of_decide_eq_true h) hhead hd
      · exact htail _ ht
    · rcases List.mem_cons.mp ha with he | ht
      · subst a; exact hhead
      · exact ih htail a ht
def pushAfter {n : ℕ} (baseCount : ℕ) (ctx : Context n) (d : Constraint n) : Context n :=
  ctx.take baseCount ++ mergeForm d (ctx.drop baseCount)
theorem push_valid {n : ℕ} (baseCount : ℕ) (ctx : Context n) (d : Constraint n)
    (x : Fin n → ℝ) (hc : Valid ctx x) (hd : Holds d x) :
    Valid (pushAfter baseCount ctx d) x := by
  intro z hz
  rcases List.mem_append.mp hz with hp | hm
  · exact hc z (List.mem_of_mem_take hp)
  · exact merge_valid d x hd _ (fun a ha => hc a (List.mem_of_mem_drop ha)) z hm
def positive {n : ℕ} (ctx : Context n) (l : Linear n) := pushAfter 38 ctx ⟨l, false⟩
def negative {n : ℕ} (ctx : Context n) (l : Linear n) := pushAfter 38 ctx ⟨negLinear l, true⟩
theorem wireSplit {n : ℕ} (ctx : Context n) (l : Linear n) (x : Fin n → ℝ)
    (hc : Valid ctx x) : Valid (positive ctx l) x ∨ Valid (negative ctx l) x := by
  by_cases h : 0 ≤ evalLinear l x
  · left
    apply push_valid 38 ctx _ x hc
    exact h
  · right
    apply push_valid 38 ctx _ x hc
    simpa only [Holds, if_true, evalLinear_neg] using neg_pos.mpr (lt_of_not_ge h)
example : (readClosure ([] : Context 1) [2]).isNone := by decide
end W113Vega13.AffineClosure

namespace W113Vega13.FlatCases
open QuadraticCertificate
open scoped BigOperators
def masks : Fin 13 → ℕ := ![300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392]
def base : Fin 38 → Linear 13 := ![![1,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,0,0,0,0,1],![2,2,-3,-3,2,-3,2,2,-3,2,2,2,2],![2,2,2,-3,-3,-3,2,2,-3,2,2,2,2],![-3,-3,2,2,2,2,-3,2,2,-3,2,2,2],![-3,2,2,2,-3,2,-3,2,2,-3,2,2,2],![-3,-3,2,2,2,2,2,-3,2,2,-3,2,2],![2,-3,-3,2,2,2,2,-3,2,2,-3,2,2],![2,2,-3,-3,2,2,2,-3,2,2,-3,2,2],![-3,2,2,2,-3,2,-3,2,2,2,2,-3,2],![2,2,2,-3,-3,2,2,2,-3,2,2,-3,2],![2,2,2,2,-3,2,-3,2,-3,2,2,-3,2],![2,-3,-3,2,2,2,2,2,2,2,-3,-3,2],![-3,-3,2,2,2,2,-3,2,2,2,-3,-3,2],![2,2,-3,-3,2,2,2,2,-3,2,-3,-3,2],![2,2,2,2,2,2,-3,2,-3,2,-3,-3,2],![2,2,2,-3,-3,-3,2,2,2,2,2,2,-3],![2,-3,-3,2,2,2,2,-3,2,2,2,2,-3],![2,2,-3,-3,2,-3,2,-3,2,2,2,2,-3],![-3,2,2,2,-3,2,2,2,2,-3,2,2,-3],![2,2,2,2,-3,-3,2,2,2,-3,2,2,-3],![-3,-3,2,2,2,2,2,-3,2,-3,2,2,-3],![2,2,2,2,2,-3,2,-3,2,-3,2,2,-3],![0,0,0,0,0,1,-1,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,-1,0,0,0,0],![0,0,0,0,0,0,0,0,1,-1,0,0,0],![-1,-1,-1,-1,-1,1,1,1,1,1,1,1,1]]
def strict : Fin 38 → Bool := ![false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false]
def low : Fin 5 → Linear 13 := ![![-39,-39,11,11,11,11,11,11,11,11,11,11,11],![-39,11,11,11,-39,11,11,11,11,11,11,11,11],![11,-39,-39,11,11,11,11,11,11,11,11,11,11],![11,11,-39,-39,11,11,11,11,11,11,11,11,11],![11,11,11,-39,-39,11,11,11,11,11,11,11,11]]
def high : Fin 5 → Linear 13 := ![![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1],![-1,1,1,1,-1,1,-1,1,1,-1,1,-1,-1],![1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1],![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,-1],![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]]
def graph (i j : Fin 13) : Prop := (masks i).testBit j.val = true
instance : DecidableRel graph := fun _ _ => inferInstanceAs (Decidable (_ = true))
def goal (x : Fin 13 → ℝ) : Prop :=
  ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
    25 * AffineSelectors.energy graph s ≤ 1
def bit (cell : ℕ) (i : Fin 5) := cell.testBit (4-i.val)
def region (b : Bool) (i : Fin 5) := if b then high i else low i
def roots (cell : ℕ) (strong : Bool) : Context 13 :=
  ((List.finRange 38).map (fun i => ⟨base i,strict i⟩) ++
    (List.finRange 5).map (fun i => ⟨region (bit cell i) i,false⟩)) ++
    (if strong then ((List.finRange 5).filter (bit cell)).map
      (fun i => ⟨negLinear (low i),false⟩) else [])
def form (ctx : Context 13) (i : Fin ctx.length) : Linear 13 := (ctx.get i).form
theorem form_nonneg {ctx : Context 13} (x : Fin 13 → ℝ) (hc : Valid ctx x)
    (i : Fin ctx.length) : 0 ≤ evalLinear (form ctx i) x := (hc _ (List.get_mem ..)).nonneg
end W113Vega13.FlatCases

namespace W113Vega13
open scoped BigOperators
theorem fill_one_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (F : Finset V) (v : V) (hvF : v ∉ F) (m : ℝ)
    (hF_le : (∑ x ∈ F, w x) ≤ m)
    (hFv_ge : m ≤ (∑ x ∈ F, w x) + w v) :
    ∃ s : V → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = m ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        (∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
        2 * (m - ∑ x ∈ F, w x) * (∑ x ∈ F, if R x v then w x else 0) := by
  let r : ℝ := m - ∑ x ∈ F, w x
  have hr0 : 0 ≤ r := sub_nonneg.mpr hF_le
  have hr_le : r ≤ w v := by dsimp only [r]; linarith
  let s : V → ℝ := fun z => if z ∈ F then w z else if z = v then r else 0
  refine ⟨s, ?_, ?_, ?_⟩
  · intro z
    dsimp only [s]
    split_ifs
    · exact ⟨hw0 z, le_refl _⟩
    · subst z; exact ⟨hr0, hr_le⟩
    · exact ⟨le_refl 0, hw0 z⟩
  · have hsupp : ∑ z, s z = ∑ z ∈ insert v F, s z := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      simp only [Finset.mem_insert, not_or] at hz
      simp only [s, if_neg hz.2, if_neg hz.1]
    rw [hsupp, Finset.sum_insert hvF]
    have hsv : s v = r := by simp only [s, if_neg hvF, ite_true]
    have hsF : ∑ z ∈ F, s z = ∑ z ∈ F, w z :=
      Finset.sum_congr rfl fun z hz => by simp only [s, if_pos hz]
    rw [hsv, hsF]
    dsimp only [r]
    ring
  · have hsupp_xy : (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ∑ x ∈ insert v F, ∑ y ∈ insert v F, if R x y then s x * s y else 0 := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro x hx
        have hx' : x ≠ v ∧ x ∉ F := by
          simpa [Finset.mem_sdiff, Finset.mem_insert, not_or] using hx
        refine Finset.sum_eq_zero fun y _ => by
          simp only [s, if_neg hx'.2, if_neg hx'.1, zero_mul, ite_self]
      · intro x _
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        simp only [Finset.mem_insert, not_or] at hy
        simp only [s, if_neg hy.2, if_neg hy.1, mul_zero, ite_self]
    rw [hsupp_xy, Finset.sum_insert hvF]
    simp_rw [Finset.sum_insert hvF]
    rw [Finset.sum_add_distrib, if_neg (hirrefl v), zero_add]
    have hFF : (∑ x ∈ F, ∑ y ∈ F, if R x y then s x * s y else 0) =
        ∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0 :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
        simp only [s, if_pos hx, if_pos hy]
    have hFv : (∑ x ∈ F, if R x v then s x * s v else 0) =
        r * (∑ x ∈ F, if R x v then w x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [s, if_pos hx, if_neg hvF, ite_true]
      split_ifs <;> ring
    have hvF' : (∑ x ∈ F, if R v x then s v * s x else 0) =
        r * (∑ x ∈ F, if R x v then w x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hsymm v x, s, if_pos hx, if_neg hvF, ite_true]
      split_ifs <;> ring
    rw [hFF, hFv, hvF']
    dsimp only [r]
    ring
theorem sparse_half_of_full_set_and_one_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (F : Finset V) (v : V) (hvF : v ∉ F)
    (hF_le : (∑ x ∈ F, w x) ≤ 1 / 2)
    (hFv_ge : 1 / 2 ≤ (∑ x ∈ F, w x) + w v)
    (hcost : 25 * ((∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
      2 * (1 / 2 - ∑ x ∈ F, w x) * (∑ x ∈ F, if R x v then w x else 0)) ≤ 1) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s, hs0, hsm, hsQ⟩ :=
    fill_one_vertex R hsymm hirrefl w hw0 F v hvF (1 / 2) hF_le hFv_ge
  refine ⟨s, hs0, hsm, ?_⟩
  rw [hsQ]
  exact hcost
theorem sparse_half_of_homogeneous_certificate
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z) (hwsum : (∑ z, w z) = 1)
    (F : Finset V) (v : V) (hvF : v ∉ F)
    (hA : 0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F, w x))
    (hB : 0 ≤ 2 * ((∑ x ∈ F, w x) + w v) - (∑ z, w z))
    (hP : 0 ≤ (∑ z, w z) ^ 2 -
      25 * ((∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
        2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
          (∑ x ∈ F, if R x v then w x else 0))) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  refine sparse_half_of_full_set_and_one_vertex R hsymm hirrefl w hw0 F v hvF ?_ ?_ ?_
  · rw [hwsum] at hA
    linarith
  · rw [hwsum] at hB
    linarith
  · simpa only [hwsum, one_pow] using (sub_nonneg.mp hP)
end W113Vega13
namespace W113Vega13
open scoped BigOperators
abbrev Vertex := Fin 5 ⊕ Fin 8
abbrev p (i : Fin 5) : Vertex := Sum.inl i
abbrev t (i : Fin 8) : Vertex := Sum.inr i
def Adj (x y : Vertex) : Prop :=
  match x, y with
  | Sum.inl p, Sum.inl q =>
      2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
instance instDecidableAdj : DecidableRel Adj := fun x y => by
  cases x <;> cases y <;> unfold Adj <;> infer_instance
theorem adj_symm (x y : Vertex) : Adj x y ↔ Adj y x := by
  revert x y
  decide
theorem adj_irrefl (x : Vertex) : ¬ Adj x x := by
  revert x
  decide
def independentSet (k : Fin 21) : Finset Vertex :=
  match k.val with
  | 0 => {p 2, p 3, t 0, t 3}
  | 1 => {p 3, p 4, t 0, t 3}
  | 2 => {p 0, p 1, t 1, t 4}
  | 3 => {p 0, p 4, t 1, t 4}
  | 4 => {p 0, p 1, t 2, t 5}
  | 5 => {p 1, p 2, t 2, t 5}
  | 6 => {p 2, p 3, t 2, t 5}
  | 7 => {p 0, p 4, t 1, t 6}
  | 8 => {p 3, p 4, t 3, t 6}
  | 9 => {p 4, t 1, t 3, t 6}
  | 10 => {p 1, p 2, t 5, t 6}
  | 11 => {p 0, p 1, t 1, t 5, t 6}
  | 12 => {p 2, p 3, t 3, t 5, t 6}
  | 13 => {t 1, t 3, t 5, t 6}
  | 14 => {p 3, p 4, t 0, t 7}
  | 15 => {p 1, p 2, t 2, t 7}
  | 16 => {p 2, p 3, t 0, t 2, t 7}
  | 17 => {p 0, p 4, t 4, t 7}
  | 18 => {p 4, t 0, t 4, t 7}
  | 19 => {p 0, p 1, t 2, t 4, t 7}
  | _ => {t 0, t 2, t 4, t 7}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem independentSet_independent (k : Fin 21) :
    ∀ x ∈ independentSet k, ∀ y ∈ independentSet k, ¬ Adj x y := by
  revert k
  decide
theorem independent_form_pos (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hI : ∀ I : Finset Vertex,
      (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5)
    (k : Fin 21) :
    0 < 2 * (∑ z, w z) - 5 * (∑ z ∈ independentSet k, w z) := by
  have hk := hI (independentSet k) (independentSet_independent k)
  rw [hwsum]
  linarith
theorem independent_form_nonneg (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hI : ∀ I : Finset Vertex,
      (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5)
    (k : Fin 21) :
    0 ≤ 2 * (∑ z, w z) - 5 * (∑ z ∈ independentSet k, w z) :=
  le_of_lt (independent_form_pos w hwsum hI k)
theorem pentagon_light_nonneg (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hP : (∑ i : Fin 5, w (p i)) ≤ 1 / 2) :
    0 ≤ (∑ z, w z) - 2 * (∑ i : Fin 5, w (p i)) := by
  rw [hwsum]
  linarith
theorem sum_weights (w : Vertex → ℝ) :
    (∑ z, w z) =
      w (p 0) + w (p 1) + w (p 2) + w (p 3) + w (p 4) +
      w (t 0) + w (t 1) + w (t 2) + w (t 3) + w (t 4) +
      w (t 5) + w (t 6) + w (t 7) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ]
  ring
end W113Vega13
namespace W113Vega13
open scoped BigOperators
theorem crown_quadratic_identity
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (f g h : V → ℝ)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (a : ℝ) :
    (∑ x, ∑ y, if R x y then
      (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) =
      a ^ 2 * (∑ x, ∑ y, if R x y then (g x + h x) * (g y + h y) else 0) := by
  have hp (x y : V) :
      (if R x y then
        (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) =
        a ^ 2 * (if R x y then (g x + h x) * (g y + h y) else 0) := by
    by_cases hxy : R x y
    · rw [if_pos hxy, if_pos hxy]
      obtain ⟨hff, hfg, hfh, hgf, hhf, _, _⟩ := hz x y hxy
      calc
        _ = f x * f y + a * (f x * g y) + a * (f x * h y) +
            a * (g x * f y) + a * (h x * f y) +
            a ^ 2 * ((g x + h x) * (g y + h y)) := by ring
        _ = _ := by rw [hff, hfg, hfh, hgf, hhf]; ring
    · simp only [if_neg hxy, mul_zero]
  calc
    _ = ∑ x, ∑ y, a ^ 2 * (if R x y then (g x + h x) * (g y + h y) else 0) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hp x y
    _ = _ := by simp only [Finset.mul_sum]
theorem crown_quadratic_bound
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (f g h : V → ℝ) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (a : ℝ) :
    (∑ x, ∑ y, if R x y then
      (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) ≤
      2 * a ^ 2 * (∑ x, g x) * (∑ x, h x) := by
  have hp (x y : V) :
      (if R x y then
        (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) ≤
        a ^ 2 * (g x * h y + h x * g y) := by
    by_cases hxy : R x y
    · rw [if_pos hxy]
      obtain ⟨hff, hfg, hfh, hgf, hhf, hgg, hhh⟩ := hz x y hxy
      have heq : (f x + a * g x + a * h x) * (f y + a * g y + a * h y) =
          f x * f y + a * (f x * g y) + a * (f x * h y) +
          a * (g x * f y) + a * (h x * f y) + a ^ 2 * (g x * g y) +
          a ^ 2 * (h x * h y) + a ^ 2 * (g x * h y + h x * g y) := by ring
      rw [heq, hff, hfg, hfh, hgf, hhf, hgg, hhh]
      simp
    · rw [if_neg hxy]
      exact mul_nonneg (sq_nonneg a)
        (add_nonneg (mul_nonneg (hg x) (hh y)) (mul_nonneg (hh x) (hg y)))
  calc
    _ ≤ ∑ x, ∑ y, a ^ 2 * (g x * h y + h x * g y) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hp x y
    _ = a ^ 2 * ((∑ x, g x) * (∑ y, h y) + (∑ x, h x) * (∑ y, g y)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> rw [Finset.sum_comm]
    _ = _ := by ring
theorem scaled_crown_functions
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (w f g h : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hdom : ∀ x, f x + g x + h x ≤ w x)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (hcore : (∑ x, f x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x, f x) + (∑ x, g x) + (∑ x, h x)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) ≤
        (1 / 2 - ∑ x, f x) ^ 2 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ((1 / 2 - ∑ x, f x) / ((∑ x, g x) + (∑ x, h x))) ^ 2 *
          (∑ x, ∑ y, if R x y then (g x + h x) * (g y + h y) else 0) := by
  let u : ℝ := ∑ x, f x
  let b : ℝ := ∑ x, g x
  let c : ℝ := ∑ x, h x
  let z : ℝ := b + c
  let r : ℝ := 1 / 2 - u
  let a : ℝ := r / z
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => hg x
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun x _ => hh x
  have hz0 : 0 ≤ z := add_nonneg hb0 hc0
  have hr0 : 0 ≤ r := sub_nonneg.mpr hcore
  have hrz : r ≤ z := by dsimp only [r, z, u, b, c]; linarith
  have ha0 : 0 ≤ a := div_nonneg hr0 hz0
  have ha1 : a ≤ 1 := by
    by_cases hz' : z = 0
    · simp [a, hz']
    · exact (div_le_one (lt_of_le_of_ne hz0 (Ne.symm hz'))).mpr hrz
  have haz : a * z = r := by
    by_cases hz' : z = 0
    · have hr' : r = 0 := le_antisymm (by simpa [hz'] using hrz) hr0
      simp [a, hz', hr']
    · exact div_mul_cancel₀ r hz'
  let s : V → ℝ := fun x => f x + a * g x + a * h x
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro x
    have hag : a * g x ≤ g x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (hg x)
    have hah : a * h x ≤ h x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (hh x)
    refine ⟨add_nonneg (add_nonneg (hf x) (mul_nonneg ha0 (hg x)))
      (mul_nonneg ha0 (hh x)), ?_⟩
    exact le_trans (add_le_add (add_le_add (le_refl (f x)) hag) hah) (hdom x)
  · have hsum : (∑ x, s x) = u + a * b + a * c := by
      simp only [s, u, b, c, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    dsimp only [z, r] at haz
    nlinarith only [haz]
  · have hquad := crown_quadratic_bound R f g h hg hh hz a
    change (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 2 * a ^ 2 * b * c at hquad
    have hbc : 2 * b * c ≤ (b + c) ^ 2 / 2 := by nlinarith [sq_nonneg (b - c)]
    calc
      _ ≤ 2 * a ^ 2 * b * c := hquad
      _ ≤ a ^ 2 * z ^ 2 / 2 := by
        have hm := mul_le_mul_of_nonneg_left hbc (sq_nonneg a)
        dsimp only [z]
        nlinarith only [hm]
      _ = (a * z) ^ 2 / 2 := by ring
      _ = r ^ 2 / 2 := by rw [haz]
      _ = _ := rfl
  · exact crown_quadratic_identity R f g h hz a
def restrictWeights {V : Type*} [DecidableEq V] (F : Finset V) (w : V → ℝ) : V → ℝ :=
  fun x => if x ∈ F then w x else 0
theorem restrictWeights_nonneg {V : Type*} [DecidableEq V]
    (F : Finset V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (x : V) :
    0 ≤ restrictWeights F w x := by
  unfold restrictWeights
  split_ifs <;> first | exact hw x | exact le_refl 0
theorem restrictWeights_sum {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (w : V → ℝ) :
    (∑ x, restrictWeights F w x) = ∑ x ∈ F, w x := by
  calc
    _ = ∑ x ∈ F, restrictWeights F w x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [restrictWeights, if_neg hx]
    _ = _ := Finset.sum_congr rfl fun x hx => by simp only [restrictWeights, if_pos hx]
theorem restrictWeights_mul_zero {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (F G : Finset V)
    (hFG : ∀ x ∈ F, ∀ y ∈ G, ¬ R x y) (w : V → ℝ)
    (x y : V) (hxy : R x y) :
    restrictWeights F w x * restrictWeights G w y = 0 := by
  by_cases hx : x ∈ F
  · by_cases hy : y ∈ G
    · exact False.elim (hFG x hx y hy hxy)
    · simp only [restrictWeights, if_neg hy, mul_zero]
  · simp only [restrictWeights, if_neg hx, zero_mul]
theorem scaled_crown
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) ≤
        (1 / 2 - ∑ x ∈ I, w x) ^ 2 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ((1 / 2 - ∑ x ∈ I, w x) / ((∑ x ∈ A, w x) + (∑ x ∈ B, w x))) ^ 2 *
          (∑ x, ∑ y, if R x y then
            (restrictWeights A w x + restrictWeights B w x) *
            (restrictWeights A w y + restrictWeights B w y) else 0) := by
  have hII' : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inl (Or.inl hy))
  have hIA' : ∀ x ∈ I, ∀ y ∈ A, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inl (Or.inr hy))
  have hIB' : ∀ x ∈ I, ∀ y ∈ B, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inr hy)
  have hAI' : ∀ x ∈ A, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy hxy
    exact hIA' y hy x hx ((hsymm x y).mp hxy)
  have hBI' : ∀ x ∈ B, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy hxy
    exact hIB' y hy x hx ((hsymm x y).mp hxy)
  have hdom (x : V) :
      restrictWeights I w x + restrictWeights A w x + restrictWeights B w x ≤ w x := by
    by_cases hi : x ∈ I
    · have ha : x ∉ A := fun ha => Finset.disjoint_left.mp hIA hi ha
      have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hIB hi hb
      simp only [restrictWeights, if_pos hi, if_neg ha, if_neg hb, add_zero, le_refl]
    · by_cases ha : x ∈ A
      · have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hAB ha hb
        simp only [restrictWeights, if_neg hi, if_pos ha, if_neg hb, zero_add, add_zero, le_refl]
      · by_cases hb : x ∈ B
        · simp only [restrictWeights, if_neg hi, if_neg ha, if_pos hb, zero_add, le_refl]
        · simpa only [restrictWeights, if_neg hi, if_neg ha, if_neg hb, zero_add] using hw x
  have hzero (x y : V) (hxy : R x y) :=
    And.intro (restrictWeights_mul_zero R I I hII' w x y hxy)
      (And.intro (restrictWeights_mul_zero R I A hIA' w x y hxy)
      (And.intro (restrictWeights_mul_zero R I B hIB' w x y hxy)
      (And.intro (restrictWeights_mul_zero R A I hAI' w x y hxy)
      (And.intro (restrictWeights_mul_zero R B I hBI' w x y hxy)
      (And.intro (restrictWeights_mul_zero R A A hA w x y hxy)
        (restrictWeights_mul_zero R B B hB w x y hxy))))))
  have hs := scaled_crown_functions R w (restrictWeights I w) (restrictWeights A w)
    (restrictWeights B w) (restrictWeights_nonneg I w hw) (restrictWeights_nonneg A w hw)
    (restrictWeights_nonneg B w hw) hdom hzero
    (by simpa only [restrictWeights_sum] using hcore)
    (by simpa only [restrictWeights_sum] using hcover)
  simpa only [restrictWeights_sum] using hs
theorem scaled_crown_sparse_half
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x))
    (hcost : (1 / 2 - ∑ x ∈ I, w x) ^ 2 / 2 ≤ 1 / 25) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s, hs0, hsm, hsQ, _⟩ :=
    scaled_crown R hsymm w hw I A B hIA hIB hAB hI hA hB hcore hcover
  refine ⟨s, hs0, hsm, ?_⟩
  linarith
end W113Vega13
namespace W113Vega13
open scoped BigOperators
structure Admissible (w : Vertex → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ w z
  mass : (∑ z, w z) = 1
  p4_pos : 0 < w (p 4)
  sym10 : w (t 1) ≤ w (t 0)
  sym30 : w (t 3) ≤ w (t 0)
  sym43 : w (t 4) ≤ w (t 3)
  pentagon : (∑ i : Fin 5, w (p i)) ≤ 1 / 2
  dense : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0)
  independent : ∀ I : Finset Vertex,
    (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5
def SparseHalf (w : Vertex → ℝ) : Prop :=
  ∃ s : Vertex → ℝ,
    (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
    25 * (∑ x, ∑ y, if Adj x y then s x * s y else 0) ≤ 1
theorem quadratic_eq_classical (w : Vertex → ℝ) :
    (∑ x, ∑ y, if Adj x y then w x * w y else 0) =
      ∑ x, ∑ y, @ite ℝ (Adj x y) (Classical.propDecidable (Adj x y))
        (w x * w y) 0 := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : Adj x y
  · simp only [if_pos hxy]
  · simp only [if_neg hxy]
def FullSetCertificate (w : Vertex → ℝ) : Prop :=
  ∃ (F : Finset Vertex) (v : Vertex), v ∉ F ∧
    0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F, w x) ∧
    0 ≤ 2 * ((∑ x ∈ F, w x) + w v) - (∑ z, w z) ∧
    0 ≤ (∑ z, w z) ^ 2 -
      25 * ((∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0) +
        2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
          (∑ x ∈ F, if Adj x v then w x else 0))
theorem sparse_half_of_certificate (w : Vertex → ℝ) (ha : Admissible w)
    (hc : FullSetCertificate w) : SparseHalf w := by
  obtain ⟨F, v, hvF, hA, hB, hP⟩ := hc
  exact sparse_half_of_homogeneous_certificate Adj adj_symm adj_irrefl
    w ha.nonneg ha.mass F v hvF hA hB hP
theorem h1_of_sparse_half
    (solve : ∀ w : Vertex → ℝ, Admissible w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  intro w hw0 hsum hp4 h10 h30 h43 hP hQ hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hQ
  obtain ⟨s, hs0, hsum', hcost⟩ :=
    solve w ⟨hw0, hsum, hp4, h10, h30, h43, hP, hQ', hI⟩
  refine ⟨s, hs0, hsum', ?_⟩
  rw [quadratic_eq_classical] at hcost
  exact hcost
end W113Vega13

namespace W113Vega13.FlatTransport
open scoped BigOperators
open W113Vega13.AffineSelectors
theorem energy_transport {V U : Type*} [Fintype V] [Fintype U]
    (e : V ≃ U) (R : V → V → Prop) [DecidableRel R]
    (S : U → U → Prop) [DecidableRel S] (h : ∀ v u, R v u ↔ S (e v) (e u))
    (t : U → ℝ) : energy R (fun v => t (e v)) = energy S t := by
  let f (i j : U) : ℝ := if S i j then t i * t j else 0
  calc
    _ = ∑ v : V, ∑ u : V, f (e v) (e u) := by
      unfold energy
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      simp only [f, h v u]
    _ = ∑ v : V, ∑ j : U, f (e v) j :=
      Finset.sum_congr rfl fun v _ => e.sum_comp (f (e v))
    _ = _ := e.sum_comp (fun i : U => ∑ j : U, f i j)
theorem sparse_half_transport {V U : Type*} [Fintype V] [Fintype U]
    (e : V ≃ U) (R : V → V → Prop) [DecidableRel R]
    (S : U → U → Prop) [DecidableRel S] (h : ∀ v u, R v u ↔ S (e v) (e u))
    (w : V → ℝ)
    (hs : ∃ t : U → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w (e.symm i)) ∧
      (∑ i, t i) = 1/2 ∧ 25 * energy S t ≤ 1) :
    ∃ s : V → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ w v) ∧
      (∑ v, s v) = 1/2 ∧ 25 * energy R s ≤ 1 := by
  obtain ⟨t, ht, htMass, htCost⟩ := hs
  exact ⟨fun v => t (e v), fun v => by simpa only [e.symm_apply_apply] using ht (e v),
    (e.sum_comp t).trans htMass, by rwa [energy_transport e R S h t]⟩
end W113Vega13.FlatTransport

namespace W113Vega13.FlatVega
open scoped BigOperators
open AffineSelectors
def masks : Fin 13 → ℕ := ![300, 312, 593, 579, 1158, 3139, 4268, 2384, 4739, 3340, 4656, 4768, 3392]
def graph (i j : Fin 13) : Prop := (masks i).testBit j.val = true
instance : DecidableRel graph := fun _ _ => inferInstanceAs (Decidable (_ = true))
abbrev flatten : Vertex ≃ Fin 13 := finSumFinEquiv
def weights (w : Vertex → ℝ) (i : Fin 13) : ℝ := w (flatten.symm i)
set_option maxRecDepth 100000 in
theorem graph_agrees (v u : Vertex) : Adj v u ↔ graph (flatten v) (flatten u) := by
  revert v u
  decide +kernel
theorem weights_mass (w : Vertex → ℝ) (h : Admissible w) : (∑ i, weights w i) = 1 :=
  (flatten.symm.sum_comp w).trans h.mass
theorem sparse_half_of_flat (w : Vertex → ℝ)
    (hs : ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ weights w i) ∧
      (∑ i, s i) = 1/2 ∧ 25 * energy graph s ≤ 1) : SparseHalf w :=
  FlatTransport.sparse_half_transport flatten Adj graph graph_agrees w hs
end W113Vega13.FlatVega

namespace W113Vega13
open scoped BigOperators
theorem exists_positive_weight_nonneg
    {ι : Type*} [Fintype ι] (a r : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hsum : (∑ i, a i) = 1)
    (hmix : 0 ≤ ∑ i, a i * r i) :
    ∃ i, 0 < a i ∧ 0 ≤ r i := by
  classical
  by_contra h
  have hr (i : ι) (hi : 0 < a i) : r i < 0 :=
    lt_of_not_ge fun hi' => h ⟨i, hi, hi'⟩
  have hterm (i : ι) : a i * r i ≤ 0 := by
    by_cases hi : a i = 0
    · simp only [hi, zero_mul, le_refl]
    · have hi' : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hi)
      exact le_of_lt (mul_neg_of_pos_of_neg hi' (hr i hi'))
  have hex : ∃ i, 0 < a i := by
    by_contra hpos
    have hi (i : ι) : a i ≤ 0 := le_of_not_gt fun hi' => hpos ⟨i, hi'⟩
    have hz : (∑ i, a i) ≤ 0 := Finset.sum_nonpos fun i _ => hi i
    rw [hsum] at hz
    linarith
  obtain ⟨i, hi⟩ := hex
  have hneg : (∑ j, a j * r j) < ∑ _j : ι, (0 : ℝ) := by
    apply Finset.sum_lt_sum
    · intro j _
      exact hterm j
    · exact ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg hi (hr i hi)⟩
  have hneg' : (∑ j, a j * r j) < 0 := by simpa only [Finset.sum_const_zero] using hneg
  exact (not_lt_of_ge hmix) hneg'
noncomputable def endpointMargin (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) : ℝ :=
  (∑ z, w z) ^ 2 -
    25 * ((∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0) +
      2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
        (∑ x ∈ F, if Adj x v then w x else 0))
theorem sparse_half_of_endpoint_mixture
    {ι : Type*} [Fintype ι]
    (w : Vertex → ℝ) (hw : Admissible w)
    (F : ι → Finset Vertex) (v : ι → Vertex) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hasum : (∑ i, a i) = 1)
    (hvF : ∀ i, v i ∉ F i)
    (hA : ∀ i, 0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F i, w x))
    (hB : ∀ i, 0 ≤ 2 * ((∑ x ∈ F i, w x) + w (v i)) - (∑ z, w z))
    (hmix : 0 ≤ ∑ i, a i * endpointMargin w (F i) (v i)) : SparseHalf w := by
  obtain ⟨i, _, hi⟩ :=
    exists_positive_weight_nonneg a (fun i => endpointMargin w (F i) (v i)) ha hasum hmix
  exact sparse_half_of_certificate w hw ⟨F i, v i, hvF i, hA i, hB i, hi⟩
end W113Vega13

namespace W113Vega13.GraphMatrixBridge
open W113Vega13
open W113Vega13.QuadraticCertificate
open scoped BigOperators
abbrev indexEquiv : Vertex ≃ Fin 13 := finSumFinEquiv
def coordinates (w : Vertex → ℝ) : Fin 13 → ℝ := fun i => w (indexEquiv.symm i)
def ones : Linear 13 := fun _ => 1
def indicator (F : Finset Vertex) : Linear 13 :=
  fun i => if indexEquiv.symm i ∈ F then 1 else 0
def gap (F : Finset Vertex) : Linear 13 := fun i => 1 - 2 * indicator F i
def neighbors (F : Finset Vertex) (v : Vertex) : Linear 13 :=
  fun i => if indexEquiv.symm i ∈ F ∧ Adj (indexEquiv.symm i) v then 1 else 0
def edges (F : Finset Vertex) : Quadratic 13 :=
  fun i j => if indexEquiv.symm i ∈ F ∧ indexEquiv.symm j ∈ F ∧
    Adj (indexEquiv.symm i) (indexEquiv.symm j) then 1 else 0
def endpoint (F : Finset Vertex) (v : Vertex) : Quadratic 13 :=
  sub (outer ones ones) (scale 25 (add (edges F) (outer (gap F) (neighbors F v))))
theorem eval_reindex (f : Vertex → ℝ) :
    (∑ i : Fin 13, f (indexEquiv.symm i)) = ∑ x, f x :=
  indexEquiv.symm.sum_comp f
theorem eval_ones (w : Vertex → ℝ) :
    evalLinear ones (coordinates w) = ∑ x, w x := by
  simpa only [evalLinear, ones, Int.cast_one, one_mul, coordinates] using eval_reindex w
theorem eval_indicator (w : Vertex → ℝ) (F : Finset Vertex) :
    evalLinear (indicator F) (coordinates w) = ∑ x ∈ F, w x := by
  calc
    _ = ∑ i : Fin 13, if indexEquiv.symm i ∈ F then w (indexEquiv.symm i) else 0 := by
      unfold evalLinear indicator coordinates
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    _ = ∑ x : Vertex, if x ∈ F then w x else 0 := eval_reindex (fun x : Vertex => if x ∈ F then w x else 0)
    _ = _ := by simp
theorem eval_gap (w : Vertex → ℝ) (F : Finset Vertex) :
    evalLinear (gap F) (coordinates w) = (∑ x, w x) - 2 * (∑ x ∈ F, w x) := by
  rw [← eval_ones, ← eval_indicator]
  simp only [evalLinear, gap, ones, Int.cast_sub, Int.cast_mul, Int.cast_one,
    Int.cast_ofNat, sub_mul, one_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem eval_neighbors (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) :
    evalLinear (neighbors F v) (coordinates w) =
    ∑ x ∈ F, if Adj x v then w x else 0 := by
  calc
    _ = ∑ i : Fin 13, if indexEquiv.symm i ∈ F then
          (if Adj (indexEquiv.symm i) v then w (indexEquiv.symm i) else 0) else 0 := by
      unfold evalLinear neighbors coordinates
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hF : indexEquiv.symm i ∈ F <;> by_cases hA : Adj (indexEquiv.symm i) v <;>
        simp [hF, hA]
    _ = ∑ x : Vertex, if x ∈ F then (if Adj x v then w x else 0) else 0 :=
      eval_reindex (fun x : Vertex => if x ∈ F then (if Adj x v then w x else 0) else 0)
    _ = _ := by simp
theorem eval_edges (w : Vertex → ℝ) (F : Finset Vertex) :
    eval (edges F) (coordinates w) =
      ∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0 := by
  let f : Vertex → Vertex → ℝ := fun x y =>
    if x ∈ F then (if y ∈ F then (if Adj x y then w x * w y else 0) else 0) else 0
  calc
    _ = ∑ i : Fin 13, ∑ j : Fin 13, f (indexEquiv.symm i) (indexEquiv.symm j) := by
      unfold eval edges coordinates
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : indexEquiv.symm i ∈ F <;> by_cases hj : indexEquiv.symm j ∈ F <;>
        by_cases ha : Adj (indexEquiv.symm i) (indexEquiv.symm j) <;> simp [f, hi, hj, ha]
    _ = ∑ i : Fin 13, ∑ y : Vertex, f (indexEquiv.symm i) y :=
      Finset.sum_congr rfl fun i _ => eval_reindex (f (indexEquiv.symm i))
    _ = ∑ x : Vertex, ∑ y : Vertex, f x y := eval_reindex (fun x : Vertex => ∑ y : Vertex, f x y)
    _ = _ := by
      calc
        _ = ∑ x : Vertex, if x ∈ F then
              (∑ y ∈ F, if Adj x y then w x * w y else 0) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ F <;> simp [f, hx]
        _ = _ := by simp
theorem eval_endpoint (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) :
    eval (endpoint F v) (coordinates w) = endpointMargin w F v := by
  rw [endpoint, eval_sub, eval_outer, eval_scale, eval_add, eval_edges, eval_outer,
    eval_ones, eval_gap, eval_neighbors]
  unfold endpointMargin
  push_cast
  ring
end W113Vega13.GraphMatrixBridge

namespace W113Vega13.CanonicalForms
open scoped BigOperators
open QuadraticCertificate
def subtract (a b : Linear 13) : Linear 13 := fun i => a i - b i
def times (d : ℤ) (a : Linear 13) : Linear 13 := fun i => d * a i
theorem eval_subtract (a b : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (subtract a b) x = evalLinear a x - evalLinear b x := by
  simp only [evalLinear, subtract, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_times (d : ℤ) (a : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (times d a) x = (d : ℝ) * evalLinear a x := by
  simp only [evalLinear, times, Int.cast_mul, mul_assoc, Finset.mul_sum]
def massAt (u : Vertex) : Linear 13 := GraphMatrixBridge.indicator {u}
theorem eval_massAt (w : Vertex → ℝ) (u : Vertex) :
    evalLinear (massAt u) (GraphMatrixBridge.coordinates w) = w u := by
  simpa only [massAt, Finset.sum_singleton] using GraphMatrixBridge.eval_indicator w {u}
def pentagon : Finset Vertex := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
theorem pentagon_sum (w : Vertex → ℝ) :
    (∑ z ∈ pentagon, w z) = ∑ i : Fin 5, w (p i) := by
  simp only [pentagon, Finset.sum_map, Function.Embedding.coeFn_mk, p]
def coordinate (i : Fin 13) : Constraint 13 :=
  ⟨massAt (GraphMatrixBridge.indexEquiv.symm i), decide (i = 4)⟩
def independence (k : Fin 21) : Constraint 13 :=
  ⟨subtract (times 2 GraphMatrixBridge.ones) (times 5 (GraphMatrixBridge.indicator (independentSet k))), true⟩
def symmetry (a b : Fin 8) : Constraint 13 := ⟨subtract (massAt (t a)) (massAt (t b)), false⟩
def pentagonLight : Constraint 13 :=
  ⟨subtract GraphMatrixBridge.ones (times 2 (GraphMatrixBridge.indicator pentagon)), false⟩
def semantic (k : Fin 38) : Constraint 13 :=
  if h : k.val < 13 then coordinate ⟨k.val, h⟩
  else if h' : k.val < 34 then independence ⟨k.val - 13, by omega⟩
  else match k.val with
    | 34 => symmetry 0 1
    | 35 => symmetry 0 3
    | 36 => symmetry 3 4
    | _ => pentagonLight
theorem coordinate_holds (w : Vertex → ℝ) (hw : Admissible w) (i : Fin 13) :
    Holds (coordinate i) (GraphMatrixBridge.coordinates w) := by
  by_cases hi : i = 4
  · subst i
    have hv : GraphMatrixBridge.indexEquiv.symm (4 : Fin 13) = p 4 := by decide
    simpa only [Holds, coordinate, decide_true, if_true, eval_massAt, hv] using hw.p4_pos
  · simpa only [Holds, coordinate, decide_eq_false hi, Bool.false_eq_true, if_false,
      eval_massAt] using hw.nonneg (GraphMatrixBridge.indexEquiv.symm i)
theorem independence_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 21) :
    Holds (independence k) (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, independence, if_true, eval_subtract, eval_times, Int.cast_ofNat,
    GraphMatrixBridge.eval_ones, GraphMatrixBridge.eval_indicator] using
    independent_form_pos w hw.mass hw.independent k
theorem symmetry_holds (w : Vertex → ℝ) (a b : Fin 8) (hab : w (t b) ≤ w (t a)) :
    Holds (symmetry a b) (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, symmetry, Bool.false_eq_true, if_false, eval_subtract, eval_massAt] using
    (sub_nonneg.mpr hab)
theorem pentagonLight_holds (w : Vertex → ℝ) (hw : Admissible w) :
    Holds pentagonLight (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, pentagonLight, Bool.false_eq_true, if_false, eval_subtract, eval_times, Int.cast_ofNat,
    GraphMatrixBridge.eval_indicator, GraphMatrixBridge.eval_ones, pentagon_sum] using
    pentagon_light_nonneg w hw.mass hw.pentagon
theorem semantic_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 38) :
    Holds (semantic k) (GraphMatrixBridge.coordinates w) := by
  unfold semantic
  split_ifs with h h'
  · exact coordinate_holds w hw _
  · exact independence_holds w hw _
  · have ht : k.val = 34 ∨ k.val = 35 ∨ k.val = 36 ∨ k.val = 37 := by omega
    rcases ht with ha | hb | hc | hd
    · simpa only [ha] using symmetry_holds w 0 1 hw.sym10
    · simpa only [hb] using symmetry_holds w 0 3 hw.sym30
    · simpa only [hc] using symmetry_holds w 3 4 hw.sym43
    · simpa only [hd] using pentagonLight_holds w hw
def literalForms : Fin 38 → Linear 13 :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![2, 2, -3, -3, 2, -3, 2, 2, -3, 2, 2, 2, 2],
    ![2, 2, 2, -3, -3, -3, 2, 2, -3, 2, 2, 2, 2],
    ![-3, -3, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2, 2],
    ![-3, 2, 2, 2, -3, 2, -3, 2, 2, -3, 2, 2, 2],
    ![-3, -3, 2, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![2, -3, -3, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![-3, 2, 2, 2, -3, 2, -3, 2, 2, 2, 2, -3, 2],
    ![2, 2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3, 2],
    ![2, 2, 2, 2, -3, 2, -3, 2, -3, 2, 2, -3, 2],
    ![2, -3, -3, 2, 2, 2, 2, 2, 2, 2, -3, -3, 2],
    ![-3, -3, 2, 2, 2, 2, -3, 2, 2, 2, -3, -3, 2],
    ![2, 2, -3, -3, 2, 2, 2, 2, -3, 2, -3, -3, 2],
    ![2, 2, 2, 2, 2, 2, -3, 2, -3, 2, -3, -3, 2],
    ![2, 2, 2, -3, -3, -3, 2, 2, 2, 2, 2, 2, -3],
    ![2, -3, -3, 2, 2, 2, 2, -3, 2, 2, 2, 2, -3],
    ![2, 2, -3, -3, 2, -3, 2, -3, 2, 2, 2, 2, -3],
    ![-3, 2, 2, 2, -3, 2, 2, 2, 2, -3, 2, 2, -3],
    ![2, 2, 2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3],
    ![-3, -3, 2, 2, 2, 2, 2, -3, 2, -3, 2, 2, -3],
    ![2, 2, 2, 2, 2, -3, 2, -3, 2, -3, 2, 2, -3],
    ![0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
    ![-1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1]]
def strictFlag (k : Fin 38) : Bool := decide (k = 4 ∨ (13 ≤ k.val ∧ k.val < 34))
def raw (k : Fin 38) : Constraint 13 := ⟨literalForms k, strictFlag k⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem literal_coefficients (k : Fin 38) (i : Fin 13) :
    (raw k).form i = (semantic k).form i := by
  revert k i
  decide +kernel
theorem literal_strictness (k : Fin 38) : (raw k).strict = (semantic k).strict := by
  revert k
  decide +kernel
theorem raw_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 38) :
    Holds (raw k) (GraphMatrixBridge.coordinates w) := by
  unfold Holds
  rw [literal_strictness, show (raw k).form = (semantic k).form from funext (literal_coefficients k)]
  exact semantic_holds w hw k
def baseContext : Context 13 := (List.finRange 38).map raw
theorem base_valid (w : Vertex → ℝ) (hw : Admissible w) :
    Valid baseContext (GraphMatrixBridge.coordinates w) := by
  intro c hc
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
  exact raw_holds w hw k
end W113Vega13.CanonicalForms

namespace W113Vega13
open scoped BigOperators
def crownI (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {p 0, p 1}
  | 1 => {p 1, p 2}
  | 2 => {p 2, p 3}
  | 3 => {p 3, p 4}
  | _ => {p 4, p 0}
def crownA (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {t 2, t 4, t 7}
  | 1 => {t 2, t 7}
  | 2 => {t 0, t 2, t 7}
  | 3 => {t 0, t 7}
  | _ => {t 4, t 7}
def crownB (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {t 1, t 5, t 6}
  | 1 => {t 5, t 6}
  | 2 => {t 3, t 5, t 6}
  | 3 => {t 3, t 6}
  | _ => {t 1, t 6}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem crown_properties (k : Fin 5) :
    Disjoint (crownI k) (crownA k) ∧
    Disjoint (crownI k) (crownB k) ∧
    Disjoint (crownA k) (crownB k) ∧
    (∀ x ∈ crownI k, ∀ y ∈ crownI k ∪ crownA k ∪ crownB k, ¬ Adj x y) ∧
    (∀ x ∈ crownA k, ∀ y ∈ crownA k, ¬ Adj x y) ∧
    (∀ x ∈ crownB k, ∀ y ∈ crownB k, ¬ Adj x y) := by
  have sep : ∀ (j : Fin 5) (x : Vertex),
      ¬ (x ∈ crownI j ∧ x ∈ crownA j) ∧
      ¬ (x ∈ crownI j ∧ x ∈ crownB j) ∧
      ¬ (x ∈ crownA j ∧ x ∈ crownB j) := by decide +kernel
  have edge : ∀ (j : Fin 5) (x y : Vertex),
      ¬ (x ∈ crownI j ∧ y ∈ crownI j ∪ crownA j ∪ crownB j ∧ Adj x y) ∧
      ¬ (x ∈ crownA j ∧ y ∈ crownA j ∧ Adj x y) ∧
      ¬ (x ∈ crownB j ∧ y ∈ crownB j ∧ Adj x y) := by decide +kernel
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_,
    Finset.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · intro x hx hy
    exact (sep k x).1 ⟨hx, hy⟩
  · intro x hx hy
    exact (sep k x).2.1 ⟨hx, hy⟩
  · intro x hx hy
    exact (sep k x).2.2 ⟨hx, hy⟩
  · intro x hx y hy ha
    exact (edge k x y).1 ⟨hx, hy, ha⟩
  · intro x hx y hy ha
    exact (edge k x y).2.1 ⟨hx, hy, ha⟩
  · intro x hx y hy ha
    exact (edge k x y).2.2 ⟨hx, hy, ha⟩
theorem crown_core_mass_lt (k : Fin 5) (w : Vertex → ℝ) (ha : Admissible w) :
    (∑ x ∈ crownI k, w x) < 2 / 5 := by
  apply ha.independent
  intro x hx y hy
  exact (crown_properties k).2.2.2.1 x hx y
    (by simp only [Finset.mem_union]; exact Or.inl (Or.inl hy))
theorem sparse_half_from_crown_mass (k : Fin 5) (w : Vertex → ℝ) (ha : Admissible w)
    (hcover : 1 / 2 ≤ (∑ x ∈ crownI k, w x) +
      (∑ x ∈ crownA k, w x) + (∑ x ∈ crownB k, w x))
    (hlarge : 109 / 500 ≤ ∑ x ∈ crownI k, w x) : SparseHalf w := by
  obtain ⟨hIA, hIB, hAB, hI, hA, hB⟩ := crown_properties k
  have hcore : (∑ x ∈ crownI k, w x) ≤ 1 / 2 := by
    have hi := crown_core_mass_lt k w ha
    linarith
  apply scaled_crown_sparse_half Adj adj_symm w ha.nonneg (crownI k) (crownA k)
    (crownB k) hIA hIB hAB hI hA hB hcore hcover
  nlinarith [mul_nonneg (show 0 ≤ (∑ x ∈ crownI k, w x) - 109 / 500 by linarith)
    (show 0 ≤ 1 / 2 - ∑ x ∈ crownI k, w x by linarith)]
end W113Vega13

namespace W113Vega13.ThresholdPartition
def Cell {I : Type*} (L T : ℝ) (u v : I → ℝ) (b : I → Bool) : Prop :=
  ∀ i, if b i then L ≤ u i ∧ v i ≤ T else u i ≤ L
theorem cover {I : Type*} (L T : ℝ) (u v : I → ℝ) (P : Prop)
    (positive : ∀ i, L ≤ u i → T ≤ v i → P)
    (residual : ∀ b : I → Bool, Cell L T u v b → P) : P := by
  classical
  by_cases h : ∃ i, L ≤ u i ∧ T ≤ v i
  · obtain ⟨i, hi, hj⟩ := h
    exact positive i hi hj
  · let b : I → Bool := fun i => decide (L ≤ u i)
    apply residual b
    intro i
    by_cases hi : L ≤ u i
    · simp only [b, decide_eq_true hi, if_true]
      exact ⟨hi, le_of_lt (lt_of_not_ge (fun hj => h ⟨i, hi, hj⟩))⟩
    · simp only [b, decide_eq_false hi, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hi)
theorem forget {I : Type*} {L T : ℝ} {u v : I → ℝ} {b : I → Bool}
    (h : Cell L T u v b) (i : I) : if b i then v i ≤ T else u i ≤ L := by
  have hi := h i
  cases hb : b i <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hi ⊢
  · exact hi
  · exact hi.2
end W113Vega13.ThresholdPartition

namespace W113Vega13
open scoped BigOperators
def cellTemplate (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => 0
  | 1 => 4
  | 2 => 1
  | 3 => 2
  | _ => 3
noncomputable def pairMass (w : Vertex → ℝ) (i : Fin 5) : ℝ :=
  ∑ x ∈ crownI (cellTemplate i), w x
noncomputable def availableMass (w : Vertex → ℝ) (i : Fin 5) : ℝ :=
  pairMass w i + (∑ x ∈ crownA (cellTemplate i), w x) +
    (∑ x ∈ crownB (cellTemplate i), w x)
def InComplementCell (bits : Fin 5 → Bool) (w : Vertex → ℝ) : Prop :=
  ∀ i, if bits i then availableMass w i ≤ 1 / 2 else pairMass w i ≤ 11 / 50
theorem h1_of_all_complement_cells
    (solve : ∀ (bits : Fin 5 → Bool) (w : Vertex → ℝ),
      Admissible w → InComplementCell bits w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  apply h1_of_sparse_half
  intro w hw
  classical
  by_cases hg : ∃ i : Fin 5, 11 / 50 ≤ pairMass w i ∧ 1 / 2 ≤ availableMass w i
  · obtain ⟨i, hl, hc⟩ := hg
    apply sparse_half_from_crown_mass (cellTemplate i) w hw hc
    change 109 / 500 ≤ pairMass w i
    linarith only [hl]
  · let bits : Fin 5 → Bool := fun i => decide (11 / 50 ≤ pairMass w i)
    apply solve bits w hw
    intro i
    by_cases hl : 11 / 50 ≤ pairMass w i
    · simp only [bits, decide_eq_true hl, if_true]
      exact le_of_lt (lt_of_not_ge fun hc => hg ⟨i, hl, hc⟩)
    · simp only [bits, decide_eq_false hl, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hl)
end W113Vega13
namespace W113Vega13
abbrev InStrongCell (bs : Fin 5 → Bool) (w : Vertex → ℝ) :=
  ThresholdPartition.Cell (11/50) (1/2) (pairMass w) (availableMass w) bs
theorem strongCell_broad {bs : Fin 5 → Bool} {w : Vertex → ℝ}
    (h : InStrongCell bs w) : InComplementCell bs w := ThresholdPartition.forget h
theorem h1_of_all_strong_cells
    (solve : ∀ (bs : Fin 5 → Bool) (w : Vertex → ℝ),
      Admissible w → InStrongCell bs w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  apply h1_of_sparse_half
  intro w hw
  apply ThresholdPartition.cover (11/50) (1/2) (pairMass w) (availableMass w) (SparseHalf w)
  · intro i hl hc
    apply sparse_half_from_crown_mass (cellTemplate i) w hw hc
    change 109/500 ≤ pairMass w i
    linarith only [hl]
  · exact fun bs h => solve bs w hw h
end W113Vega13
namespace W113Vega13.OuterForms
open scoped BigOperators
open QuadraticCertificate GraphMatrixBridge
def plus (L M : Linear 13) : Linear 13 := fun z => L z + M z
def scaledDiff (a b : ℤ) (L M : Linear 13) : Linear 13 := fun z => a * L z - b * M z
theorem eval_plus (L M : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (plus L M) x = evalLinear L x + evalLinear M x := by
  simp only [evalLinear, plus, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_scaledDiff (a b : ℤ) (L M : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (scaledDiff a b L M) x = (a : ℝ) * evalLinear L x - (b : ℝ) * evalLinear M x := by
  simp only [evalLinear, scaledDiff, Int.cast_sub, Int.cast_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
def pair (i : Fin 5) := indicator (crownI (cellTemplate i))
def available (i : Fin 5) :=
  plus (plus (pair i) (indicator (crownA (cellTemplate i)))) (indicator (crownB (cellTemplate i)))
theorem pair_value (i : Fin 5) (w : Vertex → ℝ) :
    evalLinear (pair i) (coordinates w) = pairMass w i := eval_indicator w _
theorem available_value (i : Fin 5) (w : Vertex → ℝ) :
    evalLinear (available i) (coordinates w) = availableMass w i := by
  simp only [available, eval_plus, pair_value, eval_indicator, availableMass]
def bits (cell : ℕ) (i : Fin 5) : Bool := cell.testBit (4 - i.val)
def region (b : Bool) (i : Fin 5) : Linear 13 :=
  if b then scaledDiff 1 2 ones (available i) else scaledDiff 11 50 ones (pair i)
theorem region_value_nonneg (w : Vertex → ℝ) (hw : Admissible w) (sel : Fin 5 → Bool)
    (hh : InComplementCell sel w) (i : Fin 5) :
    0 ≤ evalLinear (region (sel i) i) (coordinates w) := by
  have hi := hh i
  cases hb : sel i with
  | false =>
    simp only [hb, Bool.false_eq_true, if_false] at hi
    simp only [region, Bool.false_eq_true, if_false, eval_scaledDiff, eval_ones, hw.mass,
      pair_value, Int.cast_ofNat, mul_one]
    linarith only [hi]
  | true =>
    simp only [hb, if_true] at hi
    simp only [region, if_true, eval_scaledDiff, eval_ones, hw.mass, available_value,
      Int.cast_one, Int.cast_ofNat, mul_one]
    linarith only [hi]
end W113Vega13.OuterForms
namespace W113Vega13.OuterForms
open GraphMatrixBridge QuadraticCertificate
def lowerThreshold (i : Fin 5) := scaledDiff 50 11 (pair i) ones
theorem threshold_value (w : Vertex → ℝ) (hw : Admissible w) (sel : Fin 5 → Bool)
    (hh : InStrongCell sel w) (i : Fin 5) (hi : sel i = true) :
    0 ≤ evalLinear (lowerThreshold i) (coordinates w) := by
  have hu := hh i
  simp only [hi, if_true] at hu
  simp only [lowerThreshold, eval_scaledDiff, pair_value, eval_ones, hw.mass,
    Int.cast_ofNat, mul_one]
  linarith only [hu.1]
end W113Vega13.OuterForms

namespace W113Vega13.AffineWireTree
open scoped BigOperators
open QuadraticCertificate AffineClosure
abbrev Bytes := List ℕ
abbrev Handler := Context 13 → Bytes → Option Bytes
def Solves {n : ℕ} (ctx : Context n) (goal : (Fin n → ℝ) → Prop) : Prop :=
  ∀ x, (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 → Valid ctx x → goal x
theorem combine {n : ℕ} (ctx : Context n) (l : Linear n) (goal : (Fin n → ℝ) → Prop)
    (yes : Solves (positive ctx l) goal) (no : Solves (negative ctx l) goal) : Solves ctx goal := by
  intro x hx hs hc
  rcases wireSplit ctx l x hc with hy | hn
  · exact yes x hx hs hy
  · exact no x hx hs hn
inductive Head (ctx : Context 13) where
  | split (l : Linear 13)
  | leaf
  | closed (kind : Kind) (c : AffineCapacity.Implication (withTotal ctx).length)
def readHead (ctx : Context 13) : AffineCodec.Reader (Head ctx) := do
  match ← AffineCodec.readU with
  | 0 => return .split (← AffineCodec.readVector)
  | 1 => return .leaf
  | 2 =>
      let (kind, c) ← readClosure ctx
      return .closed kind c
  | _ => AffineCodec.reject
def walk (leaf : Handler) : ℕ → Context 13 → Bytes → Option Bytes
  | 0, _, _ => none
  | depth + 1, ctx, bytes =>
      match readHead ctx bytes with
      | none => none
      | some (.leaf, rest) => leaf ctx rest
      | some (.closed kind c, rest) => if AffineClosure.check ctx kind c then some rest else none
      | some (.split l, rest) =>
          (walk leaf depth (positive ctx l) rest).bind (walk leaf depth (negative ctx l))
theorem walk_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal) :
    ∀ depth ctx bytes rest, walk leaf depth ctx bytes = some rest → Solves ctx goal := by
  intro depth
  induction depth with
  | zero =>
    intro ctx bytes rest hrun
    change none = some rest at hrun
    cases hrun
  | succ depth ih =>
    intro ctx bytes rest hrun
    cases hh : readHead ctx bytes with
    | none => simp [walk, hh] at hrun
    | some result =>
      obtain ⟨head, input⟩ := result
      cases head with
      | leaf => exact leafSound ctx input rest (by simpa only [walk, hh] using hrun)
      | closed kind c =>
        by_cases hc : AffineClosure.check ctx kind c = true
        · intro x hx hs hctx
          exact False.elim (AffineClosure.checkClosure_sound ctx kind c x hx hs hctx hc)
        · simp only [walk, hh, if_neg hc] at hrun
          cases hrun
      | split l =>
        cases hy : walk leaf depth (positive ctx l) input with
        | none => simp [walk, hh, hy] at hrun
        | some middle =>
          have hn : walk leaf depth (negative ctx l) middle = some rest := by
            simpa only [walk, hh, hy, Option.bind_some] using hrun
          exact combine ctx l goal (ih _ _ _ hy) (ih _ _ _ hn)
def checkBody (leaf : Handler) (depth : ℕ) (ctx : Context 13) (bytes : Bytes) : Bool :=
  decide (walk leaf depth ctx bytes = some [])
theorem checkBody_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal)
    (depth : ℕ) (ctx : Context 13) (bytes : Bytes) (h : checkBody leaf depth ctx bytes = true) :
    Solves ctx goal := walk_sound leaf goal leafSound depth ctx bytes [] (of_decide_eq_true h)
inductive Version where
  | v1
  | v2
def versionByte : Version → ℕ
  | .v1 => 49
  | .v2 => 50
def bodyFor (v : Version) (cell : Fin 32) : Bytes → Option Bytes
  | 79 :: 77 :: 65 :: 97 :: 102 :: ver :: xs =>
      if ver = versionByte v then do
        let (c, bytes) ← AffineCodec.readU xs
        if c = cell.val then some bytes else none
      else none
  | _ => none
def checkPacket (leaf : Handler) (v : Version) (cell : Fin 32)
    (depth : ℕ) (ctx : Context 13) (bytes : Bytes) : Bool :=
  match bodyFor v cell bytes with
  | none => false
  | some body => checkBody leaf depth ctx body
theorem checkPacket_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal)
    (v : Version) (cell : Fin 32) (depth : ℕ) (ctx : Context 13) (bytes : Bytes)
    (h : checkPacket leaf v cell depth ctx bytes = true) : Solves ctx goal := by
  cases hh : bodyFor v cell bytes with
  | none => simp [checkPacket, hh] at h
  | some body =>
    exact checkBody_sound leaf goal leafSound depth ctx body (by simpa only [checkPacket, hh] using h)
def fixtureLeaf : Handler := fun _ bytes =>
  match bytes with
  | 7 :: rest => some rest
  | _ => none
def fixturePacket : Bytes := [79,77,65,97,102,49,17,0,1,2,1,7,1,7]
example : checkPacket fixtureLeaf .v1 17 2 [] fixturePacket = true := by decide
example : checkPacket fixtureLeaf .v1 17 1 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v2 17 2 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v1 18 2 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v1 17 2 [] (fixturePacket ++ [0]) = false := by decide
example : checkBody fixtureLeaf 2 [] [0,1,2,1,7] = false := by decide
example : checkBody fixtureLeaf 2 [] [3] = false := by decide
end W113Vega13.AffineWireTree

namespace W113Vega13.CanonicalCaseTable
open scoped BigOperators
open QuadraticCertificate
set_option maxRecDepth 100000 in
theorem base_agrees : ∀ i j, FlatCases.base i j = CanonicalForms.literalForms i j := by decide +kernel
theorem strict_agrees : ∀ i, FlatCases.strict i = CanonicalForms.strictFlag i := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
theorem region_agrees : ∀ b i j, FlatCases.region b i j = OuterForms.region b i j := by decide +kernel
set_option maxRecDepth 100000 in
theorem lower_agrees : ∀ i j, negLinear (FlatCases.low i) j = OuterForms.lowerThreshold i j := by decide +kernel
theorem valid (cell : ℕ) (strong : Bool) (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InStrongCell (OuterForms.bits cell) w) :
    Valid (FlatCases.roots cell strong) (FlatVega.weights w) := by
  intro c hc0
  rw [FlatCases.roots, List.mem_append] at hc0
  rcases hc0 with hbase | hextra
  · rcases List.mem_append.mp hbase with hb | hr
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      have hrow : (⟨FlatCases.base i, FlatCases.strict i⟩ : Constraint 13) = CanonicalForms.raw i := by
        change Constraint.mk (FlatCases.base i) (FlatCases.strict i) =
          Constraint.mk (CanonicalForms.literalForms i) (CanonicalForms.strictFlag i)
        rw [strict_agrees i, show FlatCases.base i = CanonicalForms.literalForms i
          from funext (base_agrees i)]
      change Holds (⟨FlatCases.base i, FlatCases.strict i⟩ : Constraint 13) (FlatVega.weights w)
      rw [hrow]
      exact CanonicalForms.raw_holds w hw i
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
      change 0 ≤ evalLinear (FlatCases.region (FlatCases.bit cell i) i) _
      rw [show FlatCases.region (FlatCases.bit cell i) i = OuterForms.region (OuterForms.bits cell i) i
        from funext (region_agrees _ i)]
      exact OuterForms.region_value_nonneg w hw _ (strongCell_broad hc) i
  · cases strong with
    | false => simp at hextra
    | true =>
      simp only [if_true] at hextra
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hextra
      change 0 ≤ evalLinear (negLinear (FlatCases.low i)) _
      rw [show negLinear (FlatCases.low i) = OuterForms.lowerThreshold i from funext (lower_agrees i)]
      exact OuterForms.threshold_value w hw _ hc i (List.mem_filter.mp hi).2
theorem transfer (cell : ℕ) (strong : Bool)
    (cert : AffineWireTree.Solves (FlatCases.roots cell strong) FlatCases.goal)
    (w : Vertex → ℝ) (hw : Admissible w) (hc : InStrongCell (OuterForms.bits cell) w) : SparseHalf w := by
  apply FlatVega.sparse_half_of_flat
  exact cert (FlatVega.weights w) (fun i => hw.nonneg _) (FlatVega.weights_mass w hw)
    (valid cell strong w hw hc)
noncomputable def chosen (w : Vertex → ℝ) (i : Fin 5) : Bool :=
  decide (11 / 50 ≤ pairMass w i)
theorem chosen_case (w : Vertex → ℝ) (hw : Admissible w)
    (use : InStrongCell (chosen w) w → SparseHalf w) : SparseHalf w := by
  by_cases h : ∃ i, 11 / 50 ≤ pairMass w i ∧ 1 / 2 ≤ availableMass w i
  · obtain ⟨i, hp, ha⟩ := h
    apply sparse_half_from_crown_mass (cellTemplate i) w hw ha
    change 109 / 500 ≤ pairMass w i
    linarith only [hp]
  · apply use
    intro i
    by_cases hi : 11 / 50 ≤ pairMass w i
    · simp only [chosen, decide_eq_true hi, if_true]
      exact ⟨hi, le_of_lt (lt_of_not_ge (fun ha => h ⟨i, hi, ha⟩))⟩
    · simp only [chosen, decide_eq_false hi, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hi)
end W113Vega13.CanonicalCaseTable

namespace W113Vega13.StrongContext
open QuadraticCertificate GraphMatrixBridge OuterForms
def flags (cell : ℕ) : List (Fin 5) :=
  (List.finRange 5).filter (OuterForms.bits cell)
def rows (cell : ℕ) : List (Linear 13) :=
  ((List.finRange 38).map CanonicalForms.literalForms ++
    (List.finRange 5).map (fun i => region (OuterForms.bits cell i) i)) ++
    (flags cell).map lowerThreshold
def form (cell : ℕ) (k : Fin (rows cell).length) := (rows cell).get k
theorem valid (cell : ℕ) (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (OuterForms.bits cell) w) (k : Fin (rows cell).length) :
    0 ≤ evalLinear (form cell k) (coordinates w) := by
  have hm : form cell k ∈ rows cell := List.get_mem _ _
  rw [rows, List.mem_append, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨j, _, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact (CanonicalForms.raw_holds w hw j).nonneg
  · obtain ⟨i, _, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact region_value_nonneg w hw (OuterForms.bits cell) (strongCell_broad h) i
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact threshold_value w hw (OuterForms.bits cell) h i (List.mem_filter.mp hi).2
end W113Vega13.StrongContext

namespace W113Vega13.PolicyRadix
open AffineCodec QuadraticCertificate
def bytes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, v => (v % 256) :: bytes k (v / 256)
def invalid (m : ℕ) : Policy m :=
  ⟨0, 0, fun _ _ => 0, fun _ => ⟨0, []⟩, fun _ => ⟨0, []⟩⟩
def policy {m : ℕ} (forms : Fin m → Linear 13) (len val : ℕ) : Policy m :=
  match readPolicy forms (bytes len val) with
  | some (p, []) => p
  | _ => invalid m
end W113Vega13.PolicyRadix

namespace W113Vega13.AffineEnergy
open scoped BigOperators
open W113Vega13.QuadraticCertificate
open W113Vega13.AffineSelectors
def sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n) : Quadratic n :=
  fun i j => ∑ k ∈ s, f k i j
theorem eval_sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n)
    (x : Fin n → ℝ) : eval (sumMatrices s f) x = ∑ k ∈ s, eval (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sumMatrices, Finset.sum_empty, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have hi : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [hi, eval_add, ih, Finset.sum_insert hk]
def pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (A : Quadratic n) :
    Quadratic n :=
  sumMatrices Finset.univ (fun i => sumMatrices Finset.univ (fun j =>
    if R i j then outer (A i) (A j) else (fun _ _ => 0)))
theorem eval_pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (A : Quadratic n) (x : Fin n → ℝ) : eval (pullback R A) x = energy R (line A x) := by
  unfold pullback energy
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, eval_outer, line, evalLinear]
  · simp only [if_neg h, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
def margin {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (D : ℕ)
    (A : Quadratic n) : Quadratic n :=
  sub (scale (D^2) (outer (fun _ => 1) (fun _ => 1))) (scale 25 (pullback R A))
theorem eval_margin {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (D : ℕ) (A : Quadratic n) (x : Fin n → ℝ) :
    eval (margin R D A) x = (D : ℝ)^2 * (∑ j, x j)^2 - 25 * energy R (line A x) := by
  simp only [margin, eval_sub, eval_scale, eval_outer, evalLinear, Int.cast_one, one_mul,
    Nat.cast_ofNat, eval_pullback, sq, Nat.cast_mul]
theorem half_of_integer_margins {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    (R : Fin n → Fin n → Prop) [DecidableRel R] (x : Fin n → ℝ) (hs : (∑ j, x j) = 1)
    (A : K → Quadratic n) (D b : K → ℕ) (hD : ∀ k, 0 < D k) (hb : ∀ k, 0 < b k)
    (hcol : ∀ k j, 2 * (∑ i, A k i j) = (D k : ℤ))
    (hrow : ∀ k i, 0 ≤ line (A k) x i ∧ line (A k) x i ≤ (D k : ℝ) * x i)
    (hcert : 0 ≤ ∑ k, (b k : ℝ) * eval (margin R (D k) (A k)) x) :
    ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  apply half_of_mixture R x hs A (fun k => (D k : ℤ)) (fun k => (b k : ℝ) * (D k : ℝ)^2)
  · intro k
    exact_mod_cast hD k
  · intro k
    exact mul_pos (Nat.cast_pos.mpr (hb k)) (sq_pos_of_pos (Nat.cast_pos.mpr (hD k)))
  · exact hcol
  · simpa only [Int.cast_natCast] using hrow
  · convert hcert using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_margin, Int.cast_natCast]
    have hd : (D k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hD k))
    field_simp [hd]
end W113Vega13.AffineEnergy

namespace W113Vega13.AffineCoeffBound
open scoped BigOperators
open QuadraticCertificate AffineEnergy
abbrev Cap (q : Quadratic 13) (b : ℤ) := ∀ i j, |q i j| ≤ b
def linNorm (l : Linear 13) : ℤ := ∑ i, |l i|
def matNorm (A : Quadratic 13) : ℤ := ∑ i, linNorm (A i)
theorem norm_nonneg (l : Linear 13) : 0 ≤ linNorm l :=
  Finset.sum_nonneg fun i _ => abs_nonneg (l i)
theorem entry_le (l : Linear 13) (i : Fin 13) : |l i| ≤ linNorm l :=
  Finset.single_le_sum (fun k _ => abs_nonneg (l k)) (Finset.mem_univ i)
theorem cap_outer (l m : Linear 13) : Cap (outer l m) (linNorm l * linNorm m) := by
  intro i j
  rw [outer, abs_mul]
  exact mul_le_mul (entry_le l i) (entry_le m j) (abs_nonneg _) (norm_nonneg l)
theorem cap_add {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (add q r) (a+b) := fun i j => (abs_add_le _ _).trans (add_le_add (hq i j) (hr i j))
theorem cap_sub {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (sub q r) (a+b) := by
  intro i j
  change |q i j - r i j| ≤ a + b
  have h := abs_sub_le (q i j) 0 (r i j)
  simp only [sub_zero, zero_sub, abs_neg] at h
  exact h.trans (add_le_add (hq i j) (hr i j))
theorem cap_scale {b : ℤ} {q : Quadratic 13} (a : ℕ) (hq : Cap q b) :
    Cap (scale a q) ((a : ℤ)*b) := by
  intro i j
  unfold scale
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a)]
  exact mul_le_mul_of_nonneg_left (hq i j) (Int.natCast_nonneg a)
theorem cap_sum {K : Type*} (s : Finset K) (f : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ k ∈ s, Cap (f k) (b k)) : Cap (sumMatrices s f) (∑ k ∈ s, b k) := by
  intro i j
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => h k hk i j)
theorem cap_pull (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Quadratic 13) :
    Cap (pullback R A) ((matNorm A)^2) := by
  have he : (matNorm A)^2 = ∑ i, ∑ j, linNorm (A i) * linNorm (A j) := by
    simp only [matNorm, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  apply cap_sum
  intro i _
  apply cap_sum
  intro j _
  by_cases h : R i j
  · simp only [if_pos h]
    exact cap_outer _ _
  · simp only [if_neg h]
    intro _ _
    simpa only [abs_zero] using mul_nonneg (norm_nonneg (A i)) (norm_nonneg (A j))
def marginBound (D : ℕ) (A : Quadratic 13) : ℤ := ((D^2 : ℕ) : ℤ) + 25*(matNorm A)^2
theorem cap_margin (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Quadratic 13) :
    Cap (margin R D A) (marginBound D A) := by
  have ho : Cap (outer (fun _ => 1) (fun _ => 1)) 1 := by
    intro i j
    change |(1:ℤ)*1| ≤ 1
    decide
  simpa only [margin, marginBound, Nat.cast_ofNat, mul_one] using
    cap_sub (cap_scale (D^2) ho) (cap_scale 25 (cap_pull R A))
theorem cap_combination {K : Type*} (ts : List K) (a : K → ℕ) (q : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ t ∈ ts, Cap (q t) (b t)) :
    Cap (combination (ts.map fun v => (a v,q v))) ((ts.map fun v => (a v : ℤ)*b v).sum) := by
  induction ts with
  | nil => intro i j; simp only [List.map_nil, List.sum_nil, combination, abs_zero, le_refl]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, combination_cons]
    exact cap_add (cap_scale _ (h t List.mem_cons_self)) (ih fun u hu => h u (List.mem_cons_of_mem t hu))
def genBound {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (B : ℤ) : ℤ :=
  (pt.map (fun t => (t.1:ℤ)*(linNorm (forms t.2.1)*linNorm (forms t.2.2)))).sum +
  (st.map (fun t => (t.1:ℤ)*(linNorm t.2*linNorm t.2))).sum + (d:ℤ)*B
theorem cap_generators {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Quadratic 13) (B : ℤ) (hd : Cap density B) :
    Cap (generators forms pt st d density) (genBound forms pt st d B) := by
  apply cap_add _ (cap_scale d hd)
  apply cap_add
  · exact cap_combination pt Prod.fst (fun t => outer (forms t.2.1) (forms t.2.2))
      (fun t => linNorm (forms t.2.1) * linNorm (forms t.2.2)) (fun _ _ => cap_outer _ _)
  · exact cap_combination st Prod.fst (fun t => outer t.2 t.2)
      (fun t => linNorm t.2 * linNorm t.2) (fun _ _ => cap_outer _ _)
end W113Vega13.AffineCoeffBound

namespace W113Vega13.SidonPacking
open scoped BigOperators
abbrev Q := QuadraticCertificate.Quadratic 13
abbrev L := QuadraticCertificate.Linear 13
def mark : Fin 13 → ℕ := ![0, 7, 8, 17, 21, 36, 47, 63, 69, 81, 101, 104, 106]
theorem mark_le (i : Fin 13) : mark i ≤ 106 := by revert i; decide
def slot (i j : Fin 13) : Fin 213 :=
  ⟨mark i + mark j, by have hi := mark_le i; have hj := mark_le j; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem marks_sidon : ∀ i j a b : Fin 13,
    mark i + mark j = mark a + mark b → (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  decide +kernel
theorem slot_eq_iff (i j a b : Fin 13) :
    slot i j = slot a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h
    exact marks_sidon i j a b (congrArg Fin.val h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Fin.ext
      exact Nat.add_comm _ _
def coefficients (q : Q) (k : Fin 213) : ℤ :=
  ∑ i, ∑ j, if k = slot i j then q i j else 0
def linearValue (base : ℤ) (l : L) : ℤ := ∑ i, l i * base ^ mark i
def matrixValue (base : ℤ) (q : Q) : ℤ := ∑ i, ∑ j, q i j * base ^ (mark i + mark j)
theorem pack_single (base : ℤ) {n : ℕ} (k : Fin n) (v : ℤ) :
    PackedRadix.pack base (fun i => if i = k then v else 0) = v * base ^ k.val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [PackedRadix.pack, Fin.succ_ne_zero, ↓reduceIte,
        PackedRadix.pack_zero, mul_zero, add_zero, Fin.val_zero, pow_zero, mul_one]
    · have hz : (0 : Fin (n + 1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp only [PackedRadix.pack, if_neg hz, zero_add, Fin.succ_inj,
        ih, Fin.val_succ, pow_succ]
      ring
theorem pack_sum (base : ℤ) {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → PackedRadix.Coeff n) :
    PackedRadix.pack base (fun i => ∑ a ∈ s, f a i) =
      ∑ a ∈ s, PackedRadix.pack base (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, PackedRadix.pack_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [PackedRadix.pack_add, ih]
theorem pack_coefficients (base : ℤ) (q : Q) :
    PackedRadix.pack base (coefficients q) = matrixValue base q := by
  unfold coefficients matrixValue
  rw [pack_sum]
  simp_rw [pack_sum, pack_single]
  rfl
theorem matrixValue_outer (base : ℤ) (l m : L) :
    matrixValue base (QuadraticCertificate.outer l m) = linearValue base l * linearValue base m := by
  unfold matrixValue linearValue QuadraticCertificate.outer
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring
theorem pack_outer (base : ℤ) (l m : L) :
    PackedRadix.pack base (coefficients (QuadraticCertificate.outer l m)) =
      linearValue base l * linearValue base m := by
  rw [pack_coefficients, matrixValue_outer]
theorem coefficients_slot (q : Q) (i j : Fin 13) :
    coefficients q (slot i j) = if i = j then q i i else q i j + q j i := by
  by_cases hdiag : i = j
  · subst j
    have he (a b : Fin 13) :
        (if slot i i = slot a b then q a b else 0) =
          if a = i then (if b = i then q i i else 0) else 0 := by
      by_cases ha : a = i
      · subst a
        by_cases hb : b = i
        · subst b; simp [slot_eq_iff]
        · simp [slot_eq_iff, hb, Ne.symm hb]
      · by_cases hb : b = i
        · subst b; simp [slot_eq_iff, ha, Ne.symm ha]
        · simp [slot_eq_iff, ha, Ne.symm ha, hb, Ne.symm hb]
    unfold coefficients
    simp_rw [he]
    simp
  · have he (a b : Fin 13) :
        (if slot i j = slot a b then q a b else 0) =
          (if a = i then (if b = j then q i j else 0) else 0) +
          (if a = j then (if b = i then q j i else 0) else 0) := by
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        simp_all [slot_eq_iff, eq_comm]
    unfold coefficients
    simp_rw [he, Finset.sum_add_distrib]
    simp [hdiag]
end W113Vega13.SidonPacking

namespace W113Vega13.AffinePackedValue
open scoped BigOperators
open QuadraticCertificate AffineEnergy SidonPacking
theorem mv_add (base : ℤ) (q r : Q) :
    matrixValue base (add q r) = matrixValue base q + matrixValue base r := by
  simp only [matrixValue, add, add_mul, Finset.sum_add_distrib]
theorem mv_sub (base : ℤ) (q r : Q) :
    matrixValue base (sub q r) = matrixValue base q - matrixValue base r := by
  simp only [matrixValue, sub, sub_mul, Finset.sum_sub_distrib]
theorem mv_scale (base : ℤ) (a : ℕ) (q : Q) :
    matrixValue base (scale a q) = (a : ℤ) * matrixValue base q := by
  simp only [matrixValue, scale, mul_assoc, Finset.mul_sum]
theorem mv_sum {K : Type*} (base : ℤ) (s : Finset K) (f : K → Q) :
    matrixValue base (sumMatrices s f) = ∑ k ∈ s, matrixValue base (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [matrixValue, sumMatrices, Finset.sum_empty, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have he : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [he, mv_add, ih, Finset.sum_insert hk]
def policyVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) : ℤ :=
  ∑ i, ∑ j, if R i j then linearValue base (A i) * linearValue base (A j) else 0
theorem mv_pull (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) :
    matrixValue base (pullback R A) = policyVal base R A := by
  unfold pullback policyVal
  rw [mv_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mv_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, matrixValue_outer]
  · simp only [if_neg h, matrixValue, zero_mul, Finset.sum_const_zero]
def marginVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Q) : ℤ :=
  (D : ℤ)^2 * (linearValue base (fun _ => 1))^2 - 25 * policyVal base R A
theorem mv_margin (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Q) :
    matrixValue base (margin R D A) = marginVal base R D A := by
  simp only [margin, marginVal, mv_sub, mv_scale, mv_pull, matrixValue_outer, sq,
    Nat.cast_mul, Nat.cast_ofNat]
theorem mv_combination (base : ℤ) (ts : List (ℕ × Q)) :
    matrixValue base (combination ts) = (ts.map (fun t => (t.1 : ℤ) * matrixValue base t.2)).sum := by
  induction ts with
  | nil => simp only [combination, matrixValue, List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    rw [combination_cons, mv_add, mv_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def genVal {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (pt.map (fun t => (t.1 : ℤ) * (linearValue base (forms t.2.1) * linearValue base (forms t.2.2)))).sum +
  (st.map (fun t => (t.1 : ℤ) * (linearValue base t.2 * linearValue base t.2))).sum +
  (d : ℤ) * densityValue
theorem mv_generators {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Q) :
    matrixValue base (generators forms pt st d density) =
      genVal base forms pt st d (matrixValue base density) := by
  simp only [generators, products, squares, genVal, mv_add, mv_scale, mv_combination,
    List.map_map, Function.comp_def, matrixValue_outer]
end W113Vega13.AffinePackedValue

namespace W113Vega13.PackedGuardMask
def mask (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ bits + 2 ^ (bits + 1) * mask bits n
theorem guard_lt_base (bits : ℕ) : (2 : ℕ) ^ bits < 2 ^ (bits + 1) := by
  have h : 0 < (2 : ℕ) ^ bits := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega
theorem mask_mod (bits n : ℕ) : mask bits (n + 1) % 2 ^ (bits + 1) = 2 ^ bits := by
  rw [mask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (guard_lt_base bits)]
theorem mask_div (bits n : ℕ) : mask bits (n + 1) / 2 ^ (bits + 1) = mask bits n := by
  rw [mask, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (guard_lt_base bits), Nat.zero_add]
theorem mask_implies_guards (bits n value : ℕ)
    (hm : value &&& mask bits n = mask bits n) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ)
      n (value : ℤ) = true := by
  induction n generalizing value with
  | zero => rfl
  | succ n ih =>
    have head := congrArg (fun z : ℕ => z % 2 ^ (bits + 1)) hm
    change (value &&& mask bits (n + 1)) % 2 ^ (bits + 1) =
      mask bits (n + 1) % 2 ^ (bits + 1) at head
    rw [Nat.and_mod_two_pow, mask_mod] at head
    have hhead : 2 ^ bits ≤ value % 2 ^ (bits + 1) := by
      rw [← head]
      exact Nat.and_le_left
    have tail := congrArg (fun z : ℕ => z >>> (bits + 1)) hm
    change (value &&& mask bits (n + 1)) >>> (bits + 1) =
      mask bits (n + 1) >>> (bits + 1) at tail
    rw [Nat.shiftRight_and_distrib] at tail
    simp only [Nat.shiftRight_eq_div_pow, mask_div] at tail
    have ht := ih (value / 2 ^ (bits + 1)) tail
    rw [PackedRadix.checkGuards]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      exact_mod_cast hhead
    · simpa only [Int.natCast_ediv] using ht
def check (bits n : ℕ) (value : ℤ) : Bool :=
  decide (0 ≤ value) && decide (value.toNat &&& mask bits n = mask bits n)
theorem check_sound (bits n : ℕ) (value : ℤ) (hc : check bits n value = true) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ) n value = true := by
  obtain ⟨hv', hm'⟩ := Bool.and_eq_true_iff.mp hc
  have hv : 0 ≤ value := of_decide_eq_true hv'
  have hm : value.toNat &&& mask bits n = mask bits n := of_decide_eq_true hm'
  have h := mask_implies_guards bits n value.toNat hm
  rwa [Int.toNat_of_nonneg hv] at h
end W113Vega13.PackedGuardMask

namespace W113Vega13.FastPacked
def guard (bits : ℕ) : ℤ := ((2 : ℕ) ^ bits : ℕ)
def base (bits : ℕ) : ℤ := ((2 : ℕ) ^ (bits + 1) : ℕ)
def check {n : ℕ} (bits : ℕ) (bound : ℤ) (lhs rhs : List (ℕ × PackedRadix.Entry n)) : Bool :=
  decide (0 ≤ bound ∧
    bound * ((PackedRadix.totalWeight lhs : ℤ) + (PackedRadix.totalWeight rhs : ℤ)) < guard bits) &&
    PackedGuardMask.check bits n (PackedRadix.pack (base bits) (fun _ : Fin n => guard bits) +
      PackedRadix.sumPacked (PackedRadix.entriesValue lhs) - PackedRadix.sumPacked (PackedRadix.entriesValue rhs))
theorem implies_digit_check {n : ℕ} (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedRadix.Entry n)) (hc : check bits bound lhs rhs = true) :
    PackedRadix.checkPacked (base bits) (guard bits) bound lhs rhs = true := by
  obtain ⟨hb', hm⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb, hmass⟩ := of_decide_eq_true hb'
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    refine ⟨hb, hmass, ?_⟩
    simp only [guard, base, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    omega
  · exact PackedGuardMask.check_sound bits n _ hm
def checkMatrix (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry)) : Bool :=
  check bits bound (PackedMatrix.asEntries lhs) (PackedMatrix.asEntries rhs)
theorem checkMatrix_sound (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct (base bits) bound (PackedMatrix.entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct (base bits) bound (PackedMatrix.entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : checkMatrix bits bound lhs rhs = true) :
    QuadraticCertificate.eval (QuadraticCertificate.combination (PackedMatrix.asMatrices rhs)) x ≤
      QuadraticCertificate.eval (QuadraticCertificate.combination (PackedMatrix.asMatrices lhs)) x :=
  PackedMatrix.check_sound (base bits) (guard bits) bound lhs rhs hl hr x hx
    (implies_digit_check bits bound (PackedMatrix.asEntries lhs) (PackedMatrix.asEntries rhs) hc)
end W113Vega13.FastPacked

namespace W113Vega13.SidonResidual
open SidonPacking
theorem coefficient_bounds (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M) (k : Fin 213) :
    -(2*M) ≤ coefficients q k ∧ coefficients q k ≤ 2*M := by
  by_cases h : ∃ (i j : Fin 13), k = slot i j
  · obtain ⟨i, j, rfl⟩ := h
    rw [coefficients_slot]
    by_cases hdiag : i = j
    · subst j
      simp only [if_true]
      have hb := hEntries i i
      omega
    · simp only [if_neg hdiag]
      have hb := hEntries i j
      have hb' := hEntries j i
      omega
  · have empty (i j : Fin 13) : k ≠ slot i j := fun he => h ⟨i, j, he⟩
    simp only [coefficients, if_neg (empty _ _), Finset.sum_const_zero]
    omega
theorem pack_constant_guard (bits n : ℕ) :
    PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) =
      (PackedGuardMask.mask bits n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change FastPacked.guard bits + FastPacked.base bits *
      PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) = _
    rw [ih, PackedGuardMask.mask]
    simp only [Nat.cast_add, Nat.cast_mul, FastPacked.guard, FastPacked.base]
def maskedValue (bits : ℕ) (q : Q) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) + matrixValue (FastPacked.base bits) q
theorem eval_nonneg_of_mask (bits : ℕ) (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M)
    (hGuard : 2*M < FastPacked.guard bits)
    (hMask : PackedGuardMask.check bits 213 (maskedValue bits q) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ QuadraticCertificate.eval q x := by
  have hb : FastPacked.base bits = 2 * FastPacked.guard bits := by
    simp only [FastPacked.base, FastPacked.guard, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hbase : 0 < FastPacked.base bits := by rw [hb]; omega
  have he : PackedRadix.pack (FastPacked.base bits)
      (fun k => FastPacked.guard bits + coefficients q k) = maskedValue bits q := by
    calc
      _ = PackedRadix.pack (FastPacked.base bits) (fun _ : Fin 213 => FastPacked.guard bits) +
          PackedRadix.pack (FastPacked.base bits) (coefficients q) :=
        PackedRadix.pack_add _ _ _
      _ = _ := by rw [pack_constant_guard, pack_coefficients]; rfl
  have hc := PackedGuardMask.check_sound bits 213 (maskedValue bits q) hMask
  have hn := PackedRadix.checkGuards_sound (FastPacked.base bits) (FastPacked.guard bits)
    (coefficients q) hbase (fun k => by
      have hu := coefficient_bounds M q hM hEntries k
      omega) (by rw [he]; exact hc)
  apply QuadraticCertificate.eval_nonneg_of_symmetric_coefficients q x hx
  intro i j _
  have hpos := hn (slot i j)
  rw [coefficients_slot] at hpos
  by_cases h : i = j
  · subst j
    simp only [if_true] at hpos
    omega
  · simpa only [if_neg h] using hpos
end W113Vega13.SidonResidual

namespace W113Vega13.PackedAffineProgram
open scoped BigOperators
open QuadraticCertificate AffineEnergy AffinePackedValue AffineCoeffBound AffineCapacity
def lhs {K : Type*} [Fintype K] (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) : Quadratic 13 :=
  sumMatrices Finset.univ fun k => scale (b k) (margin R (D k) (A k))
def bound {K : Type*} [Fintype K] {m : ℕ}
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (densityBound : ℤ) : ℤ :=
  (∑ k, (b k : ℤ) * marginBound (D k) (A k)) + genBound forms pt st d densityBound
def masked {K : Type*} [Fintype K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) +
    ((∑ k, (b k : ℤ) * marginVal (FastPacked.base bits) R (D k) (A k)) -
      genVal (FastPacked.base bits) forms pt st d densityValue)
theorem sound {K : Type*} [Fintype K] [Nonempty K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (lo hi : K → Fin 13 → Implication m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (den : Quadratic 13)
    (Mden Vden : ℤ) (hdB : Cap den Mden)
    (hdV : SidonPacking.matrixValue (FastPacked.base bits) den = Vden)
    (hb : ∀ k, 0 < b k) (hc : ∀ k, checkPolicy forms (D k) (A k) (lo k) (hi k) = true)
    (hguard : 2 * bound D b A forms pt st d Mden < FastPacked.guard bits)
    (hpacked : PackedGuardMask.check bits 213 (masked bits R D b A forms pt st d Vden) = true)
    (x : Fin 13 → ℝ) (hS : (∑ j, x j) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hd : 0 ≤ eval den x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  let q := sub (lhs R D b A) (generators forms pt st d den)
  let M := bound D b A forms pt st d Mden
  have hcap : Cap q M := by
    apply cap_sub _ (cap_generators forms pt st d den Mden hdB)
    exact cap_sum Finset.univ _ _ (fun k _ => cap_scale (b k) (cap_margin R (D k) (A k)))
  have hcMask : PackedGuardMask.check bits 213 (SidonResidual.maskedValue bits q) = true := by
    simpa only [q, lhs, SidonResidual.maskedValue, mv_sub, mv_sum, mv_scale, mv_margin,
      mv_generators, hdV, masked] using hpacked
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask bits M q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hcMask x hx
  change 0 ≤ eval (sub (lhs R D b A) (generators forms pt st d den)) x at hpos
  rw [eval_sub] at hpos
  have hTot := (eval_generators_nonneg forms pt st d den x hf hd).trans (sub_nonneg.mp hpos)
  have capacity (k : K) := checkPolicy_sound forms (D k) (A k) (lo k) (hi k) x hx hf (hc k)
  apply half_of_integer_margins R x hS A D b (fun k => (capacity k).1) hb
    (fun k => (capacity k).2.1) (fun k => (capacity k).2.2)
  simpa only [lhs, eval_sumMatrices, eval_scale] using hTot
end W113Vega13.PackedAffineProgram

namespace W113Vega13.CompactAffineLeaf
open scoped BigOperators
open AffineCodec QuadraticCertificate
def mulProd {m : ℕ} (sc : ℕ) (ts : List (ProductTerm m)) : List (ProductTerm m) :=
  ts.map fun t => (sc * t.1, t.2)
def mulSq (sc : ℕ) (ts : List (SquareTerm 13)) : List (SquareTerm 13) :=
  ts.map fun t => (sc * t.1, t.2)
def mix {m : ℕ} (sc : ℕ) (p : Policy m) : ℕ :=
  p.weight * (sc / p.denominator ^ 2)
def capOK {m k : ℕ} (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m) :=
  decide (∀ i, checkDecoded f (p i) = true)
def boundOK {m k : ℕ} (bits sc : ℕ) (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  decide (2 * PackedAffineProgram.bound (fun i => (p i).denominator) (fun i => mix sc (p i))
    (fun i => (p i).matrix) f (mulProd sc pt) (mulSq sc st) 0 0 < FastPacked.guard bits)
def maskOK {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  PackedGuardMask.check bits 213 (PackedAffineProgram.masked bits R
    (fun i => (p i).denominator) (fun i => mix sc (p i)) (fun i => (p i).matrix)
    f (mulProd sc pt) (mulSq sc st) 0 0)
theorem sound {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13))
    (hp : ∀ i, 0 < mix sc (p i)) (hc : capOK f p = true)
    (hg : boundOK bits sc f p pt st = true) (hm : maskOK R bits sc f p pt st = true)
    (x : Fin 13 → ℝ) (hs : (∑ i, x i) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ evalLinear (f i) x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  apply PackedAffineProgram.sound bits R (fun i => (p i).denominator)
    (fun i => mix sc (p i)) (fun i => (p i).matrix) f
    (fun i => (p i).lower) (fun i => (p i).upper)
    (mulProd sc pt) (mulSq sc st) 0 (fun _ _ => 0) 0 0
  · intro i j; simp
  · simp [SidonPacking.matrixValue]
  · exact hp
  · intro i
    exact (Bool.and_eq_true_iff.mp (of_decide_eq_true hc i)).2
  · exact of_decide_eq_true hg
  · exact hm
  · exact hs
  · exact hx
  · exact hf
  · simp [eval]
end W113Vega13.CompactAffineLeaf

namespace W113Vega13.CachedRows
open scoped BigOperators
open QuadraticCertificate AffineCapacity AffineCodec
inductive Row where
  | diag (z : ℕ)
  | raw (bits value len cert : ℕ)
structure Data where
  D : ℕ
  a : ℕ
  tags : ℕ
  extras : List Row
def atRow (p : Data) (i : Fin 13) : Row :=
  let tag := (p.tags >>> (4*i.val)) % 16
  if tag = 0 then .diag 0 else if tag = 1 then .diag p.D
  else p.extras.getD (tag-2) (.diag 0)
def digit (bits value : ℕ) (j : Fin 13) : ℤ :=
  (((value >>> (bits*j.val)) % (2^bits) : ℕ) : ℤ) - ((2^(bits-1):ℕ):ℤ)
def row (i : Fin 13) : Row → Linear 13
  | .diag z => basis z i
  | .raw bits value _ _ => digit bits value
def matrix (p : Data) : Quadratic 13 := fun i => row i (atRow p i)
def pairReader (m : ℕ) : Reader (Implication m × Implication m) := do
  let l ← readImplication m
  let u ← readImplication m
  return (l,u)
def bounds (m len v : ℕ) : Option (Implication m × Implication m) :=
  match pairReader m (PolicyRadix.bytes len v) with
  | some (p,[]) => some p
  | _ => none
def checkOne {m : ℕ} (f : Fin m → Linear 13) (D : ℕ) (i : Fin 13) : Row → Bool
  | .diag z => decide (z ≤ D)
  | .raw bits value len cert =>
    match bounds m len cert with
    | none => false
    | some (lo,hi) => checkRow f (digit bits value) lo &&
      checkRow f (fun j => basis D i j - digit bits value j) hi
theorem checkOne_sound {m : ℕ} (f : Fin m → Linear 13) (D : ℕ) (i : Fin 13) (r : Row)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : checkOne f D i r = true) :
    0 ≤ evalLinear (row i r) x ∧ evalLinear (row i r) x ≤ (D : ℝ)*x i := by
  cases r with
  | diag z =>
    simp only [row, eval_basis]
    have hz : z ≤ D := of_decide_eq_true hc
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (hx _),
      mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (hx _)⟩
  | raw bits v len cert =>
    cases hb : bounds m len cert with
    | none => simp [checkOne,hb] at hc
    | some p =>
      rcases p with ⟨lo,hi⟩
      simp only [checkOne,hb,Bool.and_eq_true] at hc
      have hl := checkRow_sound f (digit bits v) lo x hx hf hc.1
      have hu := checkRow_sound f (upperRow (fun _ => digit bits v) D i) hi x hx hf hc.2
      rw [eval_upperRow] at hu
      exact ⟨hl, sub_nonneg.mp hu⟩
def check {m : ℕ} (f : Fin m → Linear 13) (p : Data) : Bool :=
  decide (0 < p.D) && (decide (∀ i, checkOne f p.D i (atRow p i) = true) &&
    decide (∀ j, 2 * (∑ i, matrix p i j) = (p.D : ℤ)))
theorem sound {m : ℕ} (f : Fin m → Linear 13) (p : Data) (x : Fin 13 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x) (hc : check f p = true) :
    0 < p.D ∧ (∀ j, 2 * (∑ i, matrix p i j) = (p.D : ℤ)) ∧
    ∀ i, 0 ≤ AffineSelectors.line (matrix p) x i ∧
      AffineSelectors.line (matrix p) x i ≤ (p.D : ℝ) * x i := by
  obtain ⟨hd,h⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hr,hm⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hd, of_decide_eq_true hm,
    fun i => checkOne_sound f p.D i (atRow p i) x hx hf (of_decide_eq_true hr i)⟩
end W113Vega13.CachedRows

namespace W113Vega13.PackedAffineProgram
open scoped BigOperators
open QuadraticCertificate AffineEnergy AffinePackedValue AffineCoeffBound AffineCapacity
theorem energy_only {K : Type*} [Fintype K] [Nonempty K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (den : Quadratic 13)
    (Mden Vden : ℤ) (hdB : Cap den Mden)
    (hdV : SidonPacking.matrixValue (FastPacked.base bits) den = Vden)
    (hguard : 2 * bound D b A forms pt st d Mden < FastPacked.guard bits)
    (hpacked : PackedGuardMask.check bits 213 (masked bits R D b A forms pt st d Vden) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hd : 0 ≤ eval den x) :
    0 ≤ ∑ k, (b k : ℝ) * eval (margin R (D k) (A k)) x := by
  let q := sub (lhs R D b A) (generators forms pt st d den)
  let M := bound D b A forms pt st d Mden
  have hcap : Cap q M := by
    apply cap_sub _ (cap_generators forms pt st d den Mden hdB)
    exact cap_sum Finset.univ _ _ (fun k _ => cap_scale (b k) (cap_margin R (D k) (A k)))
  have hcMask : PackedGuardMask.check bits 213 (SidonResidual.maskedValue bits q) = true := by
    simpa only [q, lhs, SidonResidual.maskedValue, mv_sub, mv_sum, mv_scale, mv_margin,
      mv_generators, hdV, masked] using hpacked
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask bits M q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hcMask x hx
  change 0 ≤ eval (sub (lhs R D b A) (generators forms pt st d den)) x at hpos
  rw [eval_sub] at hpos
  have hTot := (eval_generators_nonneg forms pt st d den x hf hd).trans (sub_nonneg.mp hpos)
  simpa only [lhs, eval_sumMatrices, eval_scale] using hTot
end W113Vega13.PackedAffineProgram

namespace W113Vega13.CachedLeaf
open scoped BigOperators
open QuadraticCertificate CachedRows
open CompactAffineLeaf (mulProd mulSq)
def mix (sc : ℕ) (p : CachedRows.Data) : ℕ :=
  (p.a * sc) / p.D ^ 2
def capOK {m k : ℕ} (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data) :=
  decide (∀ i, CachedRows.check f (p i) = true)
def boundOK {m k : ℕ} (bits sc : ℕ) (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  decide (2 * PackedAffineProgram.bound (fun i => (p i).D) (fun i => mix sc (p i))
    (fun i => matrix (p i)) f (mulProd sc pt) (mulSq sc st) 0 0 < FastPacked.guard bits)
def maskOK {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  PackedGuardMask.check bits 213 (PackedAffineProgram.masked bits R
    (fun i => (p i).D) (fun i => mix sc (p i)) (fun i => matrix (p i))
    f (mulProd sc pt) (mulSq sc st) 0 0)
theorem sound {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13))
    (hp : ∀ i, 0 < mix sc (p i)) (hc : capOK f p = true)
    (hg : boundOK bits sc f p pt st = true) (hm : maskOK R bits sc f p pt st = true)
    (x : Fin 13 → ℝ) (hs : (∑ i, x i) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ evalLinear (f i) x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  have hr (i) := CachedRows.sound f (p i) x hx hf (of_decide_eq_true hc i)
  apply AffineEnergy.half_of_integer_margins R x hs (fun i => matrix (p i))
    (fun i => (p i).D) (fun i => mix sc (p i)) (fun i => (hr i).1) hp
    (fun i => (hr i).2.1) (fun i => (hr i).2.2)
  apply PackedAffineProgram.energy_only bits R (fun i => (p i).D) (fun i => mix sc (p i))
    (fun i => matrix (p i)) f (mulProd sc pt) (mulSq sc st) 0 (fun _ _ => 0) 0 0
  · intro i j; simp
  · simp [SidonPacking.matrixValue]
  · exact of_decide_eq_true hg
  · exact hm
  · exact hx
  · exact hf
  · simp [eval]
end W113Vega13.CachedLeaf

namespace W113Vega13.FiveBitIndex
def flag (c : Fin 32) (i : Fin 5) := c.val.testBit (4-i.val)
def code (b : Fin 5 → Bool) : Fin 32 :=
  ⟨(if b 0 then 16 else 0) + (if b 1 then 8 else 0) +
    (if b 2 then 4 else 0) + (if b 3 then 2 else 0) + (if b 4 then 1 else 0), by
    split <;> split <;> split <;> split <;> split <;> decide⟩
set_option maxRecDepth 100000 in
theorem reconstruct : ∀ (b : Fin 5 → Bool) (i : Fin 5), flag (code b) i = b i := by
  have ht : ∀ a b c d e : Bool, ∀ i : Fin 5,
      flag (code ![a,b,c,d,e]) i = ![a,b,c,d,e] i := by decide +kernel
  intro f i
  have he : f = ![f 0,f 1,f 2,f 3,f 4] := by funext j; fin_cases j <;> rfl
  simpa only [← he] using ht (f 0) (f 1) (f 2) (f 3) (f 4) i
end W113Vega13.FiveBitIndex

namespace W113Vega13.ChildRouter
open scoped BigOperators
open CanonicalCaseTable FiveBitIndex
abbrev SolvesCell (c : Fin 32) : Prop :=
  ∀ w : Vertex → ℝ, Admissible w → InStrongCell (OuterForms.bits c.val) w → SparseHalf w
theorem route {P : Fin 32 → Prop} (solve : ∀ c, P c → SolvesCell c)
    (w : Vertex → ℝ) (hw : Admissible w) (hp : P (code (chosen w))) : SparseHalf w := by
  apply chosen_case w hw
  intro hc
  apply solve (code (chosen w)) hp w hw
  have he : OuterForms.bits (code (chosen w)).val = chosen w :=
    funext (reconstruct (chosen w))
  rw [he]
  exact hc

/-- The easy crown branch is discharged before this finite enumeration. -/
theorem h1_of_region_proofs (solve : ∀ c : Fin 32, SolvesCell c) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  apply h1_of_sparse_half
  intro w hw
  exact route (P := fun _ => True) (fun c _ => solve c) w hw True.intro

/-- An endpoint or affine certificate may also use the ordered-energy lower bound. -/
theorem transferDense (c : Fin 32)
    (cert : ∀ x : Fin 13 → ℝ, (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 →
      QuadraticCertificate.Valid (FlatCases.roots c.val true) x →
      4 < 25 * AffineSelectors.energy FlatCases.graph x → FlatCases.goal x) :
    SolvesCell c := by
  intro w hw hc
  apply FlatVega.sparse_half_of_flat
  apply cert (FlatVega.weights w) (fun i => hw.nonneg _) (FlatVega.weights_mass w hw)
    (CanonicalCaseTable.valid c.val true w hw hc)
  have eq := FlatTransport.energy_transport FlatVega.flatten Adj FlatVega.graph
    FlatVega.graph_agrees (FlatVega.weights w)
  have pull : (fun v => FlatVega.weights w (FlatVega.flatten v)) = w := by
    funext v
    simp only [FlatVega.weights, Equiv.symm_apply_apply]
  rw [pull] at eq
  change 4 < 25 * AffineSelectors.energy FlatVega.graph (FlatVega.weights w)
  rw [← eq]
  exact hw.dense

end W113Vega13.ChildRouter

namespace W113Vega13.C12
open QuadraticCertificate FlatCases
def t0 := roots 12 true
def l0 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t231 := AffineClosure.negative t1 l1
def l231 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t232 := AffineClosure.positive t231 l231
def l232 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t233 := AffineClosure.positive t232 l232
def l233 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t234 := AffineClosure.positive t233 l233
def l234 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t235 := AffineClosure.positive t234 l234
def l235 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t236 := AffineClosure.positive t235 l235
def l236 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t237 := AffineClosure.positive t236 l236
def t238 := AffineClosure.negative t236 l236
def l238 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t239 := AffineClosure.positive t238 l238
def t240 := AffineClosure.negative t238 l238
def l240 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t241 := AffineClosure.positive t240 l240
def t242 := AffineClosure.negative t240 l240
def t243 := AffineClosure.negative t235 l235
def l243 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t244 := AffineClosure.positive t243 l243
def l244 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t245 := AffineClosure.positive t244 l244
def l245 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t246 := AffineClosure.positive t245 l245
def t247 := AffineClosure.negative t245 l245
def t248 := AffineClosure.negative t244 l244
def t249 := AffineClosure.negative t243 l243
def t250 := AffineClosure.negative t234 l234
def l250 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t251 := AffineClosure.positive t250 l250
def l251 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t252 := AffineClosure.positive t251 l251
def t253 := AffineClosure.negative t251 l251
def t254 := AffineClosure.negative t250 l250
def l254 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t255 := AffineClosure.positive t254 l254
def t256 := AffineClosure.negative t254 l254
def t257 := AffineClosure.negative t233 l233
def l257 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t258 := AffineClosure.positive t257 l257
def l258 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t259 := AffineClosure.positive t258 l258
def l259 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t260 := AffineClosure.positive t259 l259
def t261 := AffineClosure.negative t259 l259
def t262 := AffineClosure.negative t258 l258
def l262 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t263 := AffineClosure.positive t262 l262
def l263 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t264 := AffineClosure.positive t263 l263
def t265 := AffineClosure.negative t263 l263
def t266 := AffineClosure.negative t262 l262
def l266 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t267 := AffineClosure.positive t266 l266
def t268 := AffineClosure.negative t266 l266
def t269 := AffineClosure.negative t257 l257
def t270 := AffineClosure.negative t232 l232
def l270 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t271 := AffineClosure.positive t270 l270
def l271 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t272 := AffineClosure.positive t271 l271
def l272 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t273 := AffineClosure.positive t272 l272
def l273 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t274 := AffineClosure.positive t273 l273
def l274 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t275 := AffineClosure.positive t274 l274
def t276 := AffineClosure.negative t274 l274
def t277 := AffineClosure.negative t273 l273
def t278 := AffineClosure.negative t272 l272
def l278 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t279 := AffineClosure.positive t278 l278
def t280 := AffineClosure.negative t278 l278
def t281 := AffineClosure.negative t271 l271
def l281 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t282 := AffineClosure.positive t281 l281
def t283 := AffineClosure.negative t281 l281
def t284 := AffineClosure.negative t270 l270
def l284 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t285 := AffineClosure.positive t284 l284
def t286 := AffineClosure.negative t284 l284
def l286 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,1,1,1,-1]
def t287 := AffineClosure.positive t286 l286
def l287 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t288 := AffineClosure.positive t287 l287
def l288 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,1,1]
def t289 := AffineClosure.positive t288 l288
def t290 := AffineClosure.negative t288 l288
def t291 := AffineClosure.negative t287 l287
def l291 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t292 := AffineClosure.positive t291 l291
def l292 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t293 := AffineClosure.positive t292 l292
def t294 := AffineClosure.negative t292 l292
def t295 := AffineClosure.negative t291 l291
def t296 := AffineClosure.negative t286 l286
def t297 := AffineClosure.negative t231 l231
def l297 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t298 := AffineClosure.positive t297 l297
def l298 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t299 := AffineClosure.positive t298 l298
def t300 := AffineClosure.negative t298 l298
def l300 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t301 := AffineClosure.positive t300 l300
def l301 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t302 := AffineClosure.positive t301 l301
def l302 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t303 := AffineClosure.positive t302 l302
def l303 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t304 := AffineClosure.positive t303 l303
def t305 := AffineClosure.negative t303 l303
def t306 := AffineClosure.negative t302 l302
def t307 := AffineClosure.negative t301 l301
def t308 := AffineClosure.negative t300 l300
def l308 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t309 := AffineClosure.positive t308 l308
def t310 := AffineClosure.negative t308 l308
def l310 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t311 := AffineClosure.positive t310 l310
def t312 := AffineClosure.negative t310 l310
def l312 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,1,1]
def t313 := AffineClosure.positive t312 l312
def t314 := AffineClosure.negative t312 l312
def l314 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t315 := AffineClosure.positive t314 l314
def l315 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,1]
def t316 := AffineClosure.positive t315 l315
def t317 := AffineClosure.negative t315 l315
def t318 := AffineClosure.negative t314 l314
def l318 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,1,1]
def t319 := AffineClosure.positive t318 l318
def t320 := AffineClosure.negative t318 l318
def t321 := AffineClosure.negative t297 l297
def l321 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t322 := AffineClosure.positive t321 l321
def l322 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t323 := AffineClosure.positive t322 l322
def t324 := AffineClosure.negative t322 l322
def l324 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t325 := AffineClosure.positive t324 l324
def l325 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,-1]
def t326 := AffineClosure.positive t325 l325
def t327 := AffineClosure.negative t325 l325
def t328 := AffineClosure.negative t324 l324
def t329 := AffineClosure.negative t321 l321
def l329 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t330 := AffineClosure.positive t329 l329
def l330 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1]
def t331 := AffineClosure.positive t330 l330
def l331 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t332 := AffineClosure.positive t331 l331
def t333 := AffineClosure.negative t331 l331
def l333 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,1,1,1,-1]
def t334 := AffineClosure.positive t333 l333
def t335 := AffineClosure.negative t333 l333
def l335 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t336 := AffineClosure.positive t335 l335
def l336 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t337 := AffineClosure.positive t336 l336
def t338 := AffineClosure.negative t336 l336
def t339 := AffineClosure.negative t335 l335
def l339 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t340 := AffineClosure.positive t339 l339
def t341 := AffineClosure.negative t339 l339
def t342 := AffineClosure.negative t330 l330
def l342 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t343 := AffineClosure.positive t342 l342
def t344 := AffineClosure.negative t342 l342
def l344 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t345 := AffineClosure.positive t344 l344
def t346 := AffineClosure.negative t344 l344
def l346 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t347 := AffineClosure.positive t346 l346
def t348 := AffineClosure.negative t346 l346
def l348 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t349 := AffineClosure.positive t348 l348
def t350 := AffineClosure.negative t348 l348
def t351 := AffineClosure.negative t329 l329
end W113Vega13.C12

namespace W113Vega13.C12.N237
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t237.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0xc26292c0,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x79862544,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x1047de9c,0x110010000211,[.raw 2 0x35f7ff5 13 0x13102012c19280126320c1909]⟩,⟨2,0x169cfe6c,0x1010010000112,[.raw 2 0x1df7fd7 8 0x134020128020b04]⟩,⟨2,0xd0292f4,0x1010010000211,[.raw 2 0x1df7ff5 13 0x13402012c19280126320b1909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t237.length) := [(0x235882f20,3,13),(0x1385bb6f0,3,24),(0x169e756c0,3,25),(0x9a312500,3,27),(0xb8e1be10,3,30),(0x7f79f8e0,3,31),(0x622cbdef0,3,39),(0xf6b5080,3,43),(0x4cd015208,3,46),(0x49a695ae8,3,50),(0x8b91e2960,7,35),(0x7e34f5c0,10,14),(0x3e2c428,10,38),(0xc9ee560,10,43),(0x161217570,11,18),(0x94f84aa0,12,13),(0x261338160,12,18),(0x1d4906480,12,23),(0x4ddcbf340,12,48),(0x65f86e60,13,14),(0xe64150,13,17),(0x1649d3cc,13,38),(0xbea7e838,13,40),(0xa327170,13,43),(0x106e0a86,13,44),(0x11320a9b8,13,52),(0x600462c,14,44),(0x2804c040,14,52),(0xe011c20,15,44),(0x1fcc2300,16,29),(0x5bb6b2e0,16,40),(0x5e01208,17,44),(0x1a34f4ad0,17,50),(0x3f4042c0,18,29),(0x2c44ded8,20,29),(0x13994f4,20,38),(0xde4d2e00,23,35),(0x483d6498,24,29),(0x3b26d280,25,25),(0x5951c94,25,44),(0xefe59300,27,35),(0xd169218,29,29),(0x53870e8,29,30),(0x4304f3b0,29,31),(0xdd585a38,29,36),(0x114b4827c,29,46),(0x139c59f60,29,50),(0x35a6c1a8,29,51),(0x13994f4,32,38),(0x125a3c0c,35,38),(0x1c1ac1e90,35,40),(0x17fd5b80,35,43),(0x1b4027e6,35,44),(0x4e7d52618,35,48),(0x533bd3778,35,50),(0x415d16,38,38),(0x87a00b,38,44),(0x4410a8e4,38,46),(0xbba0c6a,38,50),(0x8c69e470,40,50),(0x3743c22c,40,51),(0x13d701b,42,44),(0x708de9,43,44),(0x40079a0,43,52),(0x107fb89,44,44),(0xf9ea1ce,44,48),(0x26aebf2,44,49),(0x11ec5d950,46,46),(0x664e572c4,46,52),(0x1df38aa0,49,52),(0x5eb004560,50,52),(0x40bb0b80,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t237 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N237

namespace W113Vega13.C12.N239
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t239.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x15b340cc459d199f8e,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x81eae3bdbd5115d3e,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13302032c4623041d061c0a1922120a10140d78035513]⟩,⟨2,0x18f23532c1fc8cfb82,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x96b3f4390c0e9c76a,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x11f94e5dbe4d3432b8,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x12d022d342d31022c50230e1d041c121902131012020d5a15]⟩,⟨2,0xa024fa4438c6c1018,0x10110100200,[.raw 2 0x3dd77ff 25 0x13302072c032b0a210a1a28122811280e280d02de0301c813]⟩,⟨2,0x342c16ec6257811ec,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩,⟨2,0x1025a05ec0abbcf11a,0x210010000111,[.raw 2 0x3df7fd5 8 0x131020134020c04]⟩,⟨2,0xd6a68e134fe5182,0x101101121000,[.raw 2 0x375d77f 15 0x134021935012c012b01290126190b]⟩,⟨2,0x1c74411844fcef94a,0x1201101111000,[.raw 2 0x1f5d57f 8 0x134020c04013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t239.length) := [(0x4045e3dbc2589fc530,3,13),(0xfef1220e6f1c50a8,9,41),(0x182562b4dfdb437aa0,10,24),(0xb05edf0263538725c4,12,18),(0x11cb7c09a275c60f00,12,24),(0x65abd75ba5f3457da,12,43),(0xdd2523c5a6a285e28,12,48),(0x2faf8b57f4c20f3d44,13,14),(0x89746ac862b0a99a4,13,17),(0x29f99b1f4f02ea9f0,13,22),(0x45815c1e49b93d4c0,13,38),(0x2c0d7072fbcbcf4cf0,13,40),(0x4390a73106f241456,13,43),(0x5f232a32722fcf0dc,13,44),(0x110040524bb60a92a4,13,53),(0xa4fe041c8b1cb1d94,14,16),(0x41518d4499d52cf3c,14,32),(0x65b804164b8d41864,14,36),(0x18ef061d472c0e4c5c,14,52),(0x29c8edaa83b677848,15,44),(0xabd2907c6b317e234,16,18),(0x1e1a015b9ae954ba,16,43),(0x1e6c3c3d84830bb4c,16,44),(0x2dd17f90f5486bdda,17,44),(0x4243f0db9bd1c9df96,17,52),(0x187de25d1beef7ae9c,18,29),(0x24a9b42f0e31aeaa4c,18,48),(0x1ed7f93063326db838,18,52),(0xdc78059b784593cc,19,44),(0x5783388228e8c104fc,19,52),(0xabd6d2a856c2043f0,20,29),(0x104ba25c1bab6fa380,20,53),(0xd4ccc1a4d32fe14,21,52),(0x1b657d73e1ecb370,22,25),(0x2915185b4178124024,23,53),(0x1352f6c4db8ed17f28,24,29),(0xa3c73b8a4a78ffbd94,24,35),(0x78e3585a2b3b9978,24,44),(0x6769ee32e6db426fa8,24,53),(0x10dc659bbdab812a70,25,25),(0x564cdb8e5a731ed2d4,25,35),(0x44e831d1422861dc90,25,52),(0xc347fcbe0ad7b8e90,26,52),(0x1421fc96fb8ae026b8,27,35),(0x370f6f01a8ecdc388,27,44),(0x108226dba99b576f28,28,50),(0x11b0b692ffc7ec306a,28,52),(0x74ad81a17759106d8,29,29),(0x16454a3f764816b130,29,31),(0x3e93e7b131efeb52f8,29,36),(0x3b4559c9a41c2d0,29,44),(0x7658907b38b1c5e12,29,45),(0x4b09633ab26c55a472,29,46),(0x2dd27195071fe97c44,29,50),(0x4c27a54e5ba1e83de8,30,53),(0xb6bbcdf0fbd5279dec,31,35),(0x1fbfb79fd8abf7d888,31,53),(0x3850896446d587ea,32,43),(0x1930b1d4389e8b0f00,32,50),(0x4e47606e74b57c5ae,33,52),(0x61b0950b5291593e4,35,43),(0xc9da2986cce4cd7142,35,48),(0x2a52987fe93e079470,35,49),(0xc02e342f3380ae6ac2,35,50),(0x193b9c1b97ef95c16,36,43),(0x2990bb1610419aa8,38,38),(0x10a3bf83b3a6bd39,38,44),(0xddc9f600133646e96,38,46),(0x80a567942addebed6,38,50),(0x1fa987048f3b084e8,38,51),(0x69617b0d616fe7493c,40,50),(0x416e8d972e8d7373b,41,53),(0xbc94dea6ae514c82,43,47),(0x18c222e667ada2712,43,50),(0x2094ef94387142ea4,43,52),(0x39bd3cb277339822,44,44),(0x7493d4704eb4ffc94,44,48),(0x7118ce0edbfa4096,44,49),(0x82832f79bafa27aec5,50,53),(0x39a90b8621fec02ad,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t239 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N239

namespace W113Vega13.C12.N241
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t241.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x13db7a976b5672784ee,0x10210100100,[.raw 2 0x3df77df 27 0x133021e360532012c0a24061d0619021406120410040d64032817]⟩,⟨2,0xef1f528b5d2224ba46,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13302032c4623041d061c0a1922120a10140d78035513]⟩,⟨2,0x8fd93f4314bfa2f7f0,0x10110100200,[.raw 2 0x3dd77ff 25 0x13302072c032b0a210a1a28122811280e280d02de0301c813]⟩,⟨2,0x65454da26933849acc,0x1010110200100,[.raw 2 0x1dd7fdf 32 0x133020c0455345531042c0196231c1d081c241922120210040d02ca0301aa17]⟩,⟨2,0x4b23f09f39725d3e,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x12d022d342d31022c50230e1d041c121902131012020d5a15]⟩,⟨2,0x14d17adccb6cc0bc13e,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x4bc7ac31b6ffb04fa8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x42752eaf78036ae9e,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x135020c040131020304]⟩,⟨2,0x18b2e6720e588af2c,0x201101111000,[.raw 2 0x3f5d57f 6 0x13402012f02]⟩,⟨2,0x3b2f42e1944b6e35e8,0x10210100110,[.raw 2 0x3df77d7 15 0x1933012c0129192732090136020304]⟩,⟨2,0x2f89db2321737307ca,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩,⟨2,0x11fbe19c0c9bf736bc,0x1101111200,[.raw 2 0x3f5d57f 11 0x12c192801261907012f02]⟩,⟨2,0xfe4a5c5a198575474,0x1001101111200,[.raw 2 0x1f5d57f 13 0x12c19280126320c1909013102]⟩,⟨2,0x218706a27fb93bfaee,0x210010000111,[.raw 2 0x3df7fd5 8 0x131020134020c04]⟩,⟨2,0x379b35ce2507fa1a2e,0x210010001111,[.raw 2 0x3df7f55 10 0x1310203040135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t241.length) := [(0x309ad65d739a9eb3aa,3,38),(0xb794a7ff353fe560c4,3,41),(0x1b944c34aadaf189e2,3,43),(0x49fccdcc8213af81da0,10,24),(0x2b05a4c35780363d3dc,10,31),(0x1368136ab2fec4b0ff8,13,14),(0x463c6e4f615f17934,13,17),(0xb4ed678620e634a4e4,13,21),(0x146d5254a65083e0cc,13,22),(0xa3c0da0cc00b36ad78,13,32),(0x1a60755f54e4452076,13,38),(0xf2c2ea98ef000fc6a6,13,40),(0x308dc679319a02159c,13,43),(0x2343cff2ee9ccaacec,13,44),(0x2e16af87430416e21b6,13,46),(0x34e5eb09eaace14244,14,14),(0x17a223ca8691a39ebc,14,32),(0xe138c47a3bfe4ae64,14,38),(0x2ed2d8656cf8629f4,14,43),(0x31a0eab65728c92d0,14,44),(0x11b350cad73327d69e,14,51),(0x1bd0b67c425a43d362,15,44),(0x1d7087762c5289dcbc,16,29),(0x6dd3307e6d1ae528c,16,44),(0x331ef8f88b069e9e58e,16,54),(0x23ded0ca8b0d9c5542,17,44),(0x265e88aa79c740fc4ac,18,18),(0x5c8bda7d65724fc898,18,29),(0x273a396090463d7abc,18,44),(0x1558373447aefb62b8,19,44),(0x1c44c12bc369c3e1c9c,21,50),(0x8a2eedc8d3bfa352c0,21,51),(0x42ba081ece5ab03884,22,25),(0x6bad6e5533350c4e6,22,38),(0x39faf53d428a6771a48,22,50),(0x2c056130f1ee34a104,22,53),(0x12d063322b69df56a8a,22,54),(0x3fca7618b296b9bcd4,23,35),(0x135a8d422ff5304a5a,23,46),(0x223382644d8540c8678,24,35),(0x80d043f121038752e4,25,25),(0x6cbe103a36cb8845114,25,35),(0x61b292cbfb4fe0d68,25,38),(0x12ba60dc9cb18f48552,25,40),(0x17983ad7275d4d1028,26,44),(0x4831423570396c7caa4,27,35),(0x129b6947dda9895800,27,44),(0x11b8edd59b05c002a0,27,45),(0xae13a995b185f70e2,28,44),(0x6bf24e9d4c0843e63c,29,29),(0xa1d067f8a172232f30,29,36),(0x3760184056701563aa8,29,54),(0x1853b813c6911d634,30,43),(0x1bed58be093b287eee,30,44),(0x2756c814c1f7bae535c,31,35),(0xd7c813043f182012,31,43),(0x1b8a6ef60ad2bfb4472,31,46),(0x327537ddb91508c07e,32,49),(0x3d096d5f38cecb1c864,32,50),(0x125526853a1757cd3dc,32,52),(0x1e2581ac706e81d7e34,32,54),(0x353d5420c1224d33e,33,44),(0x8bf8a1b1e9a5d728c,35,38),(0x64649ce66fee2e0428,35,43),(0x14ed1bf95349548339fe,35,48),(0x76747a4b738cf26f312,35,52),(0x1ab8e69615c38bbd6,38,38),(0x2047f929e86cbd0ee,38,43),(0x3a7d23ab5ad74edf0f,38,46),(0x16d188180bbb67bf6b,41,54),(0x378479d4c378d7bd29,43,46),(0x10b369d0ec5b6869b0,43,47),(0x12dd317b1a04c4e8ce,43,48),(0x9aa3360657c3f49f8,43,49),(0x3796fc2187b97aca1f,44,49),(0x3aacf513f77a6c875b8,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t241 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N241

namespace W113Vega13.C12.N242
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t242.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x15634a97162b414ced84,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x3bf396716a09cf0c042,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x1455f63626c8f3c8806,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0xb2538437ed112e503c2,0x1010110200100,[.raw 2 0x1dd7fdf 33 0x133020c044b3664344b31042c012b64231e1d1e193c120a0e0a0d01fa0301af19]⟩,⟨2,0x25c06914767205f8e20,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x12d022d342d31022c50230e1d041c121902131012020d5a15]⟩,⟨2,0xfa1bebf9cb5a5c23f4,0x1101111200,[.raw 2 0x3f5d57f 11 0x12c192801261907012f02]⟩,⟨2,0x10c6596df4d5e3c181c0,0x210010000111,[.raw 2 0x3df7fd5 8 0x131020134020c04]⟩,⟨2,0x732ec7de68b0cd7d97c,0x210010001111,[.raw 2 0x3df7f55 10 0x1310203040135020c04]⟩,⟨2,0x21e87b465262af6632a,0x1010010201110,[.raw 2 0x1df7f57 13 0x136020c041934012b012a1907]⟩,⟨2,0x1024c38b209282f0d206,0x10110100200,[.raw 2 0x3dd77ff 25 0x13302072c032b0a210a1a28122811280e280d02de0301c813]⟩,⟨2,0x1d96e3bb4a605be8428,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x135020c040131020304]⟩,⟨2,0xa4e8ab61bb4acdbd2cc,0x10010201110,[.raw 2 0x3df7f57 19 0x13602032b022a01261925141314120a117d0f]⟩,⟨2,0x16191b8b8c50302992c,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t242.length) := [(0x2718a051456e592a70a4,3,15),(0x24aacb4829d57237deb8,3,23),(0x147e00ba277b12ed268,3,26),(0xdd0837b491623fc8a0,3,38),(0x50e71e86fe9a6a599da,3,41),(0x1013bfe5a855e456d21c,6,31),(0x1d371038f28f9839e754,10,24),(0x4527efcf65f4a9dd9fc,10,38),(0x4558d718b3ce8c40ff50,12,18),(0xca958e81883f5b43380,12,24),(0x40a4506bfd6a8ef0a7c,13,17),(0xb14c377c7e7b8051d5c,13,21),(0x9e4f2da8a565604c930,13,22),(0x25b9e4a09907bce9a04,13,23),(0x3ef1347802511df05a8,13,26),(0x30a023a2c30fb013730,13,27),(0x47dd66f234160226e4c,13,28),(0xe83c1ee7e2497e782f0,13,31),(0x3ead7fa2c3d0a413dd4,13,33),(0x24ee67143ee04473180,13,38),(0x2adf8231fd5895dd7e4,13,43),(0x1c1a5b7a0f8a6a2eeae,13,44),(0x70462910fe4cde663b8,14,25),(0x259ca91248190b5d25c,14,36),(0x11d643bf357ee7fe4ee,14,38),(0x85e650c84f463c916d4,14,48),(0x1145911a8c3170733c34,14,50),(0x2388b4f9419736bfbee,16,44),(0x1414a7e855334214165c,18,18),(0x5dc1327acdba677fefa2,18,53),(0x186f1386d04439a1f58,19,44),(0x4c39ac8cb20205671d8,21,25),(0x1947543e33f5bb242ffc,21,50),(0x148885deebcf5bed5f2c,21,53),(0x58431caee68d4fc5cc2,21,54),(0x88ba913e95c751da34c,22,25),(0x20598237b22a67066e,22,38),(0x3d15904d0a29f7c1b03c,22,50),(0x3832295436205df0028,23,29),(0x3594dd48bf6b78740944,23,54),(0x337266121aac744906c,24,32),(0x74d25280a0c12704fa8,25,25),(0x414bc707fb880b631c4,25,35),(0x18a73bfa8028e8683d0,25,43),(0x79e59131d0a3cb3a6a8,25,54),(0xb5f9cbc59ff4e86e1e,26,44),(0x17e20903a1db8bc9b9fe,27,54),(0x2911c1a3660d6c8406,28,44),(0x1084b4bde65b0994b54,28,53),(0x74d97d20994094f88cc,29,29),(0x1ccf767a2abe0826db1c,29,36),(0x103fdc56cae6262187c,29,38),(0x16206459a05ec7efa6ae,29,50),(0x8caaabc28b4db34a448,29,51),(0x75d051627574df4b32,30,44),(0x5e59cf2d0e8c94bb9c,31,43),(0x2a029c692f51c9b92d6,31,45),(0xd497b6f5535dabb8130,31,54),(0x2d9195f8c95ae0b93a,32,44),(0x51599ecbb287869c006,32,48),(0x3ad3af677edc787ed3aa,32,50),(0x3205bc84f93c1dd5e32,32,53),(0x2222eb689e3250b996a,35,44),(0x7f991d63443939eebd76,35,48),(0x2e5e94ceb5457b210e,38,38),(0x158e7494b11ec88457,38,43),(0x8785e73360cad48e6b,38,44),(0x5d8af1085e0d8e64150,38,54),(0x2010c23cb8b717d45b,41,44),(0x1341dfc7d2fe7c9a3,43,43),(0x231d8e0815ec10d776a,43,48),(0x30007006a64ddd285b9,43,50),(0xe75d8fe3952cd926df,43,51),(0x20c85856c0d247a7fc2,43,53),(0x3852555b1ad804fca03,43,54),(0x441de84fb46570395e,44,44),(0x4fd7511bbc60755c3d9,44,49),(0x63bf1cf644dc16e986e,44,52),(0x11acda842968faae898c,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t242 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N242

namespace W113Vega13.C12.N246
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t246.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x39d202974e26f33e6f80,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x2b79c1a1692146bd2260,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x6df227d8166cedbc6760,0x10110102100,[.raw 2 0x3dd77df 6 0x12e02013302]⟩,⟨2,0x47a201c4eb191a7a0b60,0x210010000111,[.raw 2 0x3df7fd5 10 0x131020136020c020906]⟩,⟨2,0x74676aa120ef94fdac0,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020136020904]⟩,⟨2,0x100646a92460e4697660,0x200101111000,[.raw 2 0x3fdd57f 8 0x13602012f020904]⟩,⟨2,0xbfbe67a0220143a2a20,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1350223020c06012802]⟩,⟨2,0x16dc0ae109b693b0d1a0,0x1010110201100,[.raw 2 0x1dd7f5f 32 0x12d024b3605335031032c018c231a1d061c2019041318120211019609019b19]⟩,⟨2,0x4802f365525dd46ebe0,0x1200101111000,[.raw 2 0x1fdd57f 10 0x136020c040131020904]⟩,⟨2,0x228c28f6ee9c61de82c0,0x1100101211000,[.raw 2 0x17ddd7f 38 0x136020c0402ac31048d2e0c2c0a2b0b2a012603f4236e1d141c78190a18781607e80906b91b]⟩,⟨2,0x7cfb364bd21b1b16a00,0x1001101111200,[.raw 2 0x1f5d57f 13 0x12c19280126320c1909013102]⟩,⟨2,0xcb44b6ad16d2ea82ee0,0x110010200110,[.raw 2 0x35f7fd7 10 0x1350223040128020c04]⟩,⟨2,0x1018a38afc594b000440,0x101101210001,[.raw 2 0x375ddfd 13 0x1936012b012a32091909013402]⟩,⟨2,0x55b4634ab8f9f436560,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x5a82c3131044f72ac60,0x211010000111,[.raw 2 0x3d77fd5 10 0x1310209040136020c04]⟩,⟨2,0x38085f5dc4b776ea520,0x110210000110,[.raw 2 0x35f7fd7 8 0x135020128020c04]⟩,⟨2,0xd8d8b4fa68232b86c00,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩,⟨2,0x1ffbc24d4b9c4ba9e8a0,0x1101001210011,[.raw 2 0x177ddf5 23 0x533022c78230220021a1c131412020e160d7d13012e02]⟩,⟨2,0x22c8fdc252231e645840,0x1010010201110,[.raw 2 0x1df7f57 13 0x134021936012b012a32091909]⟩,⟨2,0x2bb0b595dbc068a2bf80,0x100101121000,[.raw 2 0x37dd77f 27 0x13602102c332b032913261e211e1a02de1401be0e01a00d06eb13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t246.length) := [(0x102b202bb111afdc980,6,38),(0x656bcacfe9ac0007e200,13,14),(0x5cca2bc6d268f9d36c80,13,22),(0x270ada6641de9ba32540,13,23),(0x182cc5e55382180ec80,13,29),(0x6e40aa4042afe3da81c0,13,31),(0x38608d95567e6bde0980,13,33),(0x753a602d14845ad5400,13,38),(0xffca717c217d375d82,13,43),(0x10dd9511eff01c27a740,13,44),(0x41925e7bf6369c1a280,14,27),(0x1c5292a4a8e73bb1500,14,38),(0x9e78e5a18b697fe4d50,14,44),(0x66ddc3eb08e15326b2,15,43),(0x9c10902d5f8e471ff460,15,51),(0xbb94e8ae68751bfb000,16,44),(0x2d6c5957b3f6af08c4c0,17,29),(0xf670db56809b9e9c5a0,17,44),(0x3803442ad2a943a4ba0,17,51),(0x7c42bc26763b48e47e60,17,54),(0x79201f8cf3f3bef23500,18,18),(0x33e302dac775350d6e0,18,44),(0xc1d25fc3808de90e600,18,54),(0x7ddcc9cb0dbd3c20430,19,44),(0x594491eb47882e530200,19,51),(0x42f4519ed418a5066800,20,20),(0x61547a0cedbdb0d58c0,20,22),(0x2ea0ddbb6588f9ac602,20,43),(0xd3101134021327d98e0,20,51),(0x4a99781487d293feee40,21,24),(0x2108cdc6bdbe4281d180,21,25),(0x1e81093af1580643e940,22,24),(0x1326a4b2c7a74eafe9c20,22,50),(0x26deaab43528730d7ac0,23,29),(0x2dd403e075cd000cac0,23,38),(0x1721f82a550b23b54bc0,24,32),(0xbb15fcde2723096c20,24,43),(0xf03366ea7c82ec05c420,24,52),(0x1ff6fccc639fa6a5b480,25,25),(0x8062e05570a467e7640,26,43),(0x1b577d0c86a01d679fe0,26,51),(0x4d3fe1109de5bf5d400,27,29),(0x1b2c24e1d0fa284d300,27,44),(0x6e4569605e308f242480,28,51),(0x1e09a6122693f01d1200,29,29),(0x266397de7ccf7ef15fc0,29,31),(0x5be2c1e39c71ef5e240,29,38),(0x1eb6f7b55445b54f520,29,41),(0x9a9a333ef8e3035ab0,29,44),(0x21b4cc1a5c8c6a1b4b2,30,43),(0x7e29899c3feaeec7b0,30,44),(0x13cab0a0f5edae89960,31,38),(0x67f2dd5eb2b529230f0,31,44),(0x186dda089ac2b6383520,31,46),(0x67380949272e3086480,31,49),(0x2d85e5c344b55c7920e0,31,52),(0x116224ed25f6e81cd6c80,32,50),(0x8930e4de22c0fe0cf440,32,53),(0x64da07bba9b050a3fa0,33,53),(0x154a90acb77bd77e420,38,38),(0x161b1d71d553a9b18d3,38,43),(0xbdc122263cacfc3fd8,38,44),(0x2a9c9eb5dd532a75190,39,43),(0xb820a9a66b46f0119b,41,43),(0x752b0da0dfd0f419480,41,51),(0x870e0544fadee6c9320,42,46),(0xf72764f2d64fe0e7a90,42,54),(0xa08269ee8c72af6a3b3,43,50),(0x4abd0645db0995863f3,43,52),(0x545d4d969985f058638,43,54),(0x3d636ecea0df0296388,44,48),(0x4544aa04bb020579478,44,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t246 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N246

namespace W113Vega13.C12.N247
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t247
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t247.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x80aee12741695491a0,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xbdcf0b5775bc9db8c8,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x2d1426f3de58c66e9c,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12e020533022c78230220021a1c131412020e160d7d13]⟩,⟨2,0x943624e449f40c064,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1350223020c06012802]⟩,⟨2,0xd44ff9bc0978a7e638,0x10110102100,[.raw 2 0x3dd77df 6 0x12e02013302]⟩,⟨2,0x1cded04aae55d06c58,0x110210000110,[.raw 2 0x35f7fd7 8 0x135020128020c04]⟩,⟨2,0x1382cf92bfd6e9abcc,0x1110210000110,[.raw 2 0x15f7fd7 8 0x135020c04012802]⟩,⟨2,0x3b2fa11f1aa5d36054,0x10110120100,[.raw 2 0x3dd77df 15 0x192e012c012b01290126190b013302]⟩,⟨2,0x1aa752ccd077935340,0x1101001012011,[.raw 2 0x177ddf5 6 0x13302012e02]⟩,⟨2,0x14e57407473b334aa8,0x1001101111200,[.raw 2 0x1f5d57f 13 0x12c19280126320c1909013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t247.length) := [(0x17d3662db3660ffe310,6,25),(0x4950c6ed9102990318,6,38),(0x1ced54fdc1e9dbf37f8,10,24),(0x3d5542b081c14fbc170,10,31),(0x17ed925b6db8a00dd4,10,38),(0x17f29211871d2145f4c,10,50),(0x4199e17a36304fe5a0,12,16),(0x7e404230e11dc1680,12,31),(0x572ad5f3cbc08ab4c0,12,48),(0x1914c9c37cb4ddafef0,13,40),(0xa3473ec1b567a4990,13,43),(0x14cca640c9a40006d2,13,44),(0x8b8149653df0559800,13,51),(0x1b9a1f5cbc8f5695bcc,13,54),(0x2fd21be4d3124c60c0,14,14),(0x937b61b5acffac260,14,43),(0xf0be37a1fe508c78,14,44),(0xd41216631def0a00ec,14,52),(0x543f54d0ed26c7976,15,44),(0x108f2a8f3a203190da,16,44),(0x667e5376bffc8afd0c,16,51),(0x142fec348bb8ee24f8,17,29),(0xfbdca99b7afa23d1e,17,44),(0xeec6e193258f6775c0,18,18),(0x9fd6eddac5614b0b20,18,29),(0x21daf09f40e4ffe4b90,18,34),(0xe3ffa930149794494,18,44),(0x92bd6bd87b1793589c,18,47),(0x5ff996965366f4bc4,19,44),(0x3283b7b1af7436a0e0,20,29),(0x17898a3c7ec3a0ca4,21,43),(0x4f34f905137b6e62c8,21,46),(0x604c2984443d6eeed0,21,50),(0x45f64b8e5c8bf57e10,21,53),(0x1a0ff1f5caf24d9e4,22,43),(0x21e4ec0b69afc3c938,22,51),(0x1536e3904b6e8b896d4,23,52),(0x12e024e9a347357230,24,29),(0x25cc6e3443ffa94368,24,35),(0x1495ff6bd1bfeefa5b0,24,52),(0x32949486b38ba9e108,25,25),(0xeb285fa7d666ee9820,26,35),(0xb631aad33289b547e,26,44),(0xd7619bd15834b3be28,27,35),(0x131a8760c1ea00af2,27,44),(0x101bbc052b3fec2f0,28,29),(0x11ebecdd11d6864e08,29,29),(0x29eef7be5e1d5ff1c8,29,32),(0xbfceecaf95850670c,29,50),(0xb946ed81353c1b9d84,29,51),(0x1722902cb298883a880,30,35),(0xc55253d48cdc2ec8,30,43),(0x15897f11cd90cdf9a,30,44),(0x98b6facd69f3619bc4,30,51),(0x24c2810844369f49cc,31,52),(0xdbaccb882248ab1c,32,43),(0x3ee2045a86a94ad6c0,32,49),(0x6af2cd9367502ea8d0,32,50),(0xf6024b758e6c17a994,32,51),(0x3d721c954f3c2d6dac8,32,53),(0x4e2f7072deb9685e90,35,38),(0xc38cf7f8551dd9680,35,43),(0x17bef12130567529ca4,35,48),(0x40d49ee97d1fb5a3b98,35,49),(0x167f18a49e4e49a30,38,38),(0x1b49ffd9b09b90e00,38,43),(0x3e9c3246eb5e7b758,38,52),(0x1f8ce0d4b6fdfbe968,38,54),(0x303edc7a60ff8f9fa,41,51),(0x1251c19c88de920ba,42,44),(0xaaf11bc4b2a4c67e,43,43),(0x1658bf9f827c71c1a0,43,46),(0x13e37905ac4419256,43,49),(0x14d57cead5fcc17054,43,52),(0xc5a408f1455e422f9,44,48),(0x386e9f157a8f0a290d,44,49),(0xec861993c63ac7ee0,45,54),(0x1d85490e9ad45c3d5c,47,54),(0x140387b6395b8129b1a,50,54),(0x13d1c3ef3e7329b0400,51,52),(0x6bafb3922d1fa689cf2,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t247 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N247

namespace W113Vega13.C12.N248
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t248.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1e9c2f84cc482912aa,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12e020533022c78230220021a1c131412020e160d7d13]⟩,⟨2,0x2ec670242d0388e87a,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x212ffe790dcc2cbcec,0x110010000112,[.raw 2 0x35f7fd7 35 0x13102058a3504f12d182c012b142101fa1d028e170a1514140a130284120a110ac619]⟩,⟨2,0x184281680ce6c26780,0x110010000211,[.raw 2 0x35f7ff5 35 0x13102058a3504f12d342c012b1c26142101fa1d028e170a1514140a13028e110ac619]⟩,⟨2,0x38aff79da6a072f8fc,0x10110102100,[.raw 2 0x3dd77df 6 0x12e02013302]⟩,⟨2,0xe77972798c8ef5542,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩,⟨2,0x3f1b7bf2a2b5d59d2,0x110110002110,[.raw 2 0x35d7fd7 6 0x13202013502]⟩,⟨2,0x1b07c6094dedcb1d8,0x111010000211,[.raw 2 0x3577ff5 15 0x1310209041935012c012632241909]⟩,⟨2,0xcb049a10cf4312f6,0x110110020110,[.raw 2 0x35d7fd7 15 0x1932012c012b01290126190b013502]⟩,⟨2,0x81c81f0f3b98b9414,0x1001101111200,[.raw 2 0x1f5d57f 35 0x58a3504f12d342c012b1c26142101fa1d028e170a1514140a13028e110ac619013102]⟩,⟨2,0x13659381472e542d4e,0x1100110101200,[.raw 2 0x17d777f 31 0x1300203f43503a92e212c0d2b10261e1f01e61d1e161e15460e640d04bf17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t248.length) := [(0x156c7337a0614ad278,13,14),(0x2954daa5011132af68,13,22),(0xc59f2300a16cc99b4,13,23),(0xbda49856ca2988758,13,24),(0x32a9c9793fc92ff0a8,13,31),(0x5155ebeb39b2d0b32,13,38),(0x37a0cc5b336fa1142,13,43),(0x98d27ce3158d4a3a8,13,44),(0x2a7cc0453c92455ee,13,46),(0x76ef088cb7cc49f87a,13,53),(0x23e65eba5915bbf58,14,22),(0x1311a06289cbd9130,14,38),(0x4ce2758d6860cf9e,14,43),(0x493f6b2942e2683ac,14,44),(0x17ba2208209cd283d2,14,52),(0x21dfaf58839735eb6,15,44),(0xbdb73a4425de68072,15,51),(0x1be043fe5a796678b4,16,29),(0x2457364426e24fe9e,16,44),(0x7823d23f09a2e6ce,16,51),(0x547b7b5515ab697ec,17,44),(0x3c15cc341463f480fc,18,18),(0xfa275ddd37322a8fc,18,29),(0x624c0c0dc0ef9c750c,18,34),(0x3c351c79c3ca9609c,18,44),(0x1d2e2124863780824,19,29),(0x6b63f43aec820a0e2,19,44),(0x12292d5842c5da458,20,20),(0x6f73b310143d8b050e,21,50),(0x5acde2b94ddd435b8,22,49),(0x28f3d54df2668c7de4,22,50),(0x923ab4962521a7ea0,23,29),(0x144dbe43e9a9980dcc,23,52),(0x39a924891ce5da30bc,24,29),(0x6c4d22921367bff84,24,45),(0x1054c6ca10785143ea2,24,52),(0x69b4e47d1650cd4b96,24,53),(0x1e5c6ec8b5d65fdba4,25,25),(0x1f86ebfdee4ef0c90,25,38),(0x4c1b27cf1045554458,25,53),(0x2603f1588361101a0,26,44),(0x1213d55302b5d58940,26,51),(0x1addb38e98486fe850,27,35),(0x192a8ff74f3adca6a,27,38),(0x4836cd6c48fd4f11a,27,52),(0x2aefe3e3990784b9c6,28,48),(0x4353eb1fd4b9d64112,28,49),(0x639399ddc72ba87094,28,51),(0x323c29d6dcda108724,29,29),(0x13cadeed589bcd8838,29,30),(0x239fdfb01eb8b0e92c,29,31),(0xee50e991fe728452c,29,33),(0x39c8d0dd73dea1970,29,38),(0x272c0301ff0cb907e,29,41),(0x23e65eba5915bbf58,30,32),(0x56208e13d82c58b3f4,30,35),(0x23cc4b2c409713e40,30,44),(0x5012eccf36eb243a24,30,53),(0xaee80c2b0552b2bcc4,31,52),(0x422c7ab0a8026fa984,31,53),(0x1cca369be7679533b6,32,48),(0x6dbebd1c6f22cd2ec6,32,50),(0x14f83689f54371937c,33,50),(0xbef87b93f6c098340,33,51),(0x875ff7d1cad341d8,35,42),(0xa816c722b7b6fde4,38,38),(0x8fd608c5473ff9cc,38,43),(0x798032d700a32c3f,38,44),(0x3da7e064035646d47,38,53),(0x134020424de90af81,41,46),(0x12e24e88c877564954,41,53),(0x14c82da569159ad39,42,46),(0x6660b12c53d3d2e71,42,49),(0x7b03ef48a7014c3,43,43),(0x8d32e74191d4623f,43,47),(0xc3b2152dc32a9c512,43,49),(0xb50873956f391206,43,50),(0x187cee47729b4c4c7,43,51),(0x4ce7c598174210103,43,52),(0x7bb1b81861349820e,44,48),(0xdb20db70a92276449,44,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t248 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N248

namespace W113Vega13.C12.N249
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t249.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x18b9766b0e08abf991c2,0x10120101100,[.raw 2 0x3ddf75f 30 0x12e024b344633193214314b30022c01260a1f021a301908183c0d01dc19]⟩,⟨2,0x50dfb44c9d99fa0b802,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x12d0201fa347d331932072c022903f42301c822281e1e1d141c321902f717]⟩,⟨2,0x12d254a9a7afe23cd0d0,0x10110102100,[.raw 2 0x3dd77df 6 0x12e02013302]⟩,⟨2,0xbfcd5984c84be217310,0x10110120100,[.raw 2 0x3dd77df 15 0x192e012c012b01290126190b013302]⟩,⟨2,0x25223282f865ebe8989c,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0xe978f058fa330cdf9fe,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩,⟨2,0x69a64c1469b1824bb00,0x1101021010011,[.raw 2 0x177ddf5 30 0x4b344633193214314b30022c01260a1f021a301908183c0d01dc19012e02]⟩,⟨2,0x646d29d0cb0cc7d88d6,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xa1fe3f978c6305999a,0x101201011001,[.raw 2 0x377dd7d 13 0x134020304192d012c01291907]⟩,⟨2,0xed2fb380ef58d808fda,0x1210010101110,[.raw 2 0x1df7757 10 0x1320223020c06013402]⟩,⟨2,0x85c5d93dbff63148efa,0x10210100110,[.raw 2 0x3df77d7 15 0x192e012c0129190701340133012d06]⟩,⟨2,0x941eb2b39e660b2c14,0x210010101110,[.raw 2 0x3df7757 10 0x1320223040134020c04]⟩,⟨2,0x9238de0f8ae7d27c44a,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x2f14cfbbbcd21797908,0x1001101111200,[.raw 2 0x1f5d57f 13 0x12c19280126320c1909013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t249.length) := [(0x9da8da0e4aa3bcb8fcc,3,38),(0x11e09104cdfcc0a0254,3,43),(0xdb4f62a2a10064a28ec,6,13),(0x14445f7548d26267f2a,6,38),(0x4896f98de75165a026c,6,41),(0x24bbd8e668d83984f228,10,24),(0x492e60f8c4180f59c204,10,31),(0x919bdb43299d7c24f42,10,38),(0x23926e4076e8a8ad5bd0,13,14),(0x1c044521493151d221a0,13,21),(0x5236800f879fec80210,13,38),(0x204092b738bf2886325e,13,40),(0x3b6ae2d41ae25d006ba,13,43),(0x176b004f9ae8faac152,13,44),(0x2c6a39f4c58afc30d6fa,13,51),(0x29a3f6848d568678bec,14,44),(0x1ad4ab7084da361e2184,14,49),(0xa9c8cf7a11ba8cc606,15,44),(0x30479d5d4aac8c103d8,15,51),(0x1ede264e1dc3ed2e33fe,16,45),(0x25208def545e63794158,18,18),(0x2afd910525c01be2bde,18,44),(0x3e3d58f3e4a67b39ade,19,44),(0x5d675dc7c1247c244b8,21,24),(0x37371a6af9fac1ac90,21,25),(0xace058c2953e9ff796,21,38),(0x351509844fb44fab3526,21,46),(0x389bae18e76e8f18e018,21,50),(0x1418d816e6ed7380853c,21,52),(0xb516cfa53514293576,22,43),(0x793882bead3875754ec,22,52),(0xe8d34f480b88c155768,23,35),(0x51af416d880bdceed548,24,45),(0xea2e031c0d19cab8d34,25,25),(0xd76e2151fd0ba6d60598,25,35),(0x2164d0a418fbb960a4,25,38),(0x2230f4c524f33be72cd6,25,40),(0x115b29197303a394aa98,26,35),(0x232c3b7a9dbd87f5586,26,44),(0x14b2e95ccebb9d35a1f8,26,51),(0x39ef426db528e79178c0,27,35),(0x11c43aafffae05b5cde,27,44),(0x1a5dc5de341204fff0b2,28,51),(0x2e6ab90822c5c5709b46,28,52),(0xc347f39703ee0e676d8,30,35),(0x3613b1ec2b624c604e8,30,44),(0x203dd5badc9e74d0a308,30,51),(0x32afb24aa25011bee1f4,31,35),(0x2a4c544407ea4f97a13a,31,45),(0x2c0f0c3ed65f20676642,31,46),(0x1fa49fff33402f61ca,32,43),(0x123944092d9feaea67ee,32,48),(0x14ed847bdcef7226279e,32,49),(0x3764caf3e4384b634da0,32,50),(0x67f02b9a7ccd09eb6ee8,32,52),(0x152a234a10726af09b52,33,51),(0xe3c97d9da272516dd88,35,38),(0xa063f2d60d815a76992,35,43),(0x297d10be643ca4c857b9c,35,48),(0x2940eee182e92b70e2,38,38),(0x57cd820d5b8d747447,38,43),(0xe1afa5cf1d214debe2,38,44),(0x5f469b35c2f033dd0bf,38,46),(0x9a3fe256cb5dd9542cf,41,45),(0x75f61571c025d29d200,41,46),(0x867e3e5206310186fbf,41,51),(0x869736538e6a173c930,41,52),(0x4569593e45048ccb83,42,44),(0xb5e80c0733e30e42c3,42,52),(0xef1d19099c865c85e,43,43),(0x4c0c816366b9338a95,43,44),(0xda2e0263acae8b27ec,43,45),(0x48ec366070a09ed8033,43,47),(0x531153ea1a9b6a4f2cd,43,50),(0xe1c5914f89b3646a2,43,51),(0x852c5f0da48d15dd558,44,49),(0x3710ad512cb026e4ba99,45,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t249 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N249

namespace W113Vega13.C12.N252
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t252.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2305d7e9f3a18a5e58d29e,0x10210101100,[.raw 2 0x3df775f 13 0x12e021934012c0129320c1909]⟩,⟨2,0x366ab1f1ba8374f1d98f8,0x10120101100,[.raw 2 0x3ddf75f 28 0x12e02039034039030102c01260a1f0a1a01a0190a1302ca0d06b913]⟩,⟨2,0x5f764d9f83f0cb2aaf57ee,0x10110101200,[.raw 2 0x3dd777f 28 0x12e021d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13]⟩,⟨2,0x2d81778da012f8f1fc8310,0x1101021010011,[.raw 2 0x177ddf5 28 0x39034039030102c01260a1f0a1a01a0190a1302ca0d06b913012e02]⟩,⟨2,0xdd0eb29f3d7d8936cffcc,0x1100110201100,[.raw 2 0x17d7f5f 25 0x1300205334132142e012c28273c230220181d0c0d32034115]⟩,⟨2,0x1e8cbfb8c53a416901126,0x1101201010011,[.raw 2 0x177ddf5 13 0x1934012c0129320c1909012e02]⟩,⟨2,0x33944205d704d25a92d1b0,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xde48dbd96d434f179f260,0x1110010001112,[.raw 2 0x15f7f57 17 0x12f02030419341932192e012c0129190b]⟩,⟨2,0x8ed84bcaf334479e15f32,0x110110000112,[.raw 2 0x35d7fd7 23 0x28311430012b2824081d0a1b0814021041110132020304]⟩,⟨2,0x4548af86b9fa9f1af35ac,0x110110001112,[.raw 2 0x35d7f57 21 0x143405330f31012b081f021b06140c102d11013202]⟩,⟨2,0x32c5cd12dd1e0272aacf7e,0x101201010011,[.raw 2 0x377ddf5 11 0x1934012c01291907012d02]⟩,⟨2,0x136fbcefaa668cdf3e5286,0x1010210100110,[.raw 2 0x1df77d7 11 0x192d012c01291907013402]⟩,⟨2,0x266585a0311a856d743084,0x1100110101200,[.raw 2 0x17d777f 35 0x1300201e13302f73201962e192d112c012b0826462114205a1d0a170a15500d03a91b]⟩,⟨2,0x1f7bcfb5e3687b508bf6e0,0x1010010100112,[.raw 2 0x1df77d7 10 0x132012f012706013402]⟩,⟨2,0x201e23f51fde59dc89cde0,0x1100101110200,[.raw 2 0x17dd5ff 31 0x3f43203f430152c012b0c2604a6246e205a1d14130a0e640d04a617013302]⟩,⟨2,0xcdd08bb532147b5f9240e,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x1c7a76470c5fa4255499c4,0x1001001111002,[.raw 2 0x1f7d57f 23 0x13202030428311430012b2824081d0a1b081402104111]⟩,⟨2,0x3794dacc2236134e655ae,0x1101110200,[.raw 2 0x3f5d5ff 19 0x19341932192e022c01290126190d012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t252.length) := [(0x73b121b40e33351d1e82bc,3,23),(0x18bcab6b957d1a2552d134,3,25),(0xb13a6d37f6ec19e918c064,3,26),(0x6ab01daa1bb4c0f85d8d8,3,38),(0x70772fd56400717d67076,3,42),(0x196646b4c904293dc3ba64,12,43),(0x124428b92d9b8d042843d4,13,14),(0x1bfca14022e8d6adc6bfcc,13,17),(0x2721899a59c0f2f8fbdad4,13,21),(0x28a3dc867f3deecd0843fc,13,22),(0x1c50b1fbfe44ab89c9cb78,13,23),(0x11e3630412b67c18ba8d44,13,26),(0x3161fed1f64e9d5fa964c4,13,28),(0x76719b341909896cefe4c4,13,31),(0x1bd3e6e78e1e9762eaf0ba,13,38),(0x7fdd06e1480a1e10c7950,13,43),(0xf7d020e7560a892338454,13,44),(0x133c510fa871d59b6f9c68,14,51),(0x5e4171aad1f73fad473b6,15,44),(0xf372198b1835354b240d0,16,24),(0xb04cc66e5c9720949256,16,44),(0x1df7362032e47fd496cf4,17,43),(0x8d39bdc2cc285589b0b74,17,44),(0x349a3e214be482bc9c6a74,18,18),(0x8397c1319924a32e28026,18,44),(0x378d1d7b154b0b5aac0dfa,19,52),(0x9ed3e384018e51d12c76c,20,24),(0x3c0b413c79fc44cd62695a,20,45),(0x22ccca8f030a351af4923c,22,24),(0x166d842618e94b8c6f0768,22,49),(0x6f6270805e3281207a0004,22,52),(0x29dd5b521caed580f06452,23,50),(0x4fad8e27f54eef63bc7f38,24,45),(0x147e7682439a23468e114e8,24,50),(0xab8e42d66558b41cac468,25,25),(0x1a7244c6ab2e45fdaf37280,25,35),(0x7adc6e0ed87eadce0f8be,26,44),(0x46667b540cb912fe7fe6dc,27,35),(0x41da2bf27e6283024996c,28,44),(0xbdcb38cb74262ba7a8020,28,48),(0xc58dea0f7ef63dce318f20,28,52),(0x4564f1129c55a3e2546f98,29,29),(0xed4baceba530643dbdecc,29,31),(0x2385b983a24bc02d6ec6e,29,42),(0x2d0b451a736f55b58e08c,30,44),(0x45bdfc9e018965e5be5608,30,50),(0x38d9c68dc8dba22f51d4e8,31,35),(0x37c655b3229169a965aa2c,31,50),(0x4f11f138ab8483d436e97c,32,36),(0x7c2aab8f89bc25500c0f6,32,38),(0x3b407e019936fd66ce91c,32,43),(0xbc6de1934f69931fd381e0,32,48),(0x10c96be72143ff754fcf872,32,52),(0x94611c80dd58a66f7061e,33,44),(0xb4dd79f05e8b041e55cd6,35,43),(0x1e6de98cede229141e7c51e,35,48),(0xa76595b0c39614465ef26,36,38),(0x7040160030a3e718863e,38,43),(0x110401baad25c1d30ca08,38,44),(0xdd0fe21b7d39891ab7c6,38,45),(0x14a31b0ba17ed136692ff7,38,46),(0x8f0edb3ef1f75a566a016,38,50),(0x5f28166dfa839950a220,41,44),(0x2b2297179c0d37a1dcff2c,41,50),(0x18510bf54ccb860ee5fed6,41,52),(0x269d7982762dd843c6a5e,42,44),(0xc8b34a59d519528d1f650,42,46),(0x3a0d5cc897fd274a9be6,42,49),(0x125a3f85e551ebf92bfa31,43,47),(0x1b0dec6fa26d32ae16c6d,43,50),(0x17b235d08cf94a9b89a26e6,46,46),(0x2c72d012db78962a85661e,49,49),(0x17179d13d45a5a9d47f93b,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t252 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N252

namespace W113Vega13.C12.N253
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t253.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xdc2a7fa7c6776e2,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x6b77a05d375b8c,0x110010000112,[.raw 2 0x35f7fd7 23 0x131021e32192d012c02210a1d0c1702140c1232033c13]⟩,⟨2,0xdbad0d87bd8f508,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x38fc822f9eae2ce,0x110010001211,[.raw 2 0x35f7f75 27 0x1310203044b32192d042c012a03263224141d0a180a170a116415]⟩,⟨2,0x31a7975d1ee0aec,0x1010010200110,[.raw 2 0x1df7fd7 8 0x134020128020b04]⟩,⟨2,0x14c9be674e93c2c,0x110110201110,[.raw 2 0x35d7f57 19 0x5310a22041e021d021802100a030f0f013202]⟩,⟨2,0x6927cc48ed40cc,0x110110000112,[.raw 2 0x35d7fd7 23 0x28311430012b2824081d0a1b0814021041110132020304]⟩,⟨2,0x58583f89abda8e8,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩,⟨2,0x738ce2d09ce961a,0x1100110101200,[.raw 2 0x17d777f 35 0x1300201e13302f73201962e192d112c012b0826462114205a1d0a170a15500d03a91b]⟩,⟨2,0x4791833a4cd9fca,0x1001101110200,[.raw 2 0x1f5d5ff 27 0x4b32192d042c012a03263224141d0a180a170a1164150131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t253.length) := [(0xb9090f3df07a88c,3,17),(0xbbe75cf63dc6848,3,19),(0x392769fee6329fd8,3,23),(0x29010cd6e307a42c,3,24),(0xb761cdac80965a0,3,25),(0x1fd21b278f532e4c,3,26),(0x435ebc17cec470cc,3,27),(0x204d657d86b14f78,3,30),(0x2efdb4228e70292,3,38),(0x4d4260052c99c70,3,43),(0x1af85bc728a575e,6,38),(0x81478ca7d0de878,7,32),(0x174e151a8c9527e,7,38),(0x116dd4fda3cd545c,11,18),(0x1308e753fb4ff86,11,43),(0x121aaf813cf2ffa0,12,24),(0x2dd6963aa22de8e,12,43),(0x1c5095de936a954,13,13),(0x8e4da0235938f88,13,21),(0xc511cdd4b6235c0,13,23),(0x13335d681ec9f48,13,31),(0xf17a82644c96f6,13,38),(0xa11948029bacc6,13,43),(0x1e03ae714fec73a,13,44),(0x7489f283c40d6c2,13,45),(0x46c976ac708a752,13,46),(0xac8887c6c850a18,13,50),(0xd0224cf637b251c,13,51),(0x2014f4e24747d8a,14,44),(0xb9f01d3fc736b4,15,44),(0xae72b07d3ecc,16,43),(0x5e93496cbc3f84,16,44),(0x2a96b9c8ecc0be0,16,51),(0xe9cc80abd8d7a12,18,48),(0x21550ac1707fb18,19,44),(0x7d1171c8ac1c00,21,29),(0x5d488450e30056a,23,29),(0x255bdc7d57f5ab4,23,52),(0x2a98cfc0c10b710,24,29),(0xe6107cd4ef5554,24,44),(0x64eac2b5a6643fc,24,45),(0x26bbf7e3476d72ca,24,50),(0x21ed2b0f52edbec6,24,52),(0x3aa105029179a44,25,25),(0x13f43eb365265d4,25,29),(0x2b83ec8ab5ef48,25,38),(0x338f29512e9e8ad4,25,50),(0xc47170560f6e81e,28,29),(0x162963dd2dde39da,28,48),(0x4473ebe25137f28,29,32),(0x1271e8e698a123e,29,38),(0xd9dbe2a2d98eedf,29,40),(0x43a7891f8f749a,29,41),(0xc384b80be41bc6,29,42),(0xe5d08c3f64ba5e,29,43),(0x6a5ccffd3358ad,29,44),(0xcd0a855f8eef1d2,29,50),(0x3df4946f8af2d94,31,35),(0xc2351b8fadcdfe6,31,50),(0x1980725dbec004a4,31,52),(0xa48d28d1427648a,32,49),(0xa8f2f98e8777c8,33,44),(0x2556b4e3b19b04,38,38),(0x14b61960a242b8,38,43),(0x2a4c1b1027a39c,38,44),(0x79b9f01879fe55,38,51),(0x19b867d0c4314d,41,44),(0x12e059c36935849,43,47),(0xe0dc75119ab340,43,48),(0xf8b12090bd3a2,44,44),(0x47ac057531d459,44,47),(0x32f4e8acd1d4bd2,44,48),(0x31138790d8a00f20,45,46),(0x855e56182335a82,45,51),(0x4736e697da19a8c6,46,52),(0x10872f1f7e8b0d8f,47,51),(0x6dfdce48271a5177,48,50),(0x1e584c4e73282fbf,49,49),(0x17da9019b79d6987,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t253 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N253

namespace W113Vega13.C12.N255
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t255
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t255.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x73df0b5cf89fe809290,0x1020110101100,[.raw 2 0x1fd775f 8 0x12d020134020904]⟩,⟨2,0xab33991fec1262ec100,0x1000110120100,[.raw 2 0x1fd77df 32 0x6433192f642e032c032b012a32240a1932180a0e140d01961701340209020306]⟩,⟨2,0x3a2842fb626ad05f940,0x1001110120100,[.raw 2 0x1f577df 21 0x32c032b022a02290226192532187d0f0134020304]⟩,⟨2,0x37e4a70b92f0de00b00,0x1001110121100,[.raw 2 0x1f5775f 24 0x12a0229032614210a1f1e1a66180a140a12029813013402]⟩,⟨2,0x10021e130bfc75e04f0,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0xcf056d7728b06966250,0x20110101100,[.raw 2 0x3fd775f 10 0x12e020134020c020906]⟩,⟨2,0x108a46a9f7657b132eb0,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x7d2b7bc480bd884a10,0x1120001010011,[.raw 2 0x17fddf5 10 0x134020c04012e020904]⟩,⟨2,0x297cfd50e298f1089b0,0x1101001210011,[.raw 2 0x177ddf5 27 0x72c02de230420021e041a02164c134812020e4a0d02ed15012e02]⟩,⟨2,0x87c0ef1e61fb29d520,0x110110001112,[.raw 2 0x35d7f57 25 0x19311930012b0c1f0c1d021802160814021032033715013202]⟩,⟨2,0x209a1b50b30f9d8bd90,0x1001101111002,[.raw 2 0x1f5d57f 23 0x1e32192d012c02210a1d0c1702140c1232033c13013102]⟩,⟨2,0x380c15d0b1404e4f0f0,0x1101001210001,[.raw 2 0x177ddfd 8 0x132020b04012702]⟩,⟨2,0x1ab41500c5487f3a2c0,0x1200101110000,[.raw 2 0x1fdd5ff 10 0x1330201310209020306]⟩,⟨2,0x7c73445b2221238a480,0x1001001110002,[.raw 2 0x1f7d5ff 25 0x1320219311930012b0c1f0c1d021802160814021032033715]⟩,⟨2,0x2d3ad24543e8c7b8650,0x121001010011,[.raw 2 0x377ddf5 8 0x134020904012d02]⟩,⟨2,0xa2082e6c0e69c57ebd0,0x110001020011,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x15baa8d1aff38d22b70,0x1000101110200,[.raw 2 0x1fdd5ff 17 0x1932012c01263224190901310209020306]⟩,⟨2,0x7dc74ea14c099c278e0,0x210010001111,[.raw 2 0x3df7f55 10 0x1310203040133020904]⟩,⟨2,0x1475cb129267f2b1c20,0x110010001211,[.raw 2 0x35f7f75 35 0x1310203047d3303a93202ac2d1c2c022b042a1026018c1d1e1b32185a174611058a19]⟩,⟨2,0xf9e659f528649d0be0,0x111010001211,[.raw 2 0x3577f75 17 0x13102090203061932012c012632241909]⟩,⟨2,0x1b733b6886497527c00,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t255.length) := [(0x70272da9e57c335c860,3,41),(0x78ff579e04eda7af520,7,38),(0x1b798ded8babf92eed20,13,14),(0x18c5731c9f31a5bf2f0,13,40),(0x22f1c01cf3082f3aa90,13,43),(0x1b05ae04cc6d32062360,13,50),(0x302e4cdb3aea92f10c0,14,25),(0x82d6671d311befef0,14,43),(0x21f11462be77bc4719a,14,44),(0x1d033f39cc970be31ea,15,44),(0x4ab2fdc4430dd989dc0,15,48),(0x5abd9ea5e2d50cf4da0,16,18),(0x1af5e595e39dbeae4e0,16,28),(0x1b78617fdb1fe82af00,16,34),(0xb3ceef1c870588c140,17,51),(0x9d4aeb17c52722a3800,18,18),(0xba2ff4f9bf4a1e8ec0,18,19),(0xb95f6e601e540516800,18,29),(0x23cf570807d8889e1780,18,51),(0x16fd47d902f87abee60,21,24),(0x4b1ae3fb4791e362e60,22,24),(0x24e8a368c74d790ce20,22,31),(0x1b6cd336d9991c3b4bd0,22,48),(0xb17f92f0d34ec5476c0,23,25),(0x1625c3fd7652929620,23,38),(0x1a788d1c5d120f9244f0,23,49),(0x22576bdcd7bf463cec0,24,25),(0x157f412c7506a4d9360,24,44),(0x3a18e67603982e6abfc0,24,50),(0x13808dc017fa4ab8e0,25,31),(0x192c5803315446f4d0,25,38),(0xd964fef8f5d57211ac0,27,50),(0x49a7d2df3c1a917c480,28,29),(0x78c3cb81fa26d5b54c0,28,51),(0x18a3951cc8fed67e5980,29,29),(0x64bf18718e3aa43cd0,29,42),(0x1d709815343d669bc450,29,52),(0x82bfe5952b71899360,31,35),(0xe1a3a3c8b1d9a24630,31,38),(0xf5ec6447a1bac00630,31,44),(0xc665e5bfbece7c4d90,31,46),(0x8adab6264c3f8dd470,31,52),(0x107c5d88a5487411740,32,48),(0x5291fb6466f2300cf80,33,52),(0x747132dfdeecd3e9470,35,41),(0x26b1e5e7aae8f41e18,38,38),(0x214353ee8e07183358,38,43),(0x304cb9587bd9ca38cb,38,44),(0x3564b38a18f9e8a45b0,38,46),(0x72fda4736f003a237f8,38,48),(0x472b552c61c9f7fbfc,41,44),(0x6607789aea048457028,41,46),(0x18b06dc2ef5741391a8,41,48),(0xa64fa39032f0dc9b58,41,49),(0x4e634d4761c23803758,41,50),(0x39a90a892fea0c01d4,42,44),(0x325698b70c742995768,42,46),(0x3fe2ea22a0eb597aa20,42,48),(0x11df37bb77f2e5f5c60,42,49),(0x47efc23dd43219e70,43,43),(0x26e8eba6a146495abc,43,44),(0x32d42874dc26f749fe0,43,45),(0x92d8d34f21092e0af0,43,46),(0x8255baa3196e255aa18,43,48),(0x14d951ff7cf85da9440,43,49),(0x511e71487401d55c98,43,50),(0x894c4c98d6c810b058,43,51),(0x2ac500390cc79afacc,44,44),(0x6af161e8c9e594db57,44,47),(0x4ae3b23fca886c195e8,44,48),(0x3e7d848176890dc2eb0,44,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t255 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N255

namespace W113Vega13.C12.N256
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t256.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1ad78e45ae5fc9fe6bc,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x6c66c59dcdb69bae6f04,0x1001210101100,[.raw 2 0x1f7775f 34 0x1340264334b324b314b2e042c012b01fa2432230a1f5a1d280d320a02de0301fa1b]⟩,⟨2,0x2b7e0d8ba3350a9b3384,0x1100110200100,[.raw 2 0x17d7fdf 32 0x13401330131063232192e012c192732230220161d021902160a0d01a0033717]⟩,⟨2,0x665d9e39c3c6966a7a40,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xf79fbedeecda28e0572,0x1101001210011,[.raw 2 0x177ddf5 27 0x72c02de230420021e041a02164c134812020e4a0d02ed15012e02]⟩,⟨2,0xc47b63da117ef18e0da,0x110110200110,[.raw 2 0x35d7fd7 36 0x323301af313230642e082c06290226322501fa223c1e321d1e180a1002f71b0132020304]⟩,⟨2,0x2f85331ceb654d8ad674,0x1001101110200,[.raw 2 0x1f5d5ff 35 0x4b347d3303a93202ac2d222c052b072a162601aa1d14187817461105d5190131020304]⟩,⟨2,0x84870c48b4ff74a4e316,0x10110101200,[.raw 2 0x3dd777f 28 0x12e021d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13]⟩,⟨2,0x1674ccbe42c9692013f0,0x1100110100200,[.raw 2 0x17d77ff 32 0x134013301310664324b2e062c022b03260a1f281d0a160a0e140d02de036417]⟩,⟨2,0x3a6170b7aef0752dae,0x110110001112,[.raw 2 0x35d7f57 25 0x2d343731022b181f161d041802160212161064036e15013202]⟩,⟨2,0xc26ec84222a6aad274e,0x1200101111000,[.raw 2 0x1fdd57f 10 0x1330203040131020904]⟩,⟨2,0x18aa91aac68c41100566,0x110010001211,[.raw 2 0x35f7f75 35 0x1310203044b347d3303a93202ac2d222c052b072a162601aa1d14187817461105d519]⟩,⟨2,0x1b6db18193727808dbb4,0x210010001111,[.raw 2 0x3df7f55 10 0x1310203040133020904]⟩,⟨2,0x45054c3ecf9d48757030,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t256.length) := [(0x28be2cf57df7aca376bc8,3,25),(0xb42af8088797c5b29a84,3,26),(0x3a159354a66320a328cbc,3,33),(0x391f592a705f826f9fa4,3,38),(0x47c7e6944dc726d7288a,3,41),(0x527c396c63bbf8539062,3,42),(0x6492d057f7920dfd7c38,3,43),(0x32cf5f6034943b9972c4,10,43),(0xa03f9492148d030ed174,13,14),(0x64a44d54bae2f0e8f538,13,22),(0x94d87def91505bf6f00,13,23),(0x18dacf5502bde171a750,13,25),(0x1ad5b4edd13e4717f036,13,38),(0x148acf0a61064c0e143ea,13,40),(0x865270c1d44f06f2cd0,13,43),(0xd113826da3dbae314f4,13,44),(0x47f202c722fbc6c3c7b8,13,46),(0x1150319fa6dab961762c2,13,50),(0x47828e1e85e5015fd312,13,52),(0xbb8281882ef3fbc72b6,14,44),(0xd6d50939d67db1435c2,15,44),(0x5612d6934b8c5a1c7d2,16,43),(0xb602c71e6ca1e39fa5c,16,52),(0x5bd288498796aef73f6a,17,51),(0x437b40dd8f403db54ca0,18,18),(0xb2c95c988e8a99ff50e0,18,34),(0xbe2a881f42bbf82b44a4,18,35),(0x2dc545e5a9d575f2eaa,18,44),(0x13813061cf79857ad272,19,44),(0x23f125f946b792cbb910,20,20),(0x16ec9844d246224d9bce,20,51),(0x28cb2c52027c529b6fac,20,52),(0x54a0f55e0150859624c,21,44),(0x9dc4d48e291631b1874,22,25),(0x183965482bb0c4fe935a,22,48),(0x13181e3f9229dbff7c8ec,22,52),(0x174a60053bfd69b5f49ec,23,50),(0xad8530ee771db37919a,24,38),(0x298042306b567aebc578,24,45),(0x1d43d2011a1d090e82b7c,24,50),(0x3986ba77ac41e9f151ac,25,25),(0x4168416279c70de1c0d0,25,35),(0x4d21658417a14f8a470,25,44),(0x12f97139c56069b470594,27,35),(0x1bd1ada8d3fc4d4c6132,27,50),(0x2b025e643eb107715e6c,28,29),(0x860f50f82a92eee0d190,28,49),(0x1b33884bd3894ede7e444,28,51),(0x7444725fb07a45fa2df0,29,29),(0xb554d88ffaf356f9c88,29,31),(0xc24c4f1556ab68936bbe,29,40),(0x736a7b4971f028b2f98,29,42),(0x355f8bfab54e417de0a,29,43),(0x1dabb2bc9c225527e13c,29,46),(0xb985a562c926d9c9ea62,29,50),(0x608235ad492ea6d6a1da,29,51),(0x33829ba6339411421974,31,32),(0x22cde6ae0daa8e620ebe,31,50),(0x234b411dcb6b656a40a,32,44),(0x6837f0f47cbd1680af4,33,44),(0x71b2e3a21f8d9a12010,35,43),(0x142787d377e35bf6d56e4,35,48),(0x1f15913973d8158a3d,38,38),(0x1864b908e9c2f662de9,38,44),(0x78b2c8711a5456514c1,38,46),(0xa245a20fd671c43ca9,38,48),(0x1039869a160e5ae796b6,38,51),(0xc0989a843a721ba365c,41,49),(0x16a654a6883cf2bf2c4f,41,50),(0x1584b9e326aceb8de77,42,44),(0x13f7efffe5f6c5fea0d6,42,49),(0x1a8d7f5b02a324eccf29,42,51),(0x17487f57c9d931694df,43,44),(0x1d14a5aaf05c9fd82c37,43,47),(0x120019fa3836ca3160a0,43,49),(0x276e26448f88293d5586,43,51),(0x1dc4292f966e9d5de11b,44,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t256 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N256

namespace W113Vega13.C12.N260
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t260
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t260.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x313d5825061a9c07423b0,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13302032c4623041d061c0a1922120a10140d78035513]⟩,⟨2,0xe4317efccef36b455bcc,0x10120100100,[.raw 2 0x3ddf7df 10 0x133020134020b020306]⟩,⟨2,0x9282aa79216af7a150470,0x10110100200,[.raw 2 0x3dd77ff 25 0x13302072c032b0a210a1a28122811280e280d02de0301c813]⟩,⟨2,0xde511f5f1e0070905dd2c,0x1100210101100,[.raw 2 0x17f775f 30 0x1300264344b323231642e4b2d042c012b0a1f781d0a16320a640301e119]⟩,⟨2,0x4caa98000f60fe6dd6860,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x48c812facfd2e116a6a0,0x1101201011011,[.raw 2 0x177dd75 30 0x2d342d3128302d2f022c021f241d021816120210020d01b4035f19013302]⟩,⟨2,0x2f19f4921ea0f366916c0,0x1100110201100,[.raw 2 0x17d7f5f 27 0x130023232192e012c192732230220161d021902160a0d32033717]⟩,⟨2,0x56f03828df0653092564,0x110110200110,[.raw 2 0x35d7fd7 31 0x1fa3301fa300b2c012904a6226e1e641d0a1b0a0f640d04a6150132020304]⟩,⟨2,0x3bf134aa00fafff503140,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13102012f02]⟩,⟨2,0x434ff8517565f009265b4,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩,⟨2,0x7162392a55fab25f8674c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013102]⟩,⟨2,0x1e94efea3785da9eb3bdc,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t260.length) := [(0x5c7a71bc636f28a19fdc50,3,26),(0x29d0129ddd92af2e667a40,3,33),(0x7327cfd866c39d0f082f4,3,38),(0xa461f84239252e082dfc0,3,41),(0x4889f4bdb9039b6886084,3,42),(0x179c22f224d4c5b25a9d0,9,41),(0x3c78aa10c3cc74280db0,10,27),(0x12784de73b69614e039e40,13,14),(0x5d105c7235a53f2d335d0,13,24),(0x30232236ccdba5a5a70b8,13,27),(0xb54487f329d1e1a93c4,13,38),(0x14f04a1f06daa6c1ac2f8,13,43),(0x1414dd84fdc7e46068ec60,13,46),(0x40cf5476cb87143fafc04,13,48),(0x48baced26f3ed3c7aa8,14,38),(0x2c5d59680c9e1e6a6f94,14,43),(0x3f2340fd03f04158cc0,14,44),(0x10480d9ac2ead14b8e808,14,47),(0xc640c99e8e40459f70f8,16,24),(0x97cf1f862400f1a0a960,16,43),(0x6b83948d3cc600e00ba64,16,48),(0x17a5e9c664dbb7e3f87e8,17,29),(0x56935d8ba41cc292395d8,18,18),(0x964f2665e43ce418d8678,18,29),(0x2d598cd2737ed7782c88,18,43),(0x217095bf62a7c51d40b90,19,44),(0xb35b1d49a320ea5c1c22,20,44),(0x7c5f20ea6464d0174062c,20,46),(0x8c49c3e48d427b0220014,20,51),(0x5ad40661b2a0141b5faa,21,44),(0x149ab6663ab45477c8560,22,22),(0xcf354467a42f51bad30,22,43),(0x744fae57a0662637e488,22,44),(0x1ff0e0098f57ab7741ba0,22,47),(0x53a218e207bb369451b0c,22,48),(0x46858d48ef7cd0f186ff8,22,52),(0x21adb5bbd836759c66588,23,35),(0xf61832e519377bac9a52,23,44),(0xc2291047f864325648e58,23,46),(0x2b6f3b9bb9e8248e6a3b70,23,49),(0x5159ceab57b89f7254820,23,50),(0x1f4b80ddacaaeb7f9ec10,24,32),(0x73ca6e74dd5426ab445a0,24,35),(0x34837dab3b8bf551c7670,24,45),(0x1128bca1669b83bc9ff590,24,47),(0x202ded935b18264f698ec8,24,50),(0x24b274dfb4cc7c6df2724,25,40),(0x67034c45cd784990f4cc4,25,49),(0xe3f2a48802a5d7aad10a0,25,52),(0x2c5d59680c9e1e6a6f94,26,43),(0x5382f511006f9844541e,26,44),(0x71dad8626f7742cf3d10,27,29),(0x4a299c43df4efce8a62b8,27,32),(0x17f333bd0c2f58c2e2eaa8,27,35),(0x922155f1dbe1704302924,27,50),(0xc24521896775c5d947890,28,29),(0xc83e010fc877a6c0e2090,29,29),(0x5b080919476c1aa1b0,29,42),(0x1bc29e7f4a4031a887ba8,29,44),(0x68806de53fee535491cdc,29,51),(0xab0ca7771f69707d66b0,31,32),(0x23e42ec960f0f5a8d6368,31,35),(0x4b9bd3dc9496ea76840fc,31,49),(0x4af3bea6990a4640404c,31,50),(0x8f021d778e3eedd44c80,32,43),(0x18681c0134c9e79b56f6c,32,52),(0x9e2d984b9c269e39edf4,33,44),(0x1c657e31ddbc7096b8844,35,43),(0x53437d882353459337a1e0,35,52),(0x190d046d4be1e54135cc,38,38),(0x697379a36f0c37e1682,38,43),(0x5650bdb4e93f04a1925f,38,44),(0x258507908dd719670ae6,38,46),(0x43c2861ba032c6b487f,41,44),(0x2df7222089806389741f4,41,46),(0x54002fc22d8e0efe919ba,41,50),(0xb32bd78c47c5001439a,42,44),(0x62be628158258abf90d4,43,47),(0x1316cccb39fb4c8b4e039e,48,50),(0x51d2447951bf7d91a6458,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t260 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N260

namespace W113Vega13.C12.N261
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t261
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t261.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xae319a8adb10e0808,0x20110101100,[.raw 2 0x3fd775f 27 0x12e0232342d3232312d2f022c0221121d021602122a0d50036417]⟩,⟨2,0x4448e674fe4270d770,0x20110100100,[.raw 2 0x3fd77df 28 0x1330232342d3232312d2f022c0221121d021602122a0d0298036417]⟩,⟨2,0x55cb176d955e984894,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x52acdd6977d61c22b4,0x1100110201100,[.raw 2 0x17d7f5f 27 0x130023232192e012c192732230220161d021902160a0d32033717]⟩,⟨2,0x16ab159a28ac406ab4,0x10110100200,[.raw 2 0x3dd77ff 25 0x13302072c032b0a210a1a28122811280e280d02de0301c813]⟩,⟨2,0xb1158bd47ad772a64,0x1121001010011,[.raw 2 0x177ddf5 27 0x32342d3232312d2f022c0221121d021602122a0d50036417012e02]⟩,⟨2,0x36642cc9d7b78862f4,0x110100200110,[.raw 2 0x35dffd7 15 0x1934012c0129190701320207020306]⟩,⟨2,0x109bb2a34d65ac821c,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13102012f02]⟩,⟨2,0x10a24dbb51419bdfcc,0x1101111200,[.raw 2 0x3f5d57f 11 0x12c192801261907012f02]⟩,⟨2,0x34d32a7ecdbb626a08,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013102]⟩,⟨2,0x42697e949fb30f138,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t261.length) := [(0x12bf839b6dbfa2e15d0,3,15),(0xabcf85b16ed21e3018,3,26),(0x10758ee95d2a98624a8,3,31),(0x27145bdd8b559a5efc,3,38),(0x175404e5a45d56988c,3,41),(0xb3464de416ddcd48d8,9,16),(0x8f2409b532a92fc0d0,13,14),(0x3430e523b6c46cde8,13,17),(0x23c1ac5fdfa6519da8,13,22),(0x62a2475e9abe9b6708,13,24),(0x46e988d4acfdfff7c0,13,31),(0x8d95d8e83851ff7a8,13,38),(0x2c56fe4990db4a810c,13,40),(0xcf63eb3660061712c,13,43),(0x18f7bb05fbf7bb8cc,13,44),(0x7120a511a7e7d2dd2c,13,49),(0xf0bc0138f5517aed00,13,52),(0x27900546421e26c358,14,16),(0xeb692e57c600b9d10,14,24),(0x25a3bfba3f83383a0,14,29),(0x221a1c94c8373819d0,14,31),(0x405a3751d142df688,14,33),(0x7d0dfeac7b76f166c,14,44),(0x111c2bc0150565256,15,43),(0x7b6de9ffc69403f74,15,46),(0x8f650f2655896cb34,16,43),(0x1650f9dde2d6570c68,16,44),(0x1da6c328525b3cf750,17,29),(0x302162c8a91227fa,17,44),(0x7b303d3b14c715e0a,18,44),(0x5f9a1a2a87f7b321e,19,44),(0x3f74443f87eed0450,20,20),(0x1258241c0f6b844e8,20,22),(0x25cb2568b16af6f14,20,44),(0x43a78d6b66189521c8,20,46),(0xf6b1ec91f47c1dab8,21,46),(0x3d97db82a7561ea7cc,21,51),(0x501fdf398bafc5f328,22,29),(0xc08c8805d5c58144,22,43),(0x6321c0fe4c25ebfe,22,44),(0xffeddb09dad1f9d22c,22,46),(0x160944655a8382c7690,23,49),(0x54f23408e7869299b4,23,50),(0x51cc685b975a54938,24,32),(0x1040f348e804746b6a0,24,50),(0x2bef28e2b08c860214,24,52),(0x1cd98fbd6eb7418110,25,25),(0xb4b63d49c673a22e30,25,51),(0x2b1b94c0e83fe6d66,26,43),(0x7c59433a3434bcf78,26,44),(0xa1f70e0195cfd85a28,27,35),(0x6d201c0b1de98c8a,27,43),(0x79a21f22fe656966,27,44),(0x31a409c1827fa5939c,27,52),(0x8b38df1984d20aec40,28,48),(0x7ccfd114dc36cb9310,29,29),(0x6bec496c786cdfb9a0,29,32),(0x2829cc46e95972ae,29,44),(0x15e0b5fc484bd97844,29,50),(0x192dc372b4459602000,29,52),(0xeee19f0bb03e0cb6,30,43),(0xbcc66a5bd56043e494,30,46),(0x35eb45075b00283c,31,38),(0x457d4de809bb1995c,31,43),(0x856faea96efcf010a0,31,49),(0x8b9de72798ee90c760,32,51),(0x671212b83a2fb8292,33,44),(0x12561f3fe4280ac610,35,48),(0xa4793bf2e12f0d3e,38,38),(0x3a9cd8f5b159b65c,38,43),(0x32fa0a4fc4333d7b3,38,44),(0x14583f47c077507032,38,46),(0x707efee260df69f94,38,48),(0x6bc37985fef02cd6c,41,46),(0x13236886cebd2f3b2,41,50),(0x13987e57c2f0721318,43,46),(0x133e309b2351e344a,43,48),(0x5256a45e7e5165fb5,43,52),(0xcf6acc5e91bb198dc4,48,50),(0x63d6422613f3b4f0efc,48,52),(0x7d124d02246572eb66,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t261 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N261

namespace W113Vega13.C12.N264
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t264.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xd2f2a8fdeca51ad84,0x10120101100,[.raw 2 0x3ddf75f 8 0x12e020135020b04]⟩,⟨2,0x1902eb5ff8e4f2e673a,0x10110102100,[.raw 2 0x3dd77df 6 0x12e02013302]⟩,⟨2,0x38e9f91bf45dcdbe486,0x1100210101100,[.raw 2 0x17f775f 30 0x1300264354b323231642e4b2d042c012b0a1f781d0a16320a640301e119]⟩,⟨2,0x2354167c8c6336a6c4,0x1100110201100,[.raw 2 0x17d7f5f 27 0x130023232192e012c192732230220161d021902160a0d32033717]⟩,⟨2,0x1729b89f54d83f6d010,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩,⟨2,0x18d2d9885fa2b966f68,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x9c33b343aa499e6,0x10110100120,[.raw 2 0x3dd77df 11 0x192e012c01291907013302]⟩,⟨2,0x7a86df33a1a054b266,0x10110120100,[.raw 2 0x3dd77df 15 0x192e012c012b01290126190b013302]⟩,⟨2,0x6fd5fc5f3474cc4bb6,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13102012f02]⟩,⟨2,0x76f2650ed21a681f18,0x1001201111000,[.raw 2 0x1f7d57f 8 0x131020134022404]⟩,⟨2,0xff36b8f389b3369aaa,0x10110100102,[.raw 2 0x3dd77df 11 0x192e012b012a1907013302]⟩,⟨2,0x363fe1d023bd122fc4,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0x92f25b8f3012def456,0x110210000111,[.raw 2 0x35f7fd5 8 0x134022404013102]⟩,⟨2,0xd3405db6250ef28dc4,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013102]⟩,⟨2,0x22fa64e267fb0e7ed8,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x375dd1f681174d01c0,0x1000101110200,[.raw 2 0x1fdd5ff 15 0x1932012c0126322419090134020304]⟩,⟨2,0x626346300159549476,0x111010001211,[.raw 2 0x3577f75 15 0x1340203041932012c012632241909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t264.length) := [(0x18ede99e08a0253ff0,3,38),(0x19df882c670fabb2f78,3,41),(0x174723d2cd9ab745d2,3,43),(0x36919d0b6e961281e70,13,14),(0xd3baa9e32e0698e180,13,24),(0x122d11e45d7665eff6,13,38),(0x28c2df03d56afc08c4,13,43),(0x1477cfe71fd3d32cf56,13,52),(0x1d5cdc9bcc8cfbdb00,14,31),(0x9194222f95c2f1b88,15,43),(0x24356495bef99ced50,15,44),(0x3041976f49de435346,16,43),(0x17a2e8adfaa35b3eb94,16,48),(0x7eeae29f575bf13288,17,29),(0x244902ddbd5077df1d8,18,29),(0x1004d869543f5a6935e,18,49),(0xfba9abe48925d549c4,19,50),(0x8db5da1743e30c6e74,20,22),(0x4907fb1dae5f5fccd4,20,44),(0xfb113704b8923e3ad0,21,48),(0x80f81afac58c90024f6,22,46),(0x1b6e1e581f8324593be,22,47),(0xd65d1329451501d450,22,48),(0x179e4417da86f9f2a28,22,51),(0x2657cc487ffea226878,22,53),(0x2b24021f05a33ab95d4,23,35),(0x30293912b909e52df3a,23,50),(0x159d3117fcba26df92,23,51),(0x11b1a305ae7b612c014,24,35),(0xf8b407a799429303e,24,44),(0x6398c94ba4ad3b361f2,24,45),(0x76d5f5bad79c795e070,24,50),(0x21f7cc8e756f841db4,25,40),(0x7f1ec68c6a65856c2,25,51),(0x54b809271623c7d93c6,25,53),(0x39ff93004d71385224c,26,51),(0x89c720d3109a64b3624,27,35),(0x38dc01563c815569e4,27,44),(0x1b9cb9c39b7089581ea,27,46),(0x2b1e88bd23154bc2fe8,28,29),(0x2f9bf59701c07eedce,28,44),(0x371c7387a03dc1e15a8,29,29),(0x2585616327eda03df2,29,42),(0x12ce2bd416d5b26656,29,52),(0xc08f1cc276a484b08,30,43),(0xc5c3793a5c0b750a4,30,44),(0xa5cc5635c0fe36bdf8,31,32),(0xff373ce492db32ea8,31,38),(0x3e0575064aedff97e18,31,46),(0xcaf69ce6027824a76,32,38),(0x29a5e39178cdf2eb32,32,43),(0x2aacbead24fe1275c6,32,44),(0x2db9a247389e653cb10,32,53),(0x3d6ae1a24b45ef0ca6,35,43),(0x5af20e9f50f214144,38,38),(0x1ca9b74309f25e7d6,38,43),(0xad4ab63abfb717202,38,44),(0xcc378d30c7e5c45710,38,46),(0xc30610703ece9981f,41,44),(0x2098af473ab45b174cc,41,46),(0x3b0514ada567582b2c,41,48),(0x1363d52bb04012519b7,41,50),(0x11b99a2b88cf3aacee,41,52),(0x878536c7b72058ec6,42,44),(0x6ce66ee3d447c6fd6,42,48),(0x52c1d1b7703782a66,43,44),(0x2db957173ef54aae78,43,46),(0x4b81f952891957c29d,43,47),(0xc7e921dcddf6ddc0,43,48),(0x556ac8b5ad29c76153,43,52),(0x56d07e3470a74e4a1,44,44),(0x156601ed94b8b56bef,44,46),(0x7aaf56df8e7dc1224fb,45,48),(0xa5d436679cc4883c3a,47,52),(0x21559a24b7715f31ed,48,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t264 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N264

namespace W113Vega13.C12.N265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x145c2175ce4265c9360,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩,⟨2,0x172576586880e422230,0x1121001010011,[.raw 2 0x177ddf5 25 0x19351e331e32052f192d012c02200c1d0214160d3c15012e02]⟩,⟨2,0x2635a749d6f657eb890,0x20110101100,[.raw 2 0x3fd775f 25 0x12e0219351e331e32052f192d012c02200c1d0214160d3c15]⟩,⟨2,0x825a68af85920d0310,0x10110102100,[.raw 2 0x3dd77df 6 0x12e02013302]⟩,⟨2,0x5dd54540dcdb66893c8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xc34539346ac42f9ec8,0x110110000112,[.raw 2 0x35d7fd7 10 0x1340224040132020304]⟩,⟨2,0x3cca8e36b100f72c338,0x1100110201100,[.raw 2 0x17d7f5f 27 0x130023232192e012c192732230220161d021902160a0d32033717]⟩,⟨2,0x1a4e9bea4c7caa44d88,0x110100200110,[.raw 2 0x35dffd7 15 0x1935012c0129190701320207020306]⟩,⟨2,0xd1f7396b9dffd06bd0,0x110100201100,[.raw 2 0x35dff5f 26 0x13502012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x51a60e1f91707de020,0x1100110101200,[.raw 2 0x17d777f 30 0x1300264324b3101af2e0c2c052b0226281d1e1c320e320d01c80301af17]⟩,⟨2,0x169fb795b65ab9c530,0x10110120100,[.raw 2 0x3dd77df 15 0x192e012c012b01290126190b013302]⟩,⟨2,0x28098a9ad4b8c4a570,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13102012f02]⟩,⟨2,0x142143324e7c6a843c0,0x1001201111000,[.raw 2 0x1f7d57f 8 0x131020134022404]⟩,⟨2,0xe9023c1efc9b21c030,0x1001101211000,[.raw 2 0x1f5dd7f 25 0x1310201c8357d34642f062b012a3223321e50190a1001fa13]⟩,⟨2,0x123d12591844d3bea60,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013102]⟩,⟨2,0x4e2547b7e799efd3c0,0x110210000111,[.raw 2 0x35f7fd5 8 0x134022404013102]⟩,⟨2,0x650fbbe50195d93120,0x1101111200,[.raw 2 0x3f5d57f 11 0x12c192801261907012f02]⟩,⟨2,0x8d41d21da5b2c51040,0x1000101110200,[.raw 2 0x1fdd5ff 15 0x1932012c0126322419090134020304]⟩,⟨2,0x16a939cef974ad433f8,0x10110100102,[.raw 2 0x3dd77df 11 0x192e012b012a1907013302]⟩,⟨2,0x82e2355fe5ca58b10,0x1000101110002,[.raw 2 0x1fdd5ff 10 0x1320224040134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t265.length) := [(0x529e599ae51a14e8fa,3,38),(0x1abdf02e32cb1ed7b0,3,41),(0x984eeff5c8cc27c00b0,13,14),(0xa9c0396b0e769ed0c0,13,22),(0x2e905d1e518cd60be70,13,24),(0xa3c685f74c9586cff8,13,38),(0xb4c668502ae0978d8c0,13,40),(0x99726ba3ddf848f4e4,13,43),(0xe5f7b0d34368b2f88c,13,44),(0x17057cdc74bcb18018,14,44),(0x372fb2d22464f73c02,15,43),(0xee13baec3c01cb9aa8,15,44),(0xf99ff334b2b94febff0,15,46),(0x49b97a0e8b625bb69b6,15,51),(0x5f5fdf805875ddc844,16,43),(0x1a7e72102012606ca4,16,44),(0x7d69c7d8d5915ea0332,16,51),(0x71824f7879e4cabea70,16,52),(0x4fff88b4caf83c7490,17,44),(0x15bd4433b2fd6f354c0,18,29),(0x1cc531694f70706de00,20,20),(0x5aca126ad537576cd8,20,45),(0xe689299be1a72b23e8,20,51),(0xf7d5a65c082f1213618,21,46),(0xe26f8c65a787523f0,22,29),(0x3b38672662e3b5b75a,22,43),(0x23ca39174938bbf9490,23,25),(0x4ca31fef63b7cf499c8,24,45),(0x13b683e88fa38df4d48,24,47),(0x113a2f040167f74f3628,24,50),(0x2ab2a46103f842b0970,25,40),(0x2427c4a1a4dd39e0840,25,50),(0x2ee5bb7292f3181c08,26,44),(0x1afc0949669658c18e0,26,51),(0x62d3365f6b02e21a60,27,35),(0x28b242b54d216612c8,27,44),(0x2e10f51bab1f1e88f58,28,29),(0x130425a0a44f5580798,28,48),(0x19ec13b70822eb3ff48,29,29),(0x5ff9ff7ae7710f4df08,29,32),(0x12823b5e2fa19529df8,29,33),(0x3f333291a2ea7cd594,29,42),(0x14c1ce09617a9d8724,29,43),(0xd3044e0ab147353a760,29,53),(0x2077b3c36220efaa74,30,44),(0xdc16c59fd17dc2c20a0,30,46),(0x1bc869de02d13b7d9c0,30,52),(0x4dd29e315a182b98340,31,35),(0x29b53e2e5d9e56e4f0,31,38),(0x372fb2d22464f73c02,31,43),(0x891e50ab5f3d143e1a8,32,48),(0x17aedef365da6807d0,33,44),(0xad38f769b76c26b18,38,38),(0x86ee56e82af7bd566,38,43),(0xc4fcb04470ab94a3a,38,44),(0x1ab1b0594fc17d0c7b,38,46),(0x5da89050bb3e0390cc,38,53),(0xffe5d8939b6429a37c,41,46),(0xcb28b5c5248445c44c,41,50),(0x238fd274a287479ae0,41,52),(0xdda174eb435be58e8,41,53),(0x18b2971670aead08f4,42,44),(0x36924542b379dbfe16,43,46),(0x499383ff1a8be49615,43,47),(0x225e19c3ceab82fb04,43,52),(0x6a1b7b54a397ae4418,43,53),(0x774d108d982f53a02,44,44),(0x345ff685d06ef8a9c2,44,52),(0x27a9079b2b9d5adb844,47,52),(0x10590c8e12e2e35ad110,48,50),(0x4097aa5531d00a96f7b0,48,53),(0x16f356cf2e6c4c38f880,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N265

namespace W113Vega13.C12.N267
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t267
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t267.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x520b81b0f7ba4195aebfa,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13102012f02]⟩,⟨2,0xc28ef8aee6ac8bb43a09e,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩,⟨2,0x199859d1275e87bdfbfc96,0x1100210101100,[.raw 2 0x17f775f 27 0x1300232354b341932642e032c022b501d0a190a16280e64037d17]⟩,⟨2,0x7b700bf81fe444aba4bbc,0x10110102100,[.raw 2 0x3dd77df 6 0x12e02013302]⟩,⟨2,0x2fa19aa233b76fb07f832,0x2000101111000,[.raw 2 0x3fdd57f 8 0x13402012f020904]⟩,⟨2,0xc2bc2bce2c52ac4e2772a,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x73bebf6a0a587fa68059a,0x10110120100,[.raw 2 0x3dd77df 15 0x192e012c012b01290126190b013302]⟩,⟨2,0x821ddaa742d59f9a3b320,0x10110100120,[.raw 2 0x3dd77df 11 0x192e012c01291907013302]⟩,⟨2,0xd4c0f2b6db044b08dcfba,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013102]⟩,⟨2,0x4da8b00f5f2fe85bcfe8,0x10110100102,[.raw 2 0x3dd77df 11 0x192e012b012a1907013302]⟩,⟨2,0x4c22bb45c78cc34ef08d6,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x28726943d4ad26f96cf54,0x1001110121000,[.raw 2 0x1f5777f 27 0x135021932192f032c022b32230a211e200a1f0a1d0a0e140d7d17]⟩,⟨2,0xaa1a37628cddf941cfe,0x11110101200,[.raw 2 0x3d5777f 37 0x12e02090405d53401c83302ac30322f272c292b7820141e501303860e500d05ee0b08b319]⟩,⟨2,0x113f7975f824786a0e418,0x1100001010211,[.raw 2 0x17fddf5 37 0x5d53401c83302ac30322f272c292b7820141e501303860e500d05ee0b08b319012e020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t267.length) := [(0x22ee8046c07498b11a3824,3,26),(0x1824da195b662d910e69a,3,38),(0x7a08e61e80039c0514648,3,41),(0x3512b71f98fd5c43a8e36,3,43),(0x3f5a26959b9414e3c9e5a,7,38),(0x68bdf426697cf4766603e,9,41),(0x2016ad93813a4ccf7f9654,13,14),(0x2a139a1c47b14f8e9c91c,13,24),(0xfb122a5a7f8efa8f5e58,13,43),(0x848ee6cfe5620f746c97c,14,22),(0xec8b0c6f288308e22ce4,14,26),(0x4fb4b2bc80b49ada5b54,14,38),(0x24a7ed9748473dbeb7c,15,43),(0x108982463de9d68ecdd36,16,43),(0xa5cfee1e174944f5baa6e,16,48),(0x35771f3dffe09fad4edcc,18,18),(0x18cedebc87f29872890050,18,29),(0x1d3a72e6446f653e6981bc,18,52),(0x181081c9c86d38504ff9c,19,44),(0x1aa6430f0c913da5a919e,20,44),(0x2b997a25fff8a49dd9b742,20,46),(0x12d4c3aea183104f590014,20,48),(0x13d9275083ab9dd248a86,21,44),(0x1d4d510095b93d3f1b58be,21,53),(0x1c35b8bd75672b6e6ca78,22,22),(0x885200514973ad8341928,22,24),(0x4cbd94a92d07700f20fc,22,43),(0x145caa3eaa3ec232f91cd0,22,46),(0xaadcd47532cabd5760660,22,48),(0x5fe873264f508399e5422,22,51),(0x4d8119688d6773a0e1b28,23,25),(0x22b28c4c4423b524feda,23,44),(0x7b84e0870e6c686f7ce24,23,50),(0x2f79add154a69ff4a84c80,23,52),(0xaadd48b567a465406daa0,24,35),(0x2854284a19201c5c1653a,24,47),(0x24e3c04c4daf5e6bb0172a,24,50),(0x101e41f422716210288c90,24,52),(0x641e7190bb37698a82954,25,25),(0xdb27c4087aa117ef01336,25,40),(0xcc40c86b64c91eae70fa8,25,51),(0x1553629b23cb0e47739362,26,51),(0x93a3c44125c840fe8de90,27,32),(0x2dbc1dfc61d428667e7ebc,27,35),(0x1c2106cf6a46d32fc5b7fc,27,50),(0x115d6bd23d450a1078fc,27,52),(0x17c99095e925778b2f78a8,28,29),(0x5b94fff3f9f07840ea74,28,31),(0x3a7b8af96bb6d2f38110,28,44),(0xe4037a662f71194163c7c,28,51),(0x15592b464f28997657fc44,29,29),(0x5874a16e8c51c805736e4,29,31),(0x24c3efc7ab586e7de6c,29,32),(0x651bf47bce03400edd2,29,42),(0x17b8ae2211a2cc11f68ec,29,44),(0x45b6b0113a65f39d5ad90,31,32),(0xa9393d9792c1e77b34728,31,35),(0x1d9683a46979360e045c42,31,46),(0x2cd935ffe23f421a3e382,31,50),(0x6f75609d69a72f4c13f0,32,43),(0x2120e645454853cc76244,33,44),(0x64714727ca5eab42af52c,34,43),(0x24f1c40bf2c05f8cd42c6,35,43),(0x36fc78902d08d438d959,38,38),(0x5642af81c0d4a6939519,38,43),(0x814be553558f9f32d69d,38,44),(0x422f275457a6d5c7453e3,38,46),(0xac559ac47bb9c8220cfe,38,48),(0x4103383bf22933d6b9ae,41,44),(0xe6f154dbe38b355e97b83,41,46),(0x88d81937e26f97f086966,41,50),(0x303f058e3486879e24ce,42,44),(0xae040d4c8a4a209e84c7,42,48),(0x1752457f0ffafb2643d8,43,44),(0xac57b8ec82c3ead663ef,43,46),(0x3ddaea1df39726b56fa04,43,47),(0x1a9ce64d8a98b7ce04909,44,49),(0xc9f1d6a2b297dbabea95a,45,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t267 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N267

namespace W113Vega13.C12.N268
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t268.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3d04a3c6fc627540330,0x10110102100,[.raw 2 0x3dd77df 6 0x12e02013302]⟩,⟨2,0xe21d1a561a69ccf298,0x10110100120,[.raw 2 0x3dd77df 11 0x192e012c01291907013302]⟩,⟨2,0x4b3314a49f314f01d0,0x10110120100,[.raw 2 0x3dd77df 15 0x192e012c012b01290126190b013302]⟩,⟨2,0x14d4ad991f380644df8,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩,⟨2,0x46b026115d0db217c0,0x1100110201100,[.raw 2 0x17d7f5f 27 0x130020a340a32142e012c05281e230a1d041c02190416080d1e17]⟩,⟨2,0x1ef126e3c87fd354eb2,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x204e740a8b09b81b866,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013102]⟩,⟨2,0x12b982f039381dd3fe0,0x1000110110200,[.raw 2 0x1fd75ff 33 0x7d347d307d2e0e2c0e2b0229012601c82532180a0e280d01fa1701350209020306]⟩,⟨2,0xdeadc8510bbe9e14a,0x1001110110200,[.raw 2 0x1f575ff 21 0x32c032b022a02290226192532187d0f0135020304]⟩,⟨2,0x13fc09fb7589516b250,0x1001102111000,[.raw 2 0x1f5f57f 8 0x131020135020704]⟩,⟨2,0x5b4970d0992ffdb246,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13102012f02]⟩,⟨2,0x8c84746cf8c4ff0f28,0x1100110101200,[.raw 2 0x17d777f 34 0x130024b357d324b3101c82e0f2c072b4b280726501d1e16280e460d01fa0302931b]⟩,⟨2,0x28fe9b3898ca1b476c,0x1000101211000,[.raw 2 0x1fddd7f 12 0x13402013502220209020708]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t268.length) := [(0xc06f87d178f779cd82,3,38),(0x148c46cc7020edc6390,3,41),(0x44945a5a4f6850aef48,7,35),(0x3a1477754e42b5c8880,9,13),(0x1256d2b1d568dcbf844,9,14),(0x1517dfa449e1f2bef2c,9,41),(0x4a4525f4a19fafdba48,10,24),(0x6ea5d98fac81d058ee,10,43),(0x78e741e466a87e0fbe,11,38),(0x3b91e2547e02c16a608,13,14),(0x5824d07f3b344bf320,13,38),(0xa9c1491f93379f3bea,13,43),(0x51ecf39641429eefaca,13,46),(0x17c07f06bff843405fc,13,53),(0x72a5a229110117de,14,44),(0x6bdcc4b84365b3f0c4,15,44),(0xfe0b3b33431c64415a,15,46),(0xa78fd3a203eb1bb1a,16,43),(0x6193205c87fcf686dc,16,51),(0xc85d92520b2f35ca42,16,52),(0x439d670d8c99d3e0d4,17,44),(0x9ff290c2ab461a4c08,18,29),(0x27270086bf7e4e619e8,18,52),(0x196440a3be426c79760,19,29),(0x2de172544eb7b458774,19,51),(0x12820c9434f77488c90,20,20),(0x1a03ce9bbc899bb61c,20,43),(0xdb92e598c9b9ebe5e0,20,46),(0x1c0515abd67dea45314,22,24),(0x2f35f2603e9841d9d8,22,29),(0x3ff213c56f67118659a,22,51),(0x3e9551291e1e0eb2a32,23,52),(0x11ca8b7b0c8d84f926c,24,35),(0x23073d146fb489863c,24,38),(0x31150bc775b01c11b6,24,44),(0x619c80d3a779fc149ea,24,50),(0x501cf4c36edf2a6a408,24,52),(0x258387d4ea7ecb2e7fe,24,53),(0x11c6164e89cad74ca00,25,25),(0xa26e6ed6ed84b3efe80,25,35),(0x468a1db20b456472164,25,49),(0x3cf0de183f9d51b8dc4,25,50),(0x34b27a4f1119f658ef4,26,51),(0x8bb3576d66d3c1ac738,27,35),(0x14add3e120652b39b2,27,44),(0x3009b9862f48a980df0,28,29),(0x60582ce04100cd91922,28,48),(0x21ad0e2b1d6317b8110,29,32),(0x4824cd192f77ce0208,29,42),(0x463e52433a04ebba92,29,43),(0x203ef5a6f2fa4d9034,29,44),(0x4dc86ea66d8a2ed0c54,29,50),(0x2e4cee5d4fc1349810a,29,52),(0x2af250c0a777652111c,31,35),(0x27a4b54ef9284178e0,31,44),(0x18b36d3ac6e1ca91d84,31,46),(0x870aa1a87d90327b68,31,53),(0x4db9e3501bd90ca003c,32,48),(0x328071a7be018a72018,33,51),(0x1968c3776acb6ad9d48,34,43),(0x2a4a75ef905bf656c338,34,48),(0x687e9cfe0245872e256,35,48),(0x357a2e1af8c5dab7a,38,38),(0x5a66670db297e415f,38,43),(0x4f705b325e8b455ae,38,44),(0x2ccfb5277fe97a4864,38,46),(0x9cd6004f496fa8ec6,41,44),(0x5de425097c8395788b,41,46),(0x6956461597396b3be,42,44),(0x390bad19f6d8f49022,42,46),(0x10794b4294702415f,43,44),(0x5026943e47ce26ae35,43,46),(0xe9a56b63b2972269d,43,47),(0x6e1670b345f1cc4cc0,43,52),(0x1b792983c003f08ba,44,44),(0xc6aa3897302d01ce0,44,48),(0x16deea878fbbdedb4b79,48,50),(0x92756fad437fc9bdb3,51,51),(0x19115db6709f819b0ad,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t268 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N268

namespace W113Vega13.C12.N269
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t269.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x42c8fc19336afc8e10,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x2ccfbd54eda91b0030,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x422b116ec2b899bc50,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013102]⟩,⟨2,0x1267c33a47edf23c60,0x1001101121000,[.raw 2 0x1f5d77f 27 0x131027d32192f042c092b0129022601c8231e1b140f1e0d01c815]⟩,⟨2,0x166e7d67a7c4f087c0,0x1001201111000,[.raw 2 0x1f7d57f 11 0x131021932012b012a1907]⟩,⟨2,0x8f89d3dd0a25f63c0,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13102012f02]⟩,⟨2,0xaa5bc1008154d9e20,0x110210001110,[.raw 2 0x35f7f57 11 0x132021931012b012a1907]⟩,⟨2,0x593f10b3c5bc9d2090,0x10110101200,[.raw 2 0x3dd777f 28 0x12e021d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t269.length) := [(0x551c3c8c01e4913b40,3,13),(0xc415574644bc694b00,3,15),(0x515e4b789615e12c0,3,16),(0x45e13758416299c3c0,3,22),(0x938fedb3d8efa5cc00,3,25),(0x240aa05d74a63d4fe0,3,26),(0x69bd08638f8e5d1960,3,30),(0x1e4855ee0c9db88270,3,41),(0x1dbc6e36372848afc,3,43),(0x340c1714463e7a680,7,13),(0x162ef46e15a7a8f8900,9,13),(0x111c8a4e14aceba8e0,9,16),(0x4ad203f80d4588840,9,32),(0xe96f6325d20e1a60e0,10,14),(0x94bced627d962fe580,10,24),(0x275d7a1e3a44b8510,10,38),(0x5b38a5a492bfd69e960,11,35),(0x1478e12cd703d217820,12,24),(0x6b766469ec2a28d220,13,14),(0x20b64bbfe97a1e8480,13,24),(0xe8f8b69ddf8444e40,13,25),(0x49772c1784ecb631c0,13,31),(0x558def185eeea5e8c0,13,35),(0x79dc972b7d233ac0,13,38),(0xe70104cd51bc2517a,13,43),(0x812e31d03f7414510,13,44),(0x1480f76ffa82e3d2c0,13,50),(0x1ad9086fe09bd4b1a0,14,32),(0x1ff9e842487deb6c0,14,44),(0xb23e07e6fba2f56fe0,14,46),(0xf92d34a3049f6336,15,43),(0x10927b2e487ebe088,16,43),(0x8047ca8d5b1377a10,16,44),(0x2c5d470f10322ee830,16,50),(0x1164d148882ba19558,17,44),(0x5d67d684e591275960,18,18),(0x253c3ac054e3512900,18,29),(0x94bced627d962fe580,18,34),(0x6da04dae09b2e10b20,18,35),(0x44a6b0deec2262a38,18,44),(0x909665674455385e90,18,47),(0x50edbaafb4f59653e0,18,48),(0x31236907b43893d78,19,44),(0xf898686de457e890,20,44),(0x3a925681a00c001800,21,50),(0x4119603e53862d078,22,43),(0x128912dd2ae25b33ab0,22,50),(0x4cb109de4ab2493d0,23,44),(0x135aae88f3d281e5c30,23,49),(0x12f535d01948bb16640,24,35),(0x1f570a686ea8fc8b0,24,44),(0xd82c45a0bb866cc0,24,49),(0x9fe4115a5584e4f60,25,25),(0x152136b23d4dd0abac0,25,35),(0x29102db3469a7b6b8,25,44),(0x247b5088490f893840,26,35),(0x13c38ca62fcb4bc4ea0,27,35),(0x3886f9ab6a837d6c8,27,44),(0x55b9b6075476289fa0,27,49),(0xd9351c39cf63627e,28,43),(0x47e51897d15be94bc0,29,29),(0x1eaecf86cc7bb4e2c0,29,32),(0x257e90272a8d717b0,29,42),(0x1360758f2dfe66ce80,29,45),(0xcf0ef051692cb747f0,29,48),(0xf92d34a3049f6336,30,43),(0x4ad203f80d4588840,31,36),(0x1e05c708867f91570,31,49),(0x2372181fa3dd98a0,32,38),(0x5dfa7bcff1464b4f2,32,43),(0x11bb6613c10084d0570,32,50),(0x59bea2b9c3cd246660,33,50),(0x6c9d326454b2718c,35,43),(0x23eb65f344239a1b890,35,48),(0x7f4ac117da491a28,38,38),(0x62662120f43d11d,38,43),(0xd845c46285a46738,38,46),(0x29c556fc12603f4f8,38,49),(0x135301e8d9d0d606dc,39,43),(0x72b57c4db2c15f28,41,44),(0x35b140260906f2f83,43,49),(0x15a232d917b127a24,44,48),(0x30b4ffc52388272f80,46,46),(0x8a2251de37457fb1c0,47,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t269 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N269

namespace W113Vega13.C12.N275
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t275.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc989addd2f0625580,0x1120010001110,[.raw 2 0x17f7f57 23 0x1350264304b2e022b022a19250a200a180a1314126413]⟩,⟨2,0x764a07e6a2cf766120,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x8ecf9869617d3d4700,0x110010000112,[.raw 2 0x35f7fd7 32 0x1310204f13004f12d182c012b14210a190284170a1514140488120a110aad17]⟩,⟨2,0x31d413dc29e310b4b0,0x110010000211,[.raw 2 0x35f7ff5 32 0x1310204f13004f12d192c012b012614210a190284170a1514140492110aad17]⟩,⟨2,0x6e92c959b56c271de8,0x1110010001210,[.raw 2 0x15f7f77 15 0x13502012c012b012a19280126190b]⟩,⟨2,0xaf76a487afd0be710c,0x10110102100,[.raw 2 0x3dd77df 6 0x12e02013302]⟩,⟨2,0x3be2ce0a8e9cf4e814,0x1020110101100,[.raw 2 0x1fd775f 8 0x12d020130020b04]⟩,⟨2,0x7afe31e6c5e7265a4,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020b04012e02]⟩,⟨2,0x6fedeec7f8da3daf94,0x1000110121100,[.raw 2 0x1fd775f 25 0x14350f2e052d012b2824021e08190a1808112d130130020b04]⟩,⟨2,0x557825b1fa3f54eaa,0x1100110121100,[.raw 2 0x17d775f 37 0x1e1357d31092b0426058a2401c823321e321901b418321232110a0f058a0b04bf1b013002]⟩,⟨2,0x3c39c8227e3a522e34,0x1101001210011,[.raw 2 0x177ddf5 23 0x533022c78230220021a1c131412020e160d7d13012e02]⟩,⟨2,0x2394be0b0cf3532e52,0x1001101111002,[.raw 2 0x1f5d57f 32 0x4f13004f12d182c012b14210a190284170a1514140488120a110aad17013102]⟩,⟨2,0x4f87fe6c30e9577194,0x1101110201,[.raw 2 0x3f5d5fd 15 0x12c012b012a19280126190b013502]⟩,⟨2,0x625debb10cdb9d928a,0x1101001021011,[.raw 2 0x177df75 15 0x13302192e012c012b01290126190b]⟩,⟨2,0x35fa7d24b305866160,0x110100121100,[.raw 2 0x35df75f 27 0x6435642e012c042b01c8222820281d0a1c28110a0f01e115013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t275.length) := [(0x19a1d97b6a89f52112,3,43),(0x36b356694d293f43c4c,7,21),(0xfa360f8db239810d8,9,41),(0x1e999ad57bb739dd24,11,38),(0x2dde2c1174c072346c,11,44),(0x115c382178dc872050,14,25),(0x3946d9c19e44eb9620,14,29),(0x260ed3240dd2162dd8,14,30),(0x335e565eea913898e4,14,49),(0x2630accbe66ff32ee,15,46),(0xf529323921936c612,16,44),(0x2b2906cdd639362e90,17,30),(0x23f1c3f313e5f31d60,17,44),(0x889d01f172ca30d030,18,19),(0x20f80ea74a8caa5474,18,26),(0xf90cd2d92bee47a9b0,18,28),(0x5d73fb239c90faa1a0,18,30),(0x250a015488c1a37aea,18,41),(0x1a93a763bbbe88ce2,18,43),(0xdd78f8b9fbc6d2b6a,18,44),(0xa3c2655e189bdb4e48,21,24),(0xdf63dce6887bfc30ea,21,49),(0x4e6c3fe6ae2fba2db8,21,52),(0x3a18265b9104ab340c,22,24),(0x5f81dd249670d59c8,22,31),(0x1f82c9709fda32540,22,51),(0x7a89c9eae6685eb0c0,22,53),(0x7abb1c9056691d5e3c,23,25),(0x1edb9c76774b319e60,24,25),(0xc48999e2e6f626a928,24,32),(0xc94dd091f3a3aab34,24,35),(0xe0b1c5b92105aeeec,24,43),(0x1d86426a17ac85b8788,24,45),(0x311fb3c966c42c62c8,25,25),(0x70fc8c3c75e9bed88c,25,52),(0x639dab3cdca26517c,26,44),(0x2b4b295cff4a991a92,26,53),(0x6be2f6e9c968cd9680,27,35),(0x807035ce11eb5a57c,27,44),(0x573f60ed4ca92f6fc2,27,45),(0x1c2ef9dbd4ba092cebc,27,48),(0x557cf8fa9a1500b6b0,28,29),(0x2f0c27f6a4dbf6778,28,44),(0x84941b342836cf46dc,29,32),(0x5baa1f42283fcaf2,29,42),(0xb6a859645c25844416,29,48),(0x3e58ffa66ab7fc1494,30,32),(0xb74e89bc67b35fca,30,42),(0xe8b7d5baf8c082a6,30,44),(0x43d46afefb20bd095a,30,48),(0x521091b334a08cba50,31,32),(0x23075df80971431de,31,43),(0x1e73b708e091b8d080,31,45),(0xd376730c1054b904,32,38),(0x241970f36732ceaaa,32,40),(0x244c5e37c84cb2c2f9c,32,49),(0xb7a6825254d3eaeec,35,38),(0x111b0a33c11746608,37,41),(0x1961d7b54832de717,38,38),(0x2a48ed8fed865bc8ae,38,40),(0x184a8df2daba69802,38,43),(0x219844f415ca5519,38,44),(0xda4e5727433c5665e,38,46),(0x23c07c900a136f9ee8,40,41),(0x4ba6693fa78b6eaaf,41,44),(0x1a1a70fb3385d1abfb,41,46),(0x260e9ed0055f06bd39,41,48),(0x1ca5e2bb5ac0a097d,42,44),(0x2724d236a338631ff7,42,49),(0x57b5ddc272542125e,42,51),(0x7de3fb96e9d3d6c5c,42,53),(0x34d846e475948279ee,43,49),(0x22ee0e68e221fd6124,43,51),(0x1e8b732884be7b006,43,53),(0x183b16a8dc21f5fac7,44,49),(0x162a500aca5f160444,44,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t275 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N275

namespace W113Vega13.C12.N276
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t276
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t276.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x42db914711b917e1e00,0x20110101100,[.raw 2 0x3fd775f 10 0x12e020130020c020b06]⟩,⟨2,0x568f42cb4e40599a700,0x1110010201110,[.raw 2 0x15f7f57 8 0x132022304013502]⟩,⟨2,0x2e698470f030f8d7040,0x10120101100,[.raw 2 0x3ddf75f 8 0x12e020134020b04]⟩,⟨2,0x2c0253c8f25768bd7c0,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020b04012e02]⟩,⟨2,0x2c6e707b7aeb318cf00,0x1121001010011,[.raw 2 0x177ddf5 10 0x130020c020b06012e02]⟩,⟨2,0xcbd8d3ca8cb92d68a40,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x2696cc3ba89b9564d40,0x1020110101100,[.raw 2 0x1fd775f 8 0x12d020130020b04]⟩,⟨2,0x2ab3e22a47f498f4b40,0x1110210001110,[.raw 2 0x15f7f57 6 0x13202013502]⟩,⟨2,0x1c813bdbc6021ec52a6,0x1101001012011,[.raw 2 0x177ddf5 6 0x13302012e02]⟩,⟨2,0x11ed3d3323ae1afcd40,0x1001101110002,[.raw 2 0x1f5d5ff 10 0x135020c040131020304]⟩,⟨2,0x24cf1326cac8f38179a,0x1101001011012,[.raw 2 0x177dd77 11 0x13302192e012b012a1907]⟩,⟨2,0xc07b0b73adac8b1180,0x1001101110200,[.raw 2 0x1f5d5ff 15 0x1935012c0126320c19090131020304]⟩,⟨2,0x201adeb0dc0bf0dd200,0x1001101111200,[.raw 2 0x1f5d57f 32 0x4f13004f12d192c012b012614210a190284170a1514140492110aad17013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t276.length) := [(0x2a14778ce7508897e084,3,16),(0x290b01bcd5813002d9a,3,38),(0x59fe35c04fb3c3540,3,41),(0xeb414d45d74dd601700,6,24),(0x1f0ee6ffe95d0be80880,7,14),(0x4a465112a881a2c24f00,11,32),(0x9ffbaafeee98fdf300,11,44),(0x6736a52eb70efee4b480,12,24),(0x61796a32048a8e717c0,13,49),(0x2ecbea81b32e63aa4b40,13,51),(0x3654d75bfdeb0016b00,14,16),(0x72582a1aebb41a6080,14,24),(0x2bcf220ed03fcb17780,14,29),(0x3fceca0d86dceb69fc0,14,50),(0x10e860e93856cc45300,15,49),(0x7f72345eeb4861d4200,16,18),(0x21c2117610f648f180,16,44),(0x1ed8b861b610ec0343fe,16,46),(0xce26d45a33dd8ac6880,16,49),(0x42058855b1b6d2b800,17,44),(0x20eb7bb1738993a9640,17,51),(0x4bb1e2affad28e6fb80,18,18),(0x5fa6f37fd44820ad00,18,29),(0x85670203945e0389e80,18,36),(0xea2650e9f236644a00,19,44),(0x1fd04c99a334ea95540,20,46),(0x2ccdb93744551f61280,21,46),(0xfc6e434e678275830c0,21,52),(0x1056ee27d1f93debbd80,22,49),(0x2d7cdcff6d46ec40fc0,22,50),(0x4eba954d926cf603c00,22,51),(0x1cc40615aaa021cab80,23,25),(0x211b3bb1c9e20eeaf900,24,35),(0x9300167053ddf6a900,24,43),(0x3ff66cf2793e55fbc0,24,44),(0xcfe258f5f56da225ec0,24,45),(0xdfeeafa56fccced9880,24,48),(0xbfc83299104527c7800,25,37),(0xa28848969c54aabe00,25,44),(0xdeb2a3f659d3699ac0,25,52),(0x4a33679a027eb6fa4c2,26,51),(0x87129603c21a31da980,27,35),(0x7e0d426fe7654f5ad00,27,48),(0x373d62798ca61b1ba00,29,29),(0x98ca9ddfeea8cce340,29,37),(0xab2a89bd43f7b581c0,29,38),(0x2a64b6dad77966a4240,29,53),(0x17af838322727a57580,30,35),(0x5d2fe973eeb002dd140,30,48),(0x1e1110b9718ed377480,31,32),(0x54ebf9a69f83b4ad080,31,36),(0xb3ca08750ba8d7640,31,43),(0xad34c304d0dea652f80,31,48),(0x19653ed7aa32d0315780,32,49),(0x366fc04a23fff748c80,32,51),(0x7045b3065305e41282,33,51),(0x7bdfe21847bdac6bc80,34,37),(0xa5f521ebd5ffcb6780,34,42),(0x2db1cfcb061d66eade0,37,44),(0x1c107ea1d134f8c7e0,38,38),(0x117554575aa7ea66980,38,40),(0x5735b3144109e6c80,38,43),(0x2bf48204ee3c0e0e20,38,44),(0x28ba8386af40cf00b93,38,46),(0x1f3e5d3f7bb79bfd5c0,38,48),(0x159e71589576561ef20,38,49),(0x1b204403e78a32b4420,38,52),(0x1a753d874e14a10f980,41,46),(0x1792c198da2765896a0,43,52),(0x1520d4e19a528e9520,44,44),(0x498d2d493900acc3360,44,47),(0x2748078b937073f1ee0,44,50),(0x1e7abb877ec6b09e733,44,51),(0xcca2c8f6b8fb7cbb5c0,45,49),(0xf9c8ed47b2cf52f51a0,45,50),(0x3c2421954caff5efa2a0,45,52),(0x278fb66651a541ffbfc0,47,49),(0x1929b5ff523a68b97de0,48,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t276 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N276

namespace W113Vega13.C12.N277
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t277
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t277.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xdb76e900cbe55951080,0x20110101100,[.raw 2 0x3fd775f 23 0x12e0219342330052f012c0c1202110210160d320c3c13]⟩,⟨2,0x1be82c656584361e57c,0x1020110101100,[.raw 2 0x1fd775f 8 0x12d020130020b04]⟩,⟨2,0x611a6bc92f345ea5b0,0x10110102100,[.raw 2 0x3dd77df 6 0x12e02013302]⟩,⟨2,0x14ecdb434fd7a8501a0,0x1121001010011,[.raw 2 0x177ddf5 23 0x19342330052f012c0c1202110210160d320c3c13012e02]⟩,⟨2,0xd1bb07e1f79eaf37a84,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x2f9e55e05b0b7392bca,0x110011000211,[.raw 2 0x35f5ff5 27 0x13102060464346430042c012b50180a1428120a1101c80c01e113]⟩,⟨2,0x9578957704f1deb812e,0x1001100111200,[.raw 2 0x1f5f57f 27 0x64346430042c012b50180a1428120a1101c80c01e1130131020604]⟩,⟨2,0x7e14353cb2fc3635d56,0x1101001210011,[.raw 2 0x177ddf5 23 0x533022c78230220021a1c131412020e160d7d13012e02]⟩,⟨2,0x7070480a525b1d1c5ae,0x110010000112,[.raw 2 0x35f7fd7 32 0x1310204f13004f12d182c012b14210a190284170a1514140488120a110aad17]⟩,⟨2,0x373ec8b8d1bcb8d2b02,0x110100201100,[.raw 2 0x35dff5f 26 0x13402012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x4b6e7269c5932440552,0x1120100101100,[.raw 2 0x17df75f 10 0x134020c040130020704]⟩,⟨2,0x2954f2701e90747b594,0x1101001011012,[.raw 2 0x177dd77 11 0x13302192e012b012a1907]⟩,⟨2,0xc06deac0efe0a11dd2,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t277.length) := [(0x7ecba08d6aa3d64ba84,6,30),(0x39ad41bde9a1626ef964,11,18),(0x296f5038373141383ea,11,43),(0x6652000797abac34526,11,44),(0x2e0cc5ecfd3ecd648bf0,12,24),(0x30e7d255e183f413854,13,14),(0x53b95fa53432e7d379c,13,23),(0x10f69e5f905857397e8,13,31),(0xe21cd4b911ebc93814,13,38),(0x978209d207e2b982cdc,13,48),(0x881b3aef012b42e9a02,13,51),(0x9514c1a335fb3a41da0,14,25),(0x1b3d7837ebbb156e919a,14,49),(0x155a94af38e4a0fb0fec,14,50),(0x4f28d2a40fd8c1ec82c,15,24),(0xe1ff8b56ad18834d97e,15,52),(0xbbc3f1e58e710a19bc,16,18),(0x1506b42d7a74d4b977a4,16,23),(0x187274846c4aa47b046,16,44),(0x278e2e59ab14f6c8cf0,16,46),(0x3197f0f3536e5827174,17,36),(0x105d9b28d61181ad65c,17,44),(0x4ffdaec9c209e4208c,17,51),(0x81d86bd9e5ccc366baa,17,52),(0x5d0ee70684bf59fcb88,18,36),(0xe7486263e3855d2024e,19,51),(0x32cbf0fe71bd3e02746,19,52),(0xb46f7ec607c4a9454c8,20,51),(0xa6528d64d6ad0b94960,21,49),(0x5e19ccf240f76991c48,22,46),(0xe913d534cd94d2a5906,22,50),(0x1bf17c5a712fe3b16940,23,25),(0xb99c497db936ff83ab0,24,24),(0x1aa31e84d80433421c4,24,25),(0x1b789ea16016007b64f8,24,35),(0x8e0fbd0550e65382ec,24,38),(0x486c4e571c9a4cf99e,24,43),(0x6bb69e5b6d64f672c6,24,44),(0xdbad776cb2e18a94b74,24,45),(0x3d635681b85fc0ea085c,24,48),(0x2b71e6ca6399012870e8,24,52),(0x235c60fabef4b787f14,25,27),(0x1cff378782a6b536420,25,44),(0xde8f3e1a7029eabb3c8,27,36),(0xf75e725480176ab0a80,27,48),(0x7a14b8e24bde7772738,29,29),(0x261775d3d3886b2122,29,38),(0x3ac91cad6fb67b60b34,30,31),(0x4f810e9bdb1e8f1783c,30,46),(0x1f761423bf34a045c002,30,52),(0x7c6c839a81b93208858,31,32),(0x5f00a59b4ac88282538,31,35),(0x6a55bb24950ee3dc57e,31,48),(0x183196d2f789930abafa,32,49),(0x1d269009ea8b2a4e352c,33,51),(0x7c401c691c40bae20,36,42),(0x16bdc652412071cd9b4,36,43),(0x468c8690b69725676e4,37,44),(0xca4999f1f11396295,38,38),(0x5fd19a987a56df9e8,38,43),(0x535d5eb7845cc201b,38,44),(0xa23a5de1749f331df7,38,48),(0x7ad604d2e751735d0f,38,50),(0x263a696a7af41bb1715,40,41),(0xdd5670498491e8756,41,44),(0x1a1301755f322623bf8,41,46),(0x3e836fc7246561e70cf,41,52),(0x226bda6723b79e025,42,46),(0x6daa15173686090ae1,42,52),(0x15f90af456eeb2b9d47,43,49),(0x2bdd6e1681fc714d26f,43,50),(0x37068feb95a406179a,43,51),(0x19f6771e80c68a7af3,44,44),(0x310ce32e083c322f86c,44,47),(0x1e037d4fce7b8c01346,44,49),(0x1d3811294a18b4c7c5d,44,50),(0x18898fdab74506dd892a,45,49),(0xbc802d650c6f59c486b,45,50),(0x2f9519e8ae971fc0d15,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t277 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N277

namespace W113Vega13.C12.N279
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t279
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t279.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x66ee036b76cd6aaf8828,0x110010000112,[.raw 2 0x35f7fd7 32 0x1310204f13004f12d182c012b14210a190284170a1514140488120a110aad17]⟩,⟨2,0x78e6d76327d1fe3d742,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x4f422c1537b5d0cd7b30,0x110010000211,[.raw 2 0x35f7ff5 32 0x1310204f13004f12d192c012b012614210a190284170a1514140492110aad17]⟩,⟨2,0x2eeb2d42490e9ca36114,0x20110101100,[.raw 2 0x3fd775f 10 0x12e020130020c020b06]⟩,⟨2,0x2cd5c997e9997a3a9ef2,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x2c69a812c1d5b38b9fca,0x1020110101100,[.raw 2 0x1fd775f 8 0x12d020130020b04]⟩,⟨2,0xdf709a085a19c9b709a,0x20110100100,[.raw 2 0x3fd77df 12 0x133020130020c020b020308]⟩,⟨2,0x996c3df585a2548f0e2,0x1121001011011,[.raw 2 0x177dd75 12 0x130020c020b020308013302]⟩,⟨2,0x18ddf73a23006dcca106,0x121001010011,[.raw 2 0x377ddf5 8 0x130020b04012d02]⟩,⟨2,0x1477a23f600ac2b648de,0x1101001210011,[.raw 2 0x177ddf5 27 0x72c02de230420021e041a02164c134812020e4a0d02ed15012e02]⟩,⟨2,0xe3f5851e4eb8c9230ac,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x117f6a5b18ecbee05c58,0x1001101111002,[.raw 2 0x1f5d57f 32 0x4f13004f12d182c012b14210a190284170a1514140488120a110aad17013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t279.length) := [(0xcbf5b111512807364d68,3,26),(0x10f4023555ab9a738624,3,38),(0x2c203bdc5a4a3d33ddee,3,41),(0xfd6bf8f66084c04ed0,3,43),(0xb512e385d34f075f838,6,41),(0x47dc6300ccc27a7a6354,11,17),(0x23ab6417465f98474f4,11,43),(0x71f4b79446b82b45462e,11,44),(0x7b169296b5756bbce3cc,12,24),(0x76f1016ad39666f3af1c,13,14),(0x22f0082b360983219ba8,13,23),(0x7ddeabc94b2c35d678a,13,43),(0x3d1a4ec1fccfb014ba6,13,44),(0x614f060aa9800cfacf2,13,48),(0x48770721570af972bf8,14,35),(0x2659b9da2668342f6602,14,47),(0x2bc178e8c5059e68079c,14,49),(0xb963e01eb49a780e8d8,16,18),(0x1cb798736abc71f08de0,16,23),(0x14f7886e18a92b96202c,16,24),(0x6e5f6c3fde8913722ec4,16,45),(0x3a6535d2f7485570f4d0,17,35),(0x6126bc66a4e48ffca116,17,52),(0x55b8353b391de69ccb04,18,19),(0xfb0d8ed778c60538780,18,29),(0x2eea18c8b988e4229e8c,18,32),(0x7874add5ca9c4dac6c8,18,41),(0x917c59f0ab2ca90dffe6,18,52),(0xe7a4a60293cd2b91c546,21,52),(0x150663a73be55c456494,22,25),(0x38bb421229951ee53ee8,22,49),(0xb5f6bfe4ca9c4d14c3c2,22,52),(0x500981651cd56b4736d0,23,25),(0x1429aaade5eb30b325c74,23,35),(0x3c449f7e879df1ca84a,23,38),(0x1331756711b7b723e78,24,32),(0x25d2d9b9f59caeb86d08,24,45),(0xec25098056e3a16c126e,24,48),(0x3a6c261882073ddcd5d8,25,35),(0x3e60930c4c5947d79d0,25,38),(0xc717b563ff8277c444a,25,44),(0xb309dd76d94922a47c74,25,46),(0x8588bb82e0fd90922ff0,25,48),(0x49c8b856bf9dffbff8dc,26,35),(0xf374b916308fda938a,26,38),(0x47c352cbb6cff2696e8,27,32),(0x21b3f5ecb9390406e10,27,44),(0x31903ec9faf8b20fdf46,27,48),(0x289b37a4b68a113063c0,29,29),(0x4711b0c2c2372f70dc22,29,48),(0x29327a8ca6da10a796,30,44),(0x1331756711b7b723e78,31,32),(0xba94cab65beaef5c3328,31,48),(0x351f298884c77c14928,32,38),(0x72d21e12be1983dbe4,32,43),(0x68bf07f479be468c8212,32,49),(0xe788e6abb1b0fd3f76aa,32,52),(0x7f52833a3eada9634582,33,52),(0x18e1509ca39845e4de06,35,38),(0x26883ff7d9b3367956d6,35,42),(0x1e80af8ef6b23b24abaa,35,43),(0x3a48f24278af3f7657e,35,44),(0x181e9deece5f022e93f,37,44),(0x11b2b93708fa27d3572,38,38),(0x5467cdfb5eecad8df6,38,43),(0x1a2f483563fa3d20dac,38,44),(0x13e15039b5c7df16ab9e,38,48),(0xadfbf70e39f52166b8,41,44),(0xe3917c448c7c0dc764,41,46),(0x3621dc62b5e131bcb7e,41,48),(0x578f9aed0d2add788c,42,44),(0x9a97a45526afce641bf,42,51),(0x12d4b26628164cd7a5a2,43,49),(0x6300c715778b81e5023,43,52),(0x13765e3e302b81ef219,44,44),(0x77b98639c2052ff89ceb,45,52),(0x22b1c5fc32475101714a,47,47),(0x6e2beba38c5c63e01bcf,48,52),(0xbeb4fb8ff396ff5660a6,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t279 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N279

namespace W113Vega13.C12.N280
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t280.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xcfafc33ddd654cb8a,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x2a2730d403576d6bb2,0x1020110101100,[.raw 2 0x1fd775f 8 0x12d020130020b04]⟩,⟨2,0x21f1f132997ef06596,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x14fcad1201f640ec64,0x1121001010011,[.raw 2 0x177ddf5 10 0x130020c020b06012e02]⟩,⟨2,0xd5d6234dc99259d3e,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020134020b04]⟩,⟨2,0xad7dec78e6e74b910,0x110110200110,[.raw 2 0x35d7fd7 27 0x32331931022c02293222141e0a1d0a180a10640b7d150134020304]⟩,⟨2,0x91050214f8dde0d52,0x110110201110,[.raw 2 0x35d7f57 19 0x5310a22041e021d021802100a030f0f013402]⟩,⟨2,0x4bf40b79a4cadd8f4,0x2110110001110,[.raw 2 0x35d7f57 6 0x13202013402]⟩,⟨2,0xa1dab6b44b3d1dcfc,0x1101001210011,[.raw 2 0x177ddf5 27 0x72c02de230420021e041a02164c134812020e4a0d02ed15012e02]⟩,⟨2,0x5bc8fbaf39289fa70,0x1101001211011,[.raw 2 0x177dd75 23 0x32c4623041d061c0a1922120a10140d78035513013302]⟩,⟨2,0x579683f39522c90dc,0x1001001211001,[.raw 2 0x1f7dd7d 27 0x13402030432331931022c02293222141e0a1d0a180a10640b7d15]⟩,⟨2,0x8f1861e53846e7fd2,0x110010000112,[.raw 2 0x35f7fd7 21 0x1310205341930192d012c02210c17021416123c11]⟩,⟨2,0x1252323141ca96ad1a,0x110010001211,[.raw 2 0x35f7f75 27 0x1310203044b34192d042c012a03263224141d0a180a170a116415]⟩,⟨2,0xec82ad8f61ad40ea0,0x1001101111002,[.raw 2 0x1f5d57f 21 0x5341930192d012c02210c17021416123c11013102]⟩,⟨2,0x1b9eb3d95335aa4b8,0x1001101110200,[.raw 2 0x1f5d5ff 27 0x4b34192d042c012a03263224141d0a180a170a1164150131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t280.length) := [(0xa34cc99136e4f390ec,3,13),(0x94bf54564e87b9ca60,3,24),(0xeb3adede704059670,3,27),(0xa3833c9d13018a9264,3,31),(0x1b52c10f45f738fb78,3,38),(0x25ccc7f74e5a77edd6,3,41),(0x8581aceb57bf75ad8,7,22),(0x1d13aa08984a6d04c8,7,38),(0x15cf68df5d956931dec,7,48),(0x14cf981af522f0987c0,7,52),(0xef82d1d91bb5df07c,11,14),(0x381341cad6d6614374,11,18),(0xbef18507bda3be04bc,11,32),(0x1d43bc403f065eb1494,12,24),(0x2781c50cfb945c2078,13,14),(0xa7971fe5af62a900,13,24),(0x5ade24254533209b8,13,44),(0x44316f8140a81424a0,13,49),(0xfac79ceac5b62c3dc,14,25),(0x686150f69e7e5ae,14,43),(0x1397f27d138fe52a,14,44),(0x266cd7b4bf9d3362a2,14,49),(0xb2839462e69e00584,16,18),(0x8023f9d8937c946ca,16,44),(0x24ca50e3890323c6de,16,46),(0x48afbc27f8c415b4b0,16,49),(0x21d5893e22cca0f0c,17,29),(0x788247ee3f4be1a44,17,44),(0x16529ab30e8483cea,17,50),(0x30658476f48c7dd39c,18,18),(0x52df8cfc468422f9a8,18,36),(0xac2a241b94f46a82,18,44),(0x1cbea417b2fcd5f002,18,49),(0x53a15b4ff05dc720c0,18,50),(0x22c46b504511f9475c,22,50),(0x3a8b5a5f70c92c10a0,23,35),(0xf04af401cc43136b7c,24,35),(0x148ed2da952afb8fa,24,38),(0x1bbf83ca439b2a9e2,24,43),(0x1f77367ce2efeeaae,24,44),(0x1d65c0db17c9e503da,24,45),(0x721aaa291d99e94898,24,48),(0x36a42fc962ad9e43d0,24,52),(0xd624f37a82c878e10,25,25),(0x35204d5f44d53e90ba,25,52),(0x2933eebd897d309b06,26,49),(0x3735d933663d17efe,27,44),(0x96dfb8f69a5335b9c,28,29),(0x32bebcf6a5021ecf5c,29,29),(0x643df74ea1d840210,29,38),(0x1cdf8c26c38b3746c,29,44),(0x5eb0c33bbcdaf1ca2,29,46),(0xeb6cfbcf4c83f1de4,29,51),(0x754cb5d27a69e056e,30,46),(0x49f3c691a359cc0d2,30,51),(0x5f15db9978d0e56680,31,35),(0x2c6f698e375981870,31,38),(0x6dee9cc1c2dbed9b2c,31,48),(0x55eebe9393dafdd2c,31,49),(0x4923ee4cfda8321060,33,49),(0xd8c8359c302c3cf35a,34,37),(0x95a6f3502b03026724,35,50),(0x564f80c98cae2366f,37,44),(0x88ef389ec8ee03be46,37,51),(0x5fffb95d1607b2dd,38,38),(0x3b0c0cfbc6540674,38,43),(0x2eef0032ae47cf77,38,44),(0x1a7340fd2215ac6b,41,44),(0xa7021b2430ca2b,43,43),(0x6911531ea97c94743,43,49),(0x37a0abb3a1b65ba56,43,50),(0x95dd0a5cfcc7a1dda,44,49),(0x37f9f4148567ff907,44,50),(0x96d261144e2f1635a3,45,50),(0x9ae5f155d4e6ea23aa,46,46),(0x5e89274d6fe5101fc4,46,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t280 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N280

namespace W113Vega13.C12.N282
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t282.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xf74c8909de81aa3a3e,0x20110101100,[.raw 2 0x3fd775f 10 0x12e020130020c020b06]⟩,⟨2,0x2af26a6d23d9d35fad0,0x1020110101100,[.raw 2 0x1fd775f 8 0x12d020130020b04]⟩,⟨2,0x2a25d75dbbd61ee180e,0x1121001010011,[.raw 2 0x177ddf5 10 0x130020c020b06012e02]⟩,⟨2,0x2ba2b4ca301f1356450,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x102399b82ba8cfcb7f4,0x1110010001112,[.raw 2 0x15f7f57 25 0x12f0203044b32192e012c012a3224141d0a180a170a126413]⟩,⟨2,0xfb8c8b908a07e8d196,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020132020c020b06]⟩,⟨2,0x3f1b95cc5d5579d78a,0x121001010011,[.raw 2 0x377ddf5 8 0x130020b04012d02]⟩,⟨2,0x45d945657c2ea9af14,0x110110200110,[.raw 2 0x35d7fd7 17 0x192e012c0129320b19090132020c020306]⟩,⟨2,0x734ae481f2d3f8af8a,0x1010110201110,[.raw 2 0x1dd7f57 23 0x19301e2d012c022102190a17021416103c110132020b04]⟩,⟨2,0x932b09838c08b82e48,0x1110110000112,[.raw 2 0x15d7fd7 21 0xa2f0a24011d011b0118011401120a0f0132020304]⟩,⟨2,0x25c5a1174ff98104d8,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x132020c0405310a22041e021d021802100a030f0f]⟩,⟨2,0x97930db60a3e722630,0x1001101110200,[.raw 2 0x1f5d5ff 30 0x4b32192d042c012a03263224141d0a180a170a1101960c64170131020304]⟩,⟨2,0x3dbc6b62d37916dd9c,0x1001101111200,[.raw 2 0x1f5d57f 32 0x4f13004f12d192c012b012614210a190284170a1514140492110aad17013102]⟩,⟨2,0x1642f44786bae4decf0,0x1001101111002,[.raw 2 0x1f5d57f 32 0x4f13004f12d182c012b14210a190284170a1514140488120a110aad17013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t282.length) := [(0x52142e56a872299b044,3,13),(0x67cf3ac019bccf04588,3,29),(0xb9bc328893f4a73848,3,38),(0xb1d16b6ec586243386,3,41),(0x39675a9b68c5970ca6,7,38),(0x250508d35ef8b27604c,11,17),(0x2872f916e84cb9cf00,11,28),(0xbc2d5c17ad42fe40820,11,32),(0xf3d6420e1c184a3c66,11,38),(0x133177fd5b9f552c65a,11,43),(0x3629744c18adbb7de870,12,24),(0x2ccc06feadec02e60d8,13,14),(0x88b2c16e5a29ab056a,13,44),(0x16a13d1cfaf3eeb2d42,13,50),(0x32e58d9ec10b239a400,13,51),(0x11069b08843aef2b2b4,14,16),(0x425b823549cb7c8f2,14,43),(0x265d9324b469965f24,14,44),(0x28982f991dd4e69c9ac,14,49),(0x768048e26cc93d4d68,14,51),(0x232b5c2566286034a8a,15,49),(0x3d9003c2e0cc1f30060,16,18),(0x1ce6534f82d15f1288c,16,20),(0xeb0e0390fbcb30d40,16,42),(0x599075c57d6be456e8,16,44),(0x6442ef455ad44fdb7fe,16,46),(0x17bbc4c4da51a346d8,17,24),(0x5ea5b5bc5e35267a5a,17,44),(0x1da57b8b9ec799d67d0,18,18),(0x11cfbca607bfdbb8420,18,36),(0x127107399699a7706de,18,51),(0xf83fe212ebb0fb80,19,44),(0xa238f7557f63489940,22,24),(0x13d137850fde9428cd4,22,36),(0x3f302226da87fb2eeda,22,49),(0x51b95b1bb186b8f61fe,22,51),(0x2785a56b83523775b78,24,32),(0xa76615441734b114ec4,24,35),(0x8541218f8834e7188,24,38),(0x425b823549cb7c8f2,24,43),(0x280c9faa4f011d8f0c,24,44),(0x5ca66feebf0b8114e12,24,48),(0x8c7374939f1214fa2da,24,50),(0xcc0fad0ad88cea396a,25,37),(0x1c0970773da630fc7da,25,51),(0x1cf5cdd3d3dbd7db8e,27,44),(0x6e23f0544145b5ac4,28,29),(0x40efe7aafc6cab63664,29,29),(0x2d2d1c1af40599d3bc,29,31),(0x8713b396b046325650,29,38),(0x1d08cf9e8cca0e2a46,29,44),(0x14df0b5d2b333198846,29,46),(0x41a1df48aa98488b1a0,29,50),(0x729c663893a63d2a2cc,30,46),(0x1aca82e0167a100e8c4,31,32),(0x20de22fd28fe6d97ec4,31,35),(0x5cc38a3917c228a7900,31,48),(0x20c716f37848527cc18,32,36),(0x34f25ed84852ee44718,32,49),(0x4b03b8c70d871daa782,36,50),(0x42f563136bd437c555,37,44),(0x67855bb58d2a4944440,37,46),(0x123aae9971b1c4117791,37,50),(0x702be28093370cae0,38,38),(0xa50cc4e89940b2d6a6,38,49),(0x40813fa291ab221317,38,50),(0x1060b9e2ecea1ef2e0b,38,51),(0x6cc8b5a9680edcc2af,41,50),(0x2df658bf57229e567,42,44),(0x19871a2646e9ece3f,42,49),(0x2f65fb89e81a54a543,43,47),(0x3d55feef68a230542b,43,51),(0x103f42dcbd48403bb,44,44),(0x584aff2e8bfa654c5b,44,47),(0xb829333107421face,44,49),(0x3707c05d9a75679ccdd,46,46),(0x330524ff0d154ff91dc,47,47),(0x29b11626461d09738a6,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t282 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N282

namespace W113Vega13.C12.N283
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t283.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x13420eab7bf3a9e0b8c,0x1110110200110,[.raw 2 0x15d7fd7 32 0x3233322f132c112a1429022632240a190a1801d21001a00f07e8170132020304]⟩,⟨2,0x64f25931d5d6933530,0x1110110201110,[.raw 2 0x15d7f57 22 0x22901260a210a1f0a1a0a160a11421001a511013202]⟩,⟨2,0x5aa3130927927d938d6,0x20110101100,[.raw 2 0x3fd775f 25 0x12e0219332330052f012c0c1202110210160d320c32033c15]⟩,⟨2,0x3516a0cc8ea813ac6e,0x1020110101100,[.raw 2 0x1fd775f 8 0x12d020130020b04]⟩,⟨2,0x3eb629a8faa49eeeb74,0x1110110000112,[.raw 2 0x15d7fd7 21 0xa2f0a24011d011b0118011401120a0f0132020304]⟩,⟨2,0xff3c0aafb3346d80c0,0x1121001010011,[.raw 2 0x177ddf5 25 0x19332330052f012c0c1202110210160d320c32033c15012e02]⟩,⟨2,0x20540341c6cd6d27906,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x9a2df3a1854a22f614,0x10110200110,[.raw 2 0x3dd7fd7 17 0x192e012c012919070132020c020b020308]⟩,⟨2,0x1113de0027681e40956,0x1010110200110,[.raw 2 0x1dd7fd7 15 0x192d012c012919070132020b020306]⟩,⟨2,0xf3d8cce71188d3ac46,0x121001010011,[.raw 2 0x377ddf5 8 0x130020b04012d02]⟩,⟨2,0x1263d0bb48d3d6d98ce,0x110011001211,[.raw 2 0x35f5f75 36 0x131020602030602933301e13232300a2c012b012a5a1d01dc180a130a1107e80c04a617]⟩,⟨2,0x4e1e299dc9a6a339e8,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x132020c0405310a22041e021d021802100a030f0f]⟩,⟨2,0x5841613ad58b649ba,0x1001001211001,[.raw 2 0x1f7dd7d 23 0x132020c02030605330531021e021d0219021802100a0f]⟩,⟨2,0x1ca360a00b46617c9ac,0x1001100110200,[.raw 2 0x1f5f5ff 36 0x2933301e13232300a2c012b012a5a1d01dc180a130a1107e80c04a61701310206020306]⟩,⟨2,0x2110a0814ea0535fe52,0x1001100111200,[.raw 2 0x1f5f57f 30 0x64336430042c012b50180a1428120a1101c80c01c80301e1150131020604]⟩,⟨2,0x2dc3146e9b80c145988,0x1101001210011,[.raw 2 0x177ddf5 27 0x72c02de230420021e041a02164c134812020e4a0d02ed15012e02]⟩,⟨2,0xe46b367a00bc8f98ba,0x1120100100100,[.raw 2 0x17df7df 12 0x133020c0401300207020306]⟩,⟨2,0x1ff7492bd55e21056f0,0x1120100101100,[.raw 2 0x17df75f 12 0x133020c0203060130020704]⟩,⟨2,0x51942e80e5daaed88c,0x110010000112,[.raw 2 0x35f7fd7 32 0x1310204f13004f12d182c012b14210a190284170a1514140488120a110aad17]⟩,⟨2,0x57e533bce357c21e16,0x1001101110200,[.raw 2 0x1f5d5ff 36 0x2933301e1323230202c012b012a012915265a1d01dc17141107e80c04a6190131020304]⟩,⟨2,0x2ca95632c5f6d489324,0x1001101111002,[.raw 2 0x1f5d57f 32 0x4f13004f12d182c012b14210a190284170a1514140488120a110aad17013102]⟩,⟨2,0xdb2e8504866279b54,0x110010001211,[.raw 2 0x35f7f75 36 0x13102030402933301e1323230202c012b012a012915265a1d01dc17141107e80c04a619]⟩,⟨2,0x218a4c4c4c22e884ee,0x21011011011,[.raw 2 0x3f75d75 12 0x13002070203060133020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t283.length) := [(0x2f0da109e6db08cd576,3,38),(0x54f5b0db6a2952aaafc,3,41),(0xeb450a83533eccb4d44,11,17),(0x1de69300f7266c6771a,11,38),(0x1dc92872561b99806b0,11,43),(0x2b9d50a31208e3eec9a0,12,24),(0x335a32620058efbd64,13,13),(0xa0cc40fd7e233177190,13,14),(0x38daa403aed4bd4d84,14,31),(0x62c423801abb7275cc,14,44),(0x16bda70a60211e19918,14,47),(0x61696326bd4da5e6f0,15,24),(0x38e3e6f625f7ddaefc0,16,18),(0x2825f70a3b192b9f58c,16,20),(0x82d7439e4d05aa1124,16,44),(0x271623a7194a4cb7df6,16,45),(0xa949682a92469a36bca,16,51),(0x11b83cf82f6b6dd50a,17,44),(0x61e5d46aa5d4da7a270,18,18),(0x44ffe4c6cb399fefbc,18,43),(0x91a9eaf00e9d071dbe,18,44),(0x1e1e3340ec8f821d228,18,49),(0x8d7698f56c315d9a64,19,44),(0x2ffc8224c1f0df56d5a,21,49),(0x589684d63c4e0de718,22,36),(0x62231944cdbd6c8a734,24,24),(0x27ee8b63199ce3c15298,24,35),(0x9fe3bc0859b6b0ccfc,24,38),(0x47d190252a7aedcd44,24,43),(0x3222f7da6b111c3984,24,44),(0x6c8686674b35b76d0d8,24,45),(0x1e2a9f80e0681977ab8a,24,48),(0x11303aa22a17da8299cc,24,51),(0x7ed7edd5964a38826e4,28,36),(0x79c853cc08e2d34dc94,29,29),(0x1017e46bfe5ecf1e0d8,29,38),(0x4e809b0d0c9b703d6a,29,43),(0x73f53f5f023d221d92,29,44),(0x6ee94d4f7233d4cdd6,29,50),(0x9b1fb65736850e10d1e,29,51),(0x7854fea9668b00e148,31,31),(0x37a2b5cc8edcc166754,31,32),(0x33a073edd7d0786c56,31,44),(0x9c471f4fd289e08c98,31,45),(0x4d8b0aa409079bfbaee,31,46),(0x2b7d8163869d17bc200,31,48),(0x56f4095e04e4d031cb0,31,51),(0x5eb285fcd847ff8abd4,32,49),(0x4412c5d4c51c73672,33,44),(0x25189f15b7e319521b0,36,38),(0x11584fcfc1590699fc6,36,42),(0x11e60d71181fe9e36e2,36,43),(0x2cd33f326edf386eda,36,44),(0xeac0db19100f30222f0,36,51),(0x1cdae096e08e160363,37,38),(0x147007af760014c617cf,37,46),(0x304fbb08fd6cc10f6c65,37,50),(0xedc8e31a91c5c1c4261,37,51),(0x9ffe0d13d3f137fb,38,38),(0x131dd473c9d6831e36,38,44),(0xaba129f9a98cb1eed1,41,50),(0xd6b74f78e1e01c3e8,42,44),(0x51f1916d76fde162b9,43,49),(0x14348f33abe4c9ce11b,44,47),(0x9c3787a653adbf96466,45,49),(0x7693fedcc78eac496b8,47,47),(0x641ec2a4fba37051910,48,49),(0x83e363f65e47ece94ea,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t283 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N283

namespace W113Vega13.C12.N285
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t285
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t285.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xe1ab585edcf2fe1a93c6,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x2fe7c593550b77cb83d88,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013102]⟩,⟨2,0x357d0fd28cf114611e5e,0x1120010000111,[.raw 2 0x17f7fd5 12 0x12f0201310130012e020b08]⟩,⟨2,0x166985542f116ff0eea80,0x20110101100,[.raw 2 0x3fd775f 12 0x12e0201310130012f020b08]⟩,⟨2,0x83580311e0948c288948,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0xd0deddbe355c15fadbe0,0x110210000111,[.raw 2 0x35f7fd5 11 0x1932012b012a1907013102]⟩,⟨2,0xfe158fc3b3b62cf11ac8,0x1020110101100,[.raw 2 0x1fd775f 8 0x12d020130020b04]⟩,⟨2,0xfd1cab25e636e53a42ae,0x1101001210011,[.raw 2 0x177ddf5 27 0x72c02de230420021e041a02164c134812020e4a0d02ed15012e02]⟩,⟨2,0x8c264f4c2cfe6bc1c0d4,0x110210001110,[.raw 2 0x35f7f57 11 0x132021931012b012a1907]⟩,⟨2,0x121b17996836401d0ef4a,0x10110101200,[.raw 2 0x3dd777f 28 0x12e021d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13]⟩,⟨2,0x3d297da1d4c37e64c9a8,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x1931012b012a1907013202]⟩,⟨2,0x12dda1ae8fb715b4da6f0,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t285.length) := [(0x1f8d09699d483be54bf48,3,13),(0xd1fd5a6ad0117fe57c340,3,25),(0xb1f69d35402ec559333c,3,38),(0x3784e22b2a67ae21e972,3,41),(0x9972970f09df172791e4,3,43),(0xc0c6de011c7048c4a90,6,38),(0x8e0836ce4666f376b3904,11,28),(0x249ea2f642c1c757b7708,11,32),(0x953f16f9195f0f6c7660,11,41),(0x5864062b5ca0cd0eb27c0,13,14),(0x12cd79d520558a249443c,13,24),(0x1a2aabc544443d05f62f4,13,31),(0x6b6cc52ec3a88963f6fc,13,40),(0x7b87f93ba0513e4af07a,13,43),(0x6e8ea9d6ea87218654c8,13,44),(0x251f23a0a48a7d954ae6c,13,50),(0x18b2d344f659f81d55a34,14,16),(0x19913eb3fb55fb4c9e58,14,24),(0x3bee7ad174759a75814,14,41),(0x13c411cd60f381c97fed0,16,18),(0x318fa9c76bbdfe55f97e,16,43),(0x9942102c7b4a2a9c0a1a,17,44),(0x29ba3a2170c85a5a06248,18,18),(0x6545ba5881113d2535a4,18,19),(0xfb222879b1b28c37c728,18,29),(0x3de65c0c34508d4f6926,18,44),(0x14bf99e9c205086b1364,22,24),(0x134091cc47ae32a1546c,22,47),(0x9f247e297637b481a23e2,22,50),(0x2d26f97658573b408d358,23,48),(0xa678fe2b76636185dfcc8,23,49),(0x274ad5bf1ae145a721a8,24,25),(0xbaf4ba4516fe45287bc,24,32),(0x38d52dd54f017863843cc,24,35),(0x2548105ecfdfb3b7fab8,24,44),(0x6fa2b1cbf59f1660db2ea,24,45),(0x2869d9bb36448349066e4,24,48),(0xb2928192432b0e1427d0,25,25),(0x7b60beed099cf9f2a594,25,26),(0x1266d3198d76266fa3da0,25,35),(0x24bac2e614bbfb983678,25,44),(0x41c7614e6ffa97f36a7ee,25,46),(0x7a4419bbd0f52029a816c,26,35),(0x617f8ab48ee103b83c4,26,43),(0x7d0ebad7cea1e8cb8410,26,50),(0x426dd63e78f2098b1418,27,32),(0x7cb1c9f2503bc8284ab34,27,35),(0x3e0b4e5579117e56665ca,27,48),(0x21e10f8391a2628b61d66,27,49),(0x1b10205f463f417f44e8,28,43),(0x2a5edac77a7552ad95f36,28,50),(0xda1016a31411c07b7cc8,29,29),(0x1602e0b213ac1f7661f2,29,44),(0x11af29cc153cf51990544,30,35),(0x2a16a9257bcf37e32c4,30,43),(0x29eb2e67f4bc2f26f2164,30,50),(0x2d51875b32e9b47aba48,31,34),(0xf67e21723b2f7620eb00,31,48),(0x6a4956ca5b1cdc11b9c,32,43),(0x53273f23daa9b41fada36,32,50),(0x47264d915f679aecd37d0,33,50),(0x2efda98fef9df33e6908,35,38),(0x31a0759bfa6358846a5e,35,41),(0x1e14cf0d3854e93cf142,35,43),(0xa9d3bcd7454cebff5534,36,44),(0x8b034b34be90eea1778b,37,44),(0x7477e28205b92bab3e7,38,38),(0x1f6d8629a8ae1347bd77,38,40),(0x23f9d66bf44e3ed0c87,38,43),(0x7c088e413d9c5d570c7,38,46),(0x3da88bb0fc8f4c3ba0d8,38,48),(0x109205682d87d3f3de8a,40,41),(0x1b46608dee3d062ef55f,41,46),(0x242dd980cfd4435447a3,42,46),(0x263083a207096d879007,43,48),(0x1555840360890717ea70,43,49),(0x127285d8b1fd5e5cb836,43,50),(0x32d7b9be6117622aae6,44,44),(0x27fda5a306a8c994218b,44,49),(0xaa1c14a2c0dd3abd69f5,44,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t285 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N285

namespace W113Vega13.C12.N289
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t289.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x36540b393521a59b8,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12e020534022c78230220021a1c131412020e160d7d13]⟩,⟨2,0x10ca3e74d5a15bcfc,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13102012f02]⟩,⟨2,0x2029a409ee4895500,0x1020110101100,[.raw 2 0x1fd775f 8 0x12d020130020b04]⟩,⟨2,0x284cdf366f180a354,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x4a7cf03649d074f10,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013102]⟩,⟨2,0x1d09c09d9ceb1dd64,0x1101001210011,[.raw 2 0x177ddf5 23 0x534022c78230220021a1c131412020e160d7d13012e02]⟩,⟨2,0x7cefc779aecc8e84,0x1121001010011,[.raw 2 0x177ddf5 12 0x1310130012f020b08012e02]⟩,⟨2,0xfc4bf480301228f0,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0xc3f5c51bbc4716c8,0x110110201110,[.raw 2 0x35d7f57 34 0x323505a333032c1d2b012a012909e22204b01e141c14160298100a0f109b19013202]⟩,⟨2,0x102dde3a56b5fdeb4,0x1001001210001,[.raw 2 0x1f7ddfd 34 0x13202323505a333032c1d2b012a012909e22204b01e141c14160298100a0f109b19]⟩,⟨2,0x16100b3c6b2755d70,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t289.length) := [(0x5294d7b3666760334,3,31),(0x7e174d885d584b3e,3,41),(0x235ad3beae86dd5a,3,43),(0xc594c544618c2d850,7,13),(0x3ce42ecdff4926a320,7,35),(0x98ce5043a00f4a24,7,38),(0x19104be038975593d8,7,48),(0x997d9e920caaa43928,11,11),(0x1726385dd64c675f48,11,29),(0x390ae1232c64919a0,11,32),(0x415b8e3415aa0a4,11,43),(0x6b436e51efa43a540,13,14),(0x2b1071252853baac0,13,24),(0x2252d183474a1a80,13,38),(0x87d80db32089c948,13,43),(0x5074d68a4e9b0ec8,13,44),(0x154daf6fe05775afc6,13,46),(0x2c9452d856a0c58e0,13,51),(0x5cdea230b18048112,13,52),(0x1d5a4ffdad2a2160,14,25),(0x589e0044134e6a44,14,44),(0x625e59c1fb90638cc,15,46),(0x579a7454b9c31e90,16,43),(0xb8c9c5616a964b64,16,44),(0x65567979591335104,16,46),(0x77fe620e2e5c1590c,16,51),(0x2b8f7dedeb1ada648,16,53),(0x9b3b1199a0727960,17,44),(0x7d4f896bd9e38bbd0,18,36),(0x19797b4ef6af2cbc,18,44),(0x807dba82b67fac938,18,53),(0x216572ad7037e3f3c,22,53),(0x714e090c6442688,23,44),(0xf825407555e15a360,23,49),(0x7a90423364dd3508,24,25),(0x5658ba9abde42890,24,44),(0x243907eeb787dc888,24,45),(0x69e59e77f79cb3d7c,24,46),(0x2e3f72b13448946e8,24,48),(0x26e306df214426340,24,49),(0x13725d7c33114b908,25,25),(0x2683469c1dd318b0,25,44),(0x2aaa7a607482186a4,25,50),(0x2f7e36483f095c886,25,52),(0x12507285eb5632f68,27,52),(0x177941daf3fa7fcb0,29,29),(0x39d6dc11d96f7e8a0,29,36),(0x1181b1f8b285560e8,31,32),(0x5a7bfc43770a72be0,31,35),(0xa73f4d4c9d2de38,31,38),(0x96425ee65691f25e8,31,48),(0x5c608c8e036be6104,31,49),(0x451d2293baa85e148,31,52),(0x31625be86fb16d80,32,43),(0x4d29af9b2e853b180,32,51),(0x4db801c4d3f6e614,35,43),(0xdd01723f7d8033570,35,51),(0x16b15c7b68bd2a45c,36,52),(0x3081852b4746b3f61,37,52),(0x8ea88fce13dface,38,38),(0x65d7ebda33119c8,38,43),(0xe0e9730706192e8,38,44),(0xa048aaf0a54d3dc,41,44),(0x178e34e2ed6f0efa,41,46),(0x983241754516c8a,42,52),(0x23ab7abfd88ff2c8,43,47),(0x8849723357a254e4,43,48),(0x7b0dba42a623e0a2,43,52),(0x103104693185181f9,44,52),(0x3a5bba5f2a66a83a,44,53),(0xf9f9f96d1418387b1,46,46),(0x27dd9ab78465590079,46,47),(0x12924ae8d2401c0a03,46,51),(0x1e251982cadcfc6d46,46,53),(0xf766f3a638760e0e0,47,47),(0x1cf6e01307dea0c944,47,52),(0xe4398123f8eafbaf8,47,53),(0x17c343b7738e931bba,48,51),(0x1d6885bbe33e756712,50,53),(0x26bd43be39e8742eeb,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t289 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N289

namespace W113Vega13.C12.N290
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t290.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3294d5f44517f09b7fde4,0x20110101100,[.raw 2 0x3fd775f 12 0x12e0201310130012f020b08]⟩,⟨2,0xd05b5e65f5e270bca32,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12e020534022c78230220021a1c131412020e160d7d13]⟩,⟨2,0x1ff3ee60c0ce63d3eada2,0x110110201110,[.raw 2 0x35d7f57 32 0x68733012c1f2b012a01290baa2204ec1e141c141a02c0100a0f129517013202]⟩,⟨2,0x47cc419afe06efdaf854c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xb3298f0082e15695cda2,0x1020110101100,[.raw 2 0x1fd775f 8 0x12d020130020b04]⟩,⟨2,0x19bab34fb35ef196aebe8,0x1121001010011,[.raw 2 0x177ddf5 12 0x1310130012f020b08012e02]⟩,⟨2,0x1d2d4aebbd318eb6aade8,0x1101001210011,[.raw 2 0x177ddf5 23 0x534022c78230220021a1c131412020e160d7d13012e02]⟩,⟨2,0x1622854607f8188d59886,0x1001110111200,[.raw 2 0x1f5757f 26 0x12a0229032614210a1f1e1a66180a140a120298130135020b04]⟩,⟨2,0xbe8722ae20922b24717a,0x1001001210011,[.raw 2 0x1f7ddf5 42 0x1963502ac3408813202ac3103c2301d2c062b0a206e1c02e819461601be1302a21010b41b012e020b04]⟩,⟨2,0x10390f8816d1ccac1838e,0x1001102111000,[.raw 2 0x1f5f57f 10 0x131020135020b020706]⟩,⟨2,0x6abb59fed93d389e1c9a,0x1101102111000,[.raw 2 0x175f57f 10 0x131020b040135020704]⟩,⟨2,0x404350a4c756b36a9092,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013102]⟩,⟨2,0x49c7209697c6021dd030,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t290.length) := [(0x5d9922a2b6db247118e3c,7,13),(0x8f8e3cb33657710794958,7,35),(0x12388db05bc4ceb2cc8f6,7,38),(0x8b4d13474526723823f3e,7,48),(0x4bf8fd7fff42315c65964,11,29),(0x153ef94a3e77862d3eb13c,11,32),(0x45c8805e5c01db079e0c,11,43),(0x6928da60fed2b4519d68,11,44),(0x258ef338f5bbf5b3fdaf8,13,14),(0x2ab1000b31f685f171b98,13,24),(0xc18a20205215cf156b890,13,51),(0x9f046eba905ffb761206e,13,52),(0xdc4a3b04b5e5f845b15e0,13,53),(0x3b97bb6283dd3abe210c,14,25),(0x287041b72522b865005e,15,43),(0x414a80c040ea5acbef8f8,16,18),(0x60ebcf12725982a7b260,16,24),(0xaf24c2fe2b0b946937e,16,43),(0x84a677bf2317fa408c,16,44),(0x724e3e8efc228e1231d1a,16,46),(0x1e1bc50ee46c0c02814e,16,47),(0x2fba13733d15855b8d754,16,51),(0x466362332ac19dc399c64,16,52),(0x686dadc47a540bb2ce70,17,44),(0x5f77f84fb926af9682ec,18,18),(0x3ad51d0dec9338df06a2c,18,29),(0x8808657f4fc0d74d93774,18,36),(0x50dfb601441305de311dc,18,52),(0x29af759241ac2577ad06e,19,52),(0x20d22607ebaf3b2648bf8,22,24),(0x203546e4cd42f86f1d58,22,25),(0x1f1a8bf2fb197af41840c,22,36),(0x1c8d8e1ec0dc44bdfd142,22,47),(0x14e418055a4f9f7b5f098,22,51),(0x8b3752daba042fd2c7be,23,48),(0x7a841df21b940b564bc60,23,52),(0xc221095746ed44187e2,24,44),(0xc01857211286c2dbc46f2,24,45),(0x25a0290b596959e48b2d6,24,47),(0x69bfc84d28b034fb5fbb6,24,48),(0xabf69d49e93b2e663ef6a,24,50),(0x63d3adab363e8dc766d78,24,52),(0xee222b2fd9bf9ec1c23c,25,25),(0x6b4322d4724cef409fecc,25,35),(0x77dd7809f594782162624,25,50),(0x16e517d17fb05ac716dc8,29,29),(0x225c3d6958699161deba,29,43),(0x2fdd623ddc1954aa2d810,29,53),(0x37b496108b51db222e802,30,46),(0x16bbffa4e4dff74c191ac,30,51),(0xda5a17135865fc1be5418,31,35),(0x351d0803e9207fa36eef8,31,48),(0x43c533476235e50464776,31,53),(0x89f9e28793b062c875b4,32,36),(0x5dd9dff7fd7f8d91d6b2c,32,51),(0x1c72ce9af09f6dd33135c,33,52),(0xb386dbebfa58de3522f10,35,51),(0x8425e59d2e5b6f260fb8,36,43),(0xfde1569d9d90ea9914c4,36,44),(0x152ee607ec71a2838f8b48,36,53),(0x2073328bd3d2aa325567,37,43),(0xec47bedb9ecf94fa17da,37,44),(0x5e95e9bdd3b92383992,38,38),(0xde709b86acb0409d314,38,43),(0x25ecba6cb832ed944f2,38,44),(0x76fa35a92c4cc414146d,41,46),(0x53d17361b80e63e0d205,41,51),(0x77e1a6d1946fa323c52a,43,47),(0x67189bb5490dc01e9ed8,43,52),(0x7bafea377138313b2e0,44,44),(0x1efa078bde3aacfb3fabc,44,47),(0x4c6a35bd6de7f140b32f,44,49),(0xd4fdccef03ddf662c151,44,51),(0x8f7b7b97518dc3bf73d9,44,52),(0x1f31d4aec4bbfd7f17549,46,46),(0x4359261d5167d339487e2,47,47),(0x8d6ece5b6d2994409e9fd,47,52),(0x2c2456937bceec93eeb74,48,51),(0x24cd4cf4292f89fdfc950,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t290 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N290

namespace W113Vega13.C12.N293
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t293
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t293.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x57401f1bab35fa2666de,0x1010010000112,[.raw 2 0x1df7fd7 8 0x135020128020b04]⟩,⟨2,0x29f80f8bc7cdfe077528,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x5e59af7dd4992297819e,0x2010010000111,[.raw 2 0x3df7fd5 8 0x135020131020b04]⟩,⟨2,0x2db2ed45b8fb40afddc4,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013102]⟩,⟨2,0x9301ace049b883996dec,0x20110101100,[.raw 2 0x3fd775f 12 0x12e0201310130012f020b08]⟩,⟨2,0x20e710f671a5b660f310,0x1020110101100,[.raw 2 0x1fd775f 8 0x12d020130020b04]⟩,⟨2,0x412b01e7a59660471688,0x1121001010011,[.raw 2 0x177ddf5 12 0x1310130012f020b08012e02]⟩,⟨2,0x4ccbd1b3643b833d49e,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0x6cd1b6a7f42d2df786e,0x110110201110,[.raw 2 0x35d7f57 32 0x68733012c1f2b012a01290baa2204ec1e141c141a02c0100a0f129517013202]⟩,⟨2,0x1915bbb019c1e65a7042,0x1020110100100,[.raw 2 0x1fd77df 14 0x1340131012f060130020b020306]⟩,⟨2,0x390a2a566928a18bf71c,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x140916659b722e16683e,0x1001001210011,[.raw 2 0x1f7ddf5 32 0x643205315f30042c022102202a190416041326122610020d01d219012e020b04]⟩,⟨2,0x3fb31ff95a34bd5a9ab2,0x1001001210001,[.raw 2 0x1f7ddfd 32 0x13202068733012c1f2b012a01290baa2204ec1e141c141a02c0100a0f129517]⟩,⟨2,0x3e5defe6f42f5a8f7f64,0x1001110121000,[.raw 2 0x1f5777f 27 0x136021932192f032c022b32230a211e200a1f0a1d0a0e140d7d17]⟩,⟨2,0x2e4f749dc2aa8aad354,0x1101110121000,[.raw 2 0x175777f 36 0x136020b0403903501c8324b31039030132c0b2b0526142101be206e1f32191e0d06a019]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t293.length) := [(0x300de61532ccd7967dcc0,3,13),(0xab0b6c25bddbcdbd22ac,3,15),(0x1b54674c6f025d0f3934,3,26),(0x117319627d99b076f5634,3,31),(0x2a23756fffe97d39bdf6,3,41),(0x1b1cf50b3ae8e8de97d6,3,43),(0xe98b1e22a7391cda2c64,11,16),(0x16e6ca31b068444cb0d04,11,18),(0x10daa4b1dfda771737390,13,14),(0x9e40febdfdaaeff687fc,13,24),(0x5e10a6c55308d5105a8,13,38),(0x20dde41becd2ed91f978,13,40),(0xd5741cd67427e5ac33c,13,43),(0xba572067d7fb6149536,13,44),(0x690f011acf482cc3d5c,13,46),(0x49e041b199590ad7dc0e,13,51),(0xf05aeffac508c35f98,14,38),(0x7a2a414aa6a842c74f4,14,44),(0x9be3c1dc5324891e84c0,14,53),(0x208bd7de15de05398aa4,16,18),(0x7c3b3be6c2ff5622068,16,24),(0xdb6f42f82193e263e34,16,43),(0x161e7401aa9dc10c2b28,16,44),(0x101355a773375efd07824,16,46),(0x7333ce5fe6a335d22690,16,51),(0x169fa173c5a25a32a556,17,44),(0x20e082f462304152e580,17,54),(0x22279f36f659758323b00,18,36),(0x415268a11340bfead66,18,44),(0x4283295a0b7fea5b8d08,18,49),(0xf572312fe33914047898,18,54),(0x489eda00a37ce841ee2,20,44),(0x5ec997723494a82a3282,22,46),(0xe6c7eb51844804ce6d3e,22,54),(0x1d1cbd2beca2c3583a35e,23,49),(0x20baf7af77893b0475c70,24,35),(0x774df826732dcc87b70,24,44),(0xb248d623d73454ab324,24,49),(0x4b83c99bc9a7b814b582,24,53),(0x41fa00e4d5c5b815fc0,25,25),(0x229373f85bcca62a251c8,25,35),(0x4a715518a72965c38098,25,54),(0xb41c4469b7666ea09eb0,27,35),(0x93caf46ada064afc39f4,27,48),(0xae076080c817156bdb00,27,49),(0x5b0853a3ddd49be79908,29,29),(0xc45489c5a2cccf7ffca,29,44),(0x1206917aa4d03bcd4388,30,30),(0x4c1f135e30b351213678,30,35),(0xd62e01a43a55f9e067a6,30,46),(0x3d7392436fafb35e0d22,30,51),(0x2d106bb29c08958128d4,30,54),(0x15cee222d1dcfe6b9aeb4,31,35),(0x488dce364115562459a,31,44),(0x1145a5af075e9afe17994,31,48),(0x18a3e7a92055748d6e18,31,49),(0x6c5ef150b10552d747c,32,43),(0xa954590e14985170601c,32,51),(0x28f29d16ed0e42b841ddc,35,51),(0x184ffc07240216d87b9b4,35,52),(0x12455581f0f7fea439f,38,38),(0xe6b121614e4fe630ec,38,43),(0x154e78e478d6db9b53e,38,44),(0x2fad143b1b8b25d80c,38,48),(0xa80147c804fbd43e88f,43,47),(0x1c6b632b870c0c2b2ab8,43,48),(0x1804cf688f2357efd928,43,49),(0xf9eea7c21d92c52f98b,43,53),(0x3975c16657806f028672,44,49),(0x176c61d547751b3fac9,44,51),(0x2fb62947065027b2bd70,44,53),(0x22ef420afc8b9fa0359e,48,48),(0x6630ce9ead6c586ba235,48,51),(0x3a931c6ba36a96adc871,48,52),(0xaa533f10f38736caaecd,51,53),(0x15740e5d58f039ba3e5c6,52,52),(0x6b9d42ad8d35e294838f,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t293 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N293

namespace W113Vega13.C12.N294
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t294
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t294.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1519833b9e350af97c,0x20110101100,[.raw 2 0x3fd775f 12 0x12e0201310130012f020b08]⟩,⟨2,0xf5b7f4a7acbbffc,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0xc87ee813ff1e2fab0,0x110110201110,[.raw 2 0x35d7f57 32 0x68733012c1f2b012a01290baa2204ec1e141c141a02c0100a0f129517013202]⟩,⟨2,0xe3d0419e6949a838,0x120110101100,[.raw 2 0x37d775f 12 0x12e020b0401310130012f06]⟩,⟨2,0x38774641686359170,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0x13309a1dac4b8dcbb8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x120501a64f75d1b4,0x1020110100100,[.raw 2 0x1fd77df 14 0x1340131012f060130020b020306]⟩,⟨2,0xad1e298b1abc8657c,0x1020110101100,[.raw 2 0x1fd775f 8 0x12d020130020b04]⟩,⟨2,0xb4887b3a2dd389320,0x1121001010011,[.raw 2 0x177ddf5 12 0x1310130012f020b08012e02]⟩,⟨2,0x366c86e075d428a06,0x1001110110200,[.raw 2 0x1f575ff 21 0x32c032b022a02290226192532187d0f0136020304]⟩,⟨2,0x67ebb7e61f9bdb716,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013602]⟩,⟨2,0xbf11c6f59a320cae4,0x1010010000112,[.raw 2 0x1df7fd7 8 0x135020128020b04]⟩,⟨2,0xe52c71c5bbbc38ab0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x131020136020704]⟩,⟨2,0xbac21379b991f3c00,0x1101001210011,[.raw 2 0x177ddf5 27 0x72c02de230420021e041a02164c134812020e4a0d02ed15012e02]⟩,⟨2,0x33212bfedb53b1938,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t294.length) := [(0x5912369257fef07a78,3,13),(0x60bb78fccfaed24104,3,15),(0x2404aa95a147290d8c,3,16),(0x46bc9c3830289a9f18,3,23),(0x3fb5b60a1fce84c800,3,31),(0xd9b9d8327c234451e,3,41),(0x77262e6803b3b425f4,3,53),(0x1aeb60fb7bd6ffcbb38,7,35),(0x3946fe8dfdaad8694,7,38),(0xcff3b254cf33f2ac38,7,48),(0x1e819f03b2bb19838,11,15),(0xf8d40ea98928762f0,11,32),(0x6b745ddd71fc126f4,11,38),(0x4a1ca9f7a69130b98,11,41),(0x96c961c8dc059af4e,11,43),(0xa766cc443a2f55752,12,43),(0x265a5b3b79facb1e44,13,14),(0x1887447161990a8c64,13,24),(0x91a5f064c10f49be4,13,31),(0x11594f2b2be3f818,13,38),(0x306afd67e640135c,13,43),(0x2b05f0d3d5ece0418,13,44),(0x15f102eb208e3488ea,13,51),(0x1880e68107c0b7552,13,54),(0x2ab7db775f02c62be,14,44),(0x389805ca4a6220d8,15,43),(0x2014037ff647cdb5b4,16,18),(0xa3b40f0d4245faba8,16,24),(0x23c07a177a803289d8,16,34),(0x43a2411d4367ef27a,16,44),(0x255716266c65c36aa6,16,46),(0x2cb2f91f4c9af0f80,17,44),(0xc134b7b043b0bce74,18,18),(0x270d90515b155ab2d0,18,36),(0xc90c815e00f56742,18,43),(0xee52de2b460a01cc,18,44),(0x253db539bd73658d8,18,47),(0x1a5e2b1406ae984de4,18,49),(0xcc7c1dcaf08a81158,22,24),(0x13c4afd12e0c35b2ac,22,51),(0x4bde017d2b6fa5db90,24,35),(0x8eb9fff2f6c32b66,24,43),(0x1dd51dbf8bac5efc2,24,44),(0x4e93ea964331e539cc,24,49),(0x2b76aba72ac33808b4,24,50),(0x4fc4e1e9e310acaa70,24,53),(0x19afb3945eb01b2fb8,25,35),(0x30032388efa164b5ac,25,50),(0x10a2db1106561369f0,29,29),(0x1ce6d9b69caf844ba,29,43),(0x122f5fa56a9adae72,29,44),(0x2108808c988b774d4,30,51),(0x185ceb0c4807c0fd80,30,52),(0x4e31c051f6de7e7518,31,35),(0x153ac93d51c0d774,31,38),(0xc67dcad311d64bc2,31,44),(0x11b427c864837e3dd8,31,48),(0xd8462663635b13b5c,31,54),(0x12fe67446fe97169c8,32,36),(0x3fd2c4dc16b35b0568,32,51),(0x441781d23625a2df68,35,36),(0x94519b2b408254078,35,51),(0x281920983a93bf686,36,43),(0x232a1fa08224ac702,36,44),(0xcb300e0811ae0fb780,36,54),(0x1bd4a7c8e531772f,37,44),(0x2fa52ee13031733c,38,38),(0x635b60c79552499c,38,43),(0x1484c4be43acd08c,38,44),(0x1a9a0553506a158de,41,51),(0x10e590089083c225,43,43),(0xef46b33cc6cff5c5,43,47),(0x6032daa7283396fdf,44,47),(0xf86fb738ec5c2f89,44,51),(0x1d7a7dcec07e9f0812,49,49),(0x5325383196eafcc1b5,52,52),(0x2026f5dee42a905bbc,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t294 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N294

namespace W113Vega13.C12.N295
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t295.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7354cdeb5033fddbe784,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x1e6674f0f20dc3312fa6,0x1110010000211,[.raw 2 0x15f7ff5 11 0x12f02012c192801261907]⟩,⟨2,0x6925f34e5d1a2121de,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013102]⟩,⟨2,0x24262626935163ef3718,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13102012f02]⟩,⟨2,0x6866fc58445cbdd116fe,0x1020110101100,[.raw 2 0x1fd775f 8 0x12d020130020b04]⟩,⟨2,0x81a58a41149bfd9d6bb0,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x1c08ad911c100e18654e,0x1210010000111,[.raw 2 0x1df7fd5 6 0x12f02013502]⟩,⟨2,0x7a6b6c3ade043ad03c3a,0x1121001010011,[.raw 2 0x177ddf5 12 0x1310130012f020b08012e02]⟩,⟨2,0x3034a912f75b685b0398,0x1101001210011,[.raw 2 0x177ddf5 27 0x72c02de230420021e041a02164c134812020e4a0d02ed15012e02]⟩,⟨2,0xcb41dcc619194df2f82,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0x85a0742178c141d31c60,0x110110201110,[.raw 2 0x35d7f57 32 0x68733012c1f2b012a01290baa2204ec1e141c141a02c0100a0f129517013202]⟩,⟨2,0x15d485bcf835cd193304,0x1010010200111,[.raw 2 0x1df7fd5 31 0x4b340196323230642f192d022c032b141f0a1e14191e163c1001e119013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t295.length) := [(0x56a3d01cc4233c97dddcc,3,7),(0x33fc210980031817b894,3,13),(0x2548b5e2076cff7079114,3,16),(0xbd66bc6f20af19e2d1a8,3,24),(0x3ba9ecb3ff305ebeed6c,3,25),(0x366a0dad52d0aa0b351e,3,41),(0x85bb0a9f6a2cb23ab770,3,43),(0x5dd1bef3a712d6d7c8470,3,51),(0x67772f4499c02bc77ac34,7,35),(0x809b4c37cfae32954ca,7,38),(0x5f32897931b87a4152514,7,46),(0x7c1f55e50bfc0bb671714,7,48),(0xedd7f81bd80884143acc,11,16),(0x1581e49a5025a94801dec,13,14),(0x91e105a38b96ca4471c8,13,24),(0x2e59a70bb606d44ed36c,13,31),(0x4eb0ad1cea8e1a6323e,13,38),(0x14bab19c4aac98e390de,13,43),(0x1407599e4df87a7f6060,13,44),(0x15afadac316b8340f44,13,51),(0xdd0a32966cd97602cc0,13,53),(0x21007e8447939b6826f4,14,29),(0x4c50bd2031200dc6e34,14,43),(0xbf92ddd53b2cd987036,14,44),(0x25adb865f679138ee3a0,14,49),(0xbfdd44500f6b0e9fa500,15,47),(0xe0692c4bc4700c07b22,16,44),(0x3e3d62499596e086356a,16,46),(0xe231a38b32182796cf30,16,51),(0x10ba93e45be2442aa63c,17,44),(0x289a9ea1fbf3af8486e8,18,18),(0x18706a76bcc56962b6f28,18,36),(0x1a912a8d95a43e5a2310,22,36),(0x33cb29fed5eb70d8be0,22,52),(0xb4435cea144fc9d3da6c,23,49),(0x17279bddd641eca16230,24,24),(0x9715f8d51223aa1b282,24,44),(0xb787c11c77b40f59121e,24,47),(0x16a184bb37dfe04a809f0,24,49),(0x280a44fa538fc7c3062cc,24,50),(0x1449005d354bd4be1f6c,25,25),(0xa921dc2f62c256c32600,25,50),(0x606adaf1ee835fb5414,27,44),(0x736fd1b6ef4e769442cc,29,29),(0xfd28a06d908abd76568,29,31),(0x241e8962ac3a204bf52,29,43),(0x6af838284cd34a6ce16,29,44),(0x1644089b5761cfdbf7ec4,29,53),(0xccb42cab2d75d4bbe74,31,32),(0xb2b62bea5cb35c6cd40,31,38),(0x1034c60eec32d32c540,31,44),(0x8d2f388e0266689217f2,31,48),(0x92a0ce529e3bf1194518,32,36),(0xad19e51e4d324a6d5da,32,43),(0xe8c7a66ea9f05e0625e8,32,51),(0x31f2d39b061b96330108,32,52),(0x1e2bbef3b0326169d8b72,32,53),(0x2658f526d1324bb810818,34,34),(0x5e134e2876f4df5cc1a2c,35,51),(0x1476ff33a137291a8d0b6,35,53),(0x119c500ec60055cb0b1a,36,44),(0x33438364147b621b74020,36,46),(0x4d85e44f8604b70d41c2,36,50),(0xe2f03fa351e908a314,38,38),(0xc3aaae09399c07eb8f,38,43),(0x1309c70c70b77688d74,38,44),(0xb69f10fff37edd31ac2,38,51),(0x5eb5f4bd1754bbfd91,42,44),(0x54f9877ec88f4a91ab35,43,47),(0x868e1f4d2dbf93b9143,43,48),(0x19e9ef229790e315ae84,43,49),(0x1f65f1142c5958012b2f,43,53),(0x208c16c850d2aa6957,44,44),(0x368acd92b357328d4de9,44,47),(0x179a19db62740c7b3340f,46,47),(0x1cd164e7c2249f56decee,46,52),(0x15b3897d1f6c8899d6858,47,53),(0x1a6954ba843624eba5eee,48,51),(0x13749d1219bc9190666af,48,52),(0x35cdcf25c0740eb62633,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t295 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N295

namespace W113Vega13.C12.N296
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t296.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x89ba1eac0f8662d0,0x1000110121100,[.raw 2 0x1fd775f 35 0x7d33042c012b01c8240a1f0a1e6e180a10280f0a0d01960701c80302de190130020b04]⟩,⟨2,0x24bbd22b51c88d34,0x1020110101100,[.raw 2 0x1fd775f 8 0x12d020130020b04]⟩,⟨2,0x6f6c750351d3d59c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x51e13aa025a0b6ac,0x1121001010011,[.raw 2 0x177ddf5 10 0x130020c020b06012e02]⟩,⟨2,0x3a23e72dc9c01d18,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0xe5460dd8d0d2f18,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013202]⟩,⟨2,0x346c8bbf9a88e24,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0x6e32df77c89acc,0x1101001210011,[.raw 2 0x177ddf5 27 0x72c02de230420021e041a02164c134812020e4a0d02ed15012e02]⟩,⟨2,0x1eee6d2008ccaba8,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13102012f02]⟩,⟨2,0xa38cec0d9c8608,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x904b16954e246b4,0x1101111200,[.raw 2 0x3f5d57f 11 0x12c192801261907012f02]⟩,⟨2,0x284ab6d7db9a0448,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t296.length) := [(0x409df53fc471e0e4a,3,13),(0x14ef9cc8842dfd2b2,3,16),(0x17426152283302ce8,3,20),(0xd29ae2428698fe40,3,23),(0x2c93bd9ea6781ab68,3,24),(0x2801d57f9f482b500,3,31),(0x34c7d8b977bdf2df,3,41),(0x3734280653ffa59,3,42),(0x2917a2f92709ede1,3,43),(0x3c6d53e94b58b76f3,3,47),(0xfc15c0720a8efb58,7,14),(0x3ad8ee44976a3ae88,7,35),(0x1830553fed19274,7,38),(0x2a5b9025842c2641c,7,46),(0x8415e033f33b9077c,7,51),(0x3024068e3a37c1a48,9,16),(0x609c309be2b2204,9,41),(0x79e96ec34b197b8,9,43),(0xc7df124714c02be0,11,15),(0x1f639a4decc419bb0,11,16),(0x1282b96c172fd790,11,17),(0x5fbf987d5b727d48,11,29),(0xfcd8438e9c207760,11,31),(0x10b9da70b10878e50,11,32),(0x2c43d8a5fd832ac,11,43),(0x4af5b22147c22a94,11,44),(0x22518fb03d9e4894c,11,47),(0x85d026c289f7d014,12,44),(0x4dae03d70d516268,13,14),(0x4e685738c740cb18,13,24),(0xe0209b38cd146c,13,44),(0x369dfa98da24814,13,51),(0x940ef274a2207090,14,24),(0x3f62ea9f9109be70,14,25),(0x4223a3eb0f31458,14,44),(0x109b4bee0bd48208,14,47),(0x77f63b8a926d3d20,16,35),(0xbea7cc13f2c92dc,16,43),(0x1031f42daf3532f8,16,44),(0x282b13eef695ce6f8,16,46),(0x7a806f88bbbddfa4,16,50),(0x6bb114e2a9c446f0,18,18),(0x4eea42a8e1889e0,18,29),(0x7949edbe3f8cf4c,18,47),(0x41fed7fec9538280,20,25),(0xc5479cf15017ea8,20,46),(0x8902be0b5fdcb040,24,24),(0x90e78c1c26cd8380,24,35),(0x68a406932cab590,24,38),(0x84c3a9ba8f71c0,24,43),(0xf68349d203c9c18,24,44),(0x8b9cd694f5b96bd8,24,46),(0x18223dde5c2d99374,24,51),(0xe525a6f53cf9680,25,25),(0x222bb9d224bc414,25,37),(0x8bd08773cd80d9d0,27,46),(0x4f05cd257807a20,28,29),(0x772ec80b13e004c0,29,29),(0x52751a86dfa9ab80,29,34),(0x49dd4dc2d609f48,29,44),(0x5ea257e8465e6f8c,29,46),(0x8768d48ef66227e0,31,35),(0xea76773eda74508,31,37),(0x7638dff8d4cc4a0,31,38),(0x119c0123514daecc,31,44),(0x197de48f63338e160,31,46),(0x7a6c56d83b7702f8,31,49),(0xa80637c7c74821d0,35,36),(0x18f860027a9beb88c,36,50),(0xda110dee9ff94624,36,51),(0xe1b9537760edae6,37,44),(0x1d936cab9cb67b0e,37,46),(0xdca286ebd50ba96,37,51),(0x1e097bdcdafd40,38,44),(0x80068ced446322,44,44),(0x413082269322f3a,44,49),(0x518ead03ca2b52e,46,46),(0x1f35efdb5130ad57e,47,47),(0x3d26c67f82366088,47,50),(0x968cc4ca6d8fe826,47,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t296 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N296

namespace W113Vega13.C12.N299
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t299
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t299.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1ed282f0e20e71750,0x1101211000,[.raw 2 0x3f5dd7f 31 0x12f02492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0x136a1f41e2b1071d0,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x62920412a6ebd6d60,0x10110101200,[.raw 2 0x3dd777f 28 0x12e021d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13]⟩,⟨2,0x41809a9325beacbb0,0x1201111000,[.raw 2 0x3f7d57f 11 0x12f021930012b012a1907]⟩,⟨2,0x33fc42477c5f102d0,0x1101100121000,[.raw 2 0x175f77f 32 0x13102322f01af2e322d0b2c0b2b02261420281f141914156e0d01fa06029319]⟩,⟨2,0x12481b1459c56dcb0,0x1110210001110,[.raw 2 0x15f7f57 11 0x13002192f012b012a1907]⟩,⟨2,0x13260e79adb128030,0x1110210000111,[.raw 2 0x15f7fd5 11 0x1930012b012a1907012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t299.length) := [(0x3098f05e5c3f47e60,3,13),(0x39ebaa59b20ab4560,3,15),(0xf8d04b01a08e4da90,3,16),(0xcbe0399724e7437e0,3,25),(0x280e5ff1040779e40,6,27),(0x4a6dfd1a44eeb10f0,7,13),(0x685bddd46b97cc4100,7,35),(0x4f5d62ee799c94a20,11,31),(0xcc96732ffb7540c0,12,20),(0xf7ce9a65e43621840,12,23),(0xbfc05157ab31a9c80,12,24),(0x6e3473a56220f4bd0,13,14),(0x1496f5ec2bd12bd10,13,24),(0x21c1b8a4d5d693520,13,25),(0xeb13ab94956f43f0,13,31),(0xc0fdd701b192678,13,38),(0x7442653996aa724c,13,43),(0x1796e7ee5ce35798,13,44),(0x7d8a06ff6cba88f60,13,45),(0xf57fd154945923008,13,48),(0x10c3e2a96636fcd80,14,21),(0xfb3312bfeea71c10,14,25),(0x182aa9b498afdedd0,14,29),(0x14ca19212dbefc1c0,14,32),(0xa05869a1cfb7f6c8,14,38),(0x16a9d9e4444e30820,14,45),(0x1ab6dce1bfcbfb070,14,46),(0x3f61764e0256414c0,14,47),(0x12379d97e5c011420,16,31),(0x4364fa29e0a55990,16,43),(0x5a21bac21be8a710,16,44),(0x71926aa56f8bc3d20,16,48),(0x29d548f67cbb7dc0,17,29),(0x1aec3e8eb66a7e26c0,18,36),(0x12fe7ddb633badd0,18,42),(0x370513c8274f6f0c,18,43),(0x4d66bbcb75064540,19,44),(0x450e1875e72ba87c,20,43),(0x3d3a054ee66b1ac8,20,44),(0x1e35bb2a4e7763e8,21,44),(0x2074ef1123e693ea0,22,35),(0x10a03e5004687f980,22,36),(0x1d7ca7fe6c6315da0,23,36),(0x8349f4cc0de3c6c8,23,44),(0x538ae016345e7dcf0,23,45),(0x16a32ad34d94359a00,24,35),(0xb463efee1bd0bfc60,25,35),(0x57a8b3f0a91b03ac,26,43),(0x176bc177e67cc458,26,44),(0x1c6483d61f6c95d60,27,32),(0xd5309805dae812a40,27,35),(0x1b94fef1162ffdee0,27,36),(0xb468380126182,27,43),(0x3e7deabd49d1d01e,28,43),(0x1d7ca7fe6c6315da0,29,36),(0x4625202a9c6b75450,29,37),(0xa37eb942639930,29,38),(0x1b2f6dc39b4c99d0,29,43),(0xe854b4b82a975ab10,29,47),(0x5961f47cc013867e,30,43),(0xc73ee3e4f18d726c0,31,35),(0x2af9c791044329e40,31,36),(0x25dfe39440fd8f8c,31,43),(0x46d372b80295879b0,31,48),(0xe854b4b82a975ab10,32,48),(0x871cda1a3d710c3e,33,43),(0x54a5c6c6cce7df20,33,44),(0x553702f9457b64ac00,35,49),(0xe891263d870ab4540,36,48),(0x41dfd7227fa2a9be0,36,49),(0x64b80b54eba6ae2f4,37,47),(0x11d20cc7b24d5ed3,38,43),(0x104c3eb0cb32cfec,38,44),(0x23168bb25fa68f98,38,46),(0x3112122632dfe4c54,38,47),(0x3f8268b625c0fa5,41,43),(0x592637ac4849c8c,41,44),(0x891b4991c76acc0,42,44),(0x4cfe4e57ba94938,44,44),(0x42bfb8645db116ca0,45,45),(0xafeece5333f3c2208,45,46),(0xd0db303782ec3a858,45,48),(0x65595a2572d720a98,48,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t299 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N299

namespace W113Vega13.C12.N304
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t304.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xdbfd76f84113d6c837e00,0x1102110000,[.raw 2 0x3f5f5ff 12 0x132020131020c020b020308]⟩,⟨2,0x38598c5890ee83d186d80,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f020131020c020b06]⟩,⟨2,0xf98f87239663a76bb4b40,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f020c040131020b04]⟩,⟨2,0x10d4a5d9376be5955e4980,0x2101110000,[.raw 2 0x3fdd5ff 10 0x132020134020b020306]⟩,⟨2,0x468a0f7021fe62f7c1c80,0x2101111000,[.raw 2 0x3fdd57f 8 0x12f020134020b04]⟩,⟨2,0xbdbedc88b8bf614b81220,0x102101110000,[.raw 2 0x37dd5ff 10 0x132020b040134020304]⟩,⟨2,0x641c84a1a4e01264644e0,0x102101111000,[.raw 2 0x37dd57f 8 0x12f020b04013402]⟩,⟨2,0x1130872b740ce9f6436700,0x101201110000,[.raw 2 0x377d5ff 12 0x132020b0401340224020306]⟩,⟨2,0x24f766db8c0c2a68024980,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x5cf2258640ddc6a85c700,0x101101121000,[.raw 2 0x375d77f 30 0x12f020b04323004f12d1d2c1f2b1421141728151414280f02a20d068715]⟩,⟨2,0x998c13c94629bbd9d720,0x1110012000111,[.raw 2 0x15f7fd5 10 0x131020c020b06012f02]⟩,⟨2,0x93fa8cd3e687a741f8c0,0x1112010000111,[.raw 2 0x15f7fd5 8 0x134020b04012f02]⟩,⟨2,0x3e1aba8d960bf95335900,0x1112010001111,[.raw 2 0x15f7f55 10 0x134020b020306013202]⟩,⟨2,0x143bee77e6a08e998bce40,0x110210000111,[.raw 2 0x35f7fd5 12 0x1350224020b06012f020c04]⟩,⟨2,0x9b4c266df4280e83a92c0,0x1010010201110,[.raw 2 0x1df7f57 30 0x13302030401c832072b022a642364220a1f0a1e321b461202ac0b02c515]⟩,⟨2,0xe46ebb1a68dfe69c97c80,0x10110101200,[.raw 2 0x3dd777f 28 0x12e021d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13]⟩,⟨2,0xd52d00ca473c2d45ce180,0x110110101200,[.raw 2 0x35d777f 35 0x12e020b04643406eb2f2b2c252b28212817281514123c1102ca0e3c0d0dd60c08b319]⟩,⟨2,0xa0fc34068da7fe1fd0ae0,0x1110010020111,[.raw 2 0x15f7fd5 28 0x102c202b03291e211e1a01a01001be0f01be0e01a00d06eb13012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t304.length) := [(0x8fc01e14d0bb5bbacacf40,3,26),(0x277f9f265e259c911a2e30,3,38),(0x45bf2ec1fc37fd61fc7a0,3,41),(0xc6b6a44f5a1d82e6a33480,7,13),(0x863a99b4f99f79b67c00,7,29),(0x8023b615524342c3d6c80,11,13),(0xa1bbc9da84bec1e31ba400,11,18),(0x14e8a99006d3a50e81f4b0,11,44),(0x3108ff558a8c7f9b231c00,12,23),(0x3eb81be40cae905faed980,12,24),(0x597a91678975dbc5c7200,13,13),(0x26cbccfaff51e20040a680,13,14),(0xfadb9ed7d35401fde00,13,31),(0x2258034046d49461770f0,13,44),(0x32fe1f40e9d0fd298ce020,13,53),(0x6456618154d8288254e00,14,38),(0x23a8278d7ed5a3b6e27a0,14,44),(0x1c92c98a0c7816c3f8cf80,16,16),(0xbce8de88f05710ab4ff4,17,43),(0x30c2f33819bdb5603a3a70,17,50),(0xec1b87ce0b5e5ddcc3e40,18,18),(0x1631714382835b23c3e580,18,25),(0x3c3be1fb4d9431766af4d0,18,50),(0x49d8d13b2b059221df2b0,19,44),(0x19f3d1ab20afe70a8de54,20,43),(0x40fe3a8c8f860ca4168740,20,47),(0x1a588ca7c8f6760f52c100,20,51),(0x1ca1ab592193d5d3eddac0,21,47),(0x8b0c91791189d0ba812040,21,48),(0x2d72c1bfa83c5fa87ec80,23,43),(0x3b59eb817352bf0a574180,23,51),(0xb3da37dde986be969b5000,24,35),(0x2edcb06b19d786bf36c,24,43),(0x12758c9ee677aa27b530,24,44),(0x66561136d6e51fe82ef2c0,24,51),(0x1ad8852431ecb1f14c00,25,25),(0x2c3d0d7706a2abd8c3cb00,25,34),(0x22983d892ef15e8742360,25,44),(0x34a69871787fb2f622ebc,26,43),(0x1c01f8afc8c308e09c9b0,26,44),(0x6077f6395154f4f0cba,27,43),(0x24afd90890953a34ddf50,27,44),(0x358085ae6e2d09efd24e6,28,43),(0xd8ead37e08055d85f900,29,38),(0x3f81699430ef1d3c12ca40,29,46),(0x5465da1e9e58a8c67d140,29,49),(0x3d3a900f9e900523edada,30,43),(0xaf0261d4da224adad97100,32,48),(0x5d5b790615711a5fcdd920,32,50),(0x1b64e45d6d36e078c9b6c0,32,53),(0x3e4ff16ee8ad46e942e82,33,43),(0x6abd1f8efadc26705e7240,33,48),(0xbb9242ccf99b5d5234a880,34,34),(0x1c442b6835621d60b93d00,34,35),(0x27a88274490626b72d6fc40,35,53),(0x3a88a9df7f1188e7d510,38,38),(0xb2e40439a4097d57480b,38,43),(0x6a84a57de820485774a8,38,44),(0x8d80f07d46e4753a96dc8,38,47),(0x1325e962fa5815f598d90,38,53),(0x77c2c49b989e0978a87b,41,43),(0xb1655b20175ffb8c080,41,44),(0x2d53b83dc599e4aa9d52,42,43),(0x8c2c7abca7baab08df1a0,42,50),(0x42278eae51fd8579b984,43,44),(0x50ffeb62d7d7caafb68,44,44),(0x21358bcd862737fbff3490,46,46),(0x46ce3f8403969509531b80,46,53),(0x243423b30ae91a72abee60,48,51),(0x620899e6033e62e94e9df0,49,49),(0x730787ed1bc1e6e13f6570,49,53),(0x3eebce4b646174a44c7570,50,50),(0x5dee054429d084feb9d260,51,53),(0x2696983d6b25ddd15be640,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t304 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N304

namespace W113Vega13.C12.N305
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t305.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3b6aa0a8ae0cb62c0,0x2101110000,[.raw 2 0x3fdd5ff 10 0x132020134020b020306]⟩,⟨2,0xf9607dc1f73cbeb40,0x1201110000,[.raw 2 0x3f7d5ff 34 0x132020f9e30342b1a2a01290a21028e1f0a1a0284160a14028e120a0f0a0e0fb719]⟩,⟨2,0xb23e5c93e9646e80,0x102101110000,[.raw 2 0x37dd5ff 10 0x132020b040134020304]⟩,⟨2,0x697882790fcb7c0c0,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x1a1ff23dbae88180,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13501340132060131020b020306]⟩,⟨2,0x1bbddbc4ea9662980,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1350134012f060131020b04]⟩,⟨2,0x162ba0d76dc4b7980,0x1101102110000,[.raw 2 0x175f5ff 14 0x13501340132020b080131020304]⟩,⟨2,0x1b1a8cb9e38dae140,0x1100102111000,[.raw 2 0x17df57f 8 0x135020131020904]⟩,⟨2,0x15ddbe9392acdb180,0x1012010001111,[.raw 2 0x1df7f55 10 0x1340203040132020b04]⟩,⟨2,0x2a9b6cf219f7a0100,0x101110200,[.raw 2 0x3fdd5ff 32 0x1af3501af3264317d2e092c092b042a042614110a0e0293150134020b020306]⟩,⟨2,0x1ac13424b25b5ab80,0x100101110200,[.raw 2 0x37dd5ff 34 0x2c53502c53201e12e112c112b062a08266423281f460e058a0b03a9170134020304]⟩,⟨2,0x15e1c8295938c8440,0x1110210001110,[.raw 2 0x15f7f57 13 0x130021932012b012a19283209]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t305.length) := [(0x1c6b0ea390bc17a580,3,20),(0x192ea8874bd931280,3,24),(0x76e42913f6d4b2d00,3,26),(0xe643e9359b8a9a00,7,38),(0x198797075c58904b80,9,13),(0x44e920cad1c81fc80,9,38),(0x347b9532f259b32900,11,13),(0x996a4b8a909693480,11,14),(0x566e7c27c86ed4900,11,30),(0x74eb0669d7bedbb80,11,31),(0x3394f0eb1d0b4174a,11,44),(0x38f4c45e0be841840,13,13),(0x2422d092340e27380,13,24),(0x2735e3e3e369e4680,13,27),(0xc182eb66e531f340,13,43),(0x178e3a784243360,13,44),(0x2fa6617f985724440,13,47),(0x4766a750ac30ffc80,13,50),(0x1f0b5000b63aef40,14,38),(0x9fee8d6d94c850dc0,14,46),(0x294326e059de5ba80,16,43),(0x14bacf79e3f35306c0,16,48),(0x217dbe1946da7c3c0,17,47),(0x383c626872dea7180,17,50),(0xa54bff316b3f6140,18,18),(0x17cbdf5b598f8f9880,18,34),(0x6c8744c2412e267e,18,44),(0xf5a9832571581bdc0,18,53),(0x192ab44918124df740,19,50),(0x3b5022dce70b157c0,20,47),(0x75aeeaa2662f4dc0,21,43),(0x2a07284e39eb58e680,21,48),(0x49495a9c6a79dad00,21,50),(0x449a9959ca60e52c0,22,47),(0x17d0fdd993a524380,23,43),(0x78b3682a38728480,23,53),(0x21abf4e5c9a865af80,24,35),(0x61d882d5c1e8d650,24,44),(0x8f81719a1f30302c0,24,51),(0xdba45edff245cc00,24,52),(0x8ecb0257b1484b5c0,24,53),(0x63a573129aec8fa00,25,34),(0x127dbb1e74b5e130,25,44),(0x7aeb90f58935e1fe,26,44),(0x2cec33e1feb6eb80,27,38),(0xa142693854ae86f0,27,44),(0x73c0c5a2e333685c0,27,53),(0x18a270d558c14f180,29,31),(0xb570813306245abe,29,44),(0x1fcf8bbd08d715a500,29,46),(0x19331f4daa5189580,29,49),(0x52d816fbc80a14e,30,44),(0x134f7f870a27c0e280,30,48),(0x5fd38548390efa80,31,43),(0x10d1a5eabf87b0e140,31,48),(0xd4e10d5ad73d19cc0,32,48),(0x1d47de9b59a1bebc0,33,43),(0x302a77ca61a5a5fc0,33,48),(0xba05ac4e411aeea00,33,50),(0x14b770813fab3d30f80,34,34),(0x22c6ddc588e28d20,38,43),(0x9a22a4b105b965b,38,44),(0x15f107bb79e0368c0,38,46),(0x3c186d5a1fa643c60,38,47),(0x4366f6d06bd447c0,38,52),(0x1f40e0b77bfabc0,41,43),(0x71ddc5769051ce8,41,44),(0x1d1da3d4ae839c380,41,47),(0xc974fbf5ef1c440,42,43),(0x9d34bdc02d1f298,43,44),(0x258f957ef45f01a0,43,45),(0x93f888234d8e3700,43,48),(0x109016f7032d07420,43,53),(0xf7bcd4124a1e9d6d,44,47),(0x251c3e08075a2e9c10,46,46),(0x2cc6ffd4b6bbb0c400,48,51),(0x9a949ced1386896ae0,48,53),(0x252a5f90ed1baff260,51,52),(0x882c6baab36838f40,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t305 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N305

namespace W113Vega13.C12.N306
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t306.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x316813d041ca41d28,0x100101211000,[.raw 2 0x37ddd7f 31 0x13402323319320f2c112b112a0f290f2632220a1d0a1802d416140e078419]⟩,⟨2,0x107bd9be6c0b4cb9b8,0x100102111000,[.raw 2 0x37df57f 35 0x1340205d53105d52f012c1e2b012614211417141502b61404e20e0a0d0baa0c0c8e19]⟩,⟨2,0x5424ce1b4f58881a8,0x1101210000,[.raw 2 0x3f5ddff 27 0x132023c34032b14230220041f021a1c16041222101c0e020d5517]⟩,⟨2,0x324e22022bbd8d1b6,0x1101211000,[.raw 2 0x3f5dd7f 31 0x12f02492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0x9143fce8b9dc264a2,0x1201110000,[.raw 2 0x3f7d5ff 34 0x132020f9e30342b1a2a01290a21028e1f0a1a0284160a14028e120a0f0a0e0fb719]⟩,⟨2,0x1e5a4e35affdc3bd2,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x132020c040131020b020306]⟩,⟨2,0x7c9fc2302d66588a2,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f020c040131020b04]⟩,⟨2,0x10855d274427887cc,0x1101102110000,[.raw 2 0x175f5ff 12 0x132020c020b060131020304]⟩,⟨2,0xcc96487754e9f72e0,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x5cd3cc5d1e34336b0,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117012f02]⟩,⟨2,0x1624c841001a1af78,0x100101210001,[.raw 2 0x37dddfd 15 0x1934012b012a190701330209020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t306.length) := [(0x1d55901da723a3dfa0,3,15),(0x4951466f1d5fd0b5e8,3,16),(0x5e3435bbc36827b960,3,24),(0x1d6140a7ea4b66e508,3,26),(0x32abe41882bb60c5c,3,41),(0x33074cbffee56d94,3,42),(0xf64ac5c048276eff0,7,13),(0x12eeafbd188190580,7,38),(0x33300b938c2dd849f4,9,13),(0xfbd1b009b557445d6,9,38),(0xba04b1fc8113addac,11,31),(0x515e1bc19965b8d36,11,44),(0x4f62cf6dd68b82ef0,12,23),(0x3199e6d5a7003c97c0,12,24),(0x63359efe5769ffae0,12,25),(0x4450cebd1c860c864,13,13),(0x70cd355e1a5ca2498,13,24),(0xaa57aeddcc630c8f0,13,27),(0x3596db347df18e44,13,44),(0x117f193841b9770c90,14,14),(0xbf3d8a3b40c13e20,14,43),(0x3ddc96a7f47acda6,14,44),(0x186cc7a20e1a8a73cc,14,46),(0x9d09dbd98d19bf2c2,14,50),(0x14f0849a6e8665b2ec,16,48),(0x1a72cdd86635c42ed4,17,50),(0x7dce36b46fecf19bc,18,18),(0x4b49079c32ba03b18,18,25),(0x28b90cd6b40c91eb0c,18,34),(0x9d20a7b8608b27ce,18,44),(0x32205b148b848c092,18,47),(0x273eb212b53a6ad6fe,18,48),(0xa6455e28f0ff41484,18,50),(0x35603ad66125cded8,18,52),(0x3864321dc22a74ee0,19,48),(0x3807246d23d5e1f4,20,43),(0x476e116be9a5ba10,21,43),(0x4d933fd7e6f774367e,21,48),(0x75533bf7a7716c344a,21,50),(0x39a8cc505c266258f0,22,34),(0x1b63825449e742d66,22,43),(0xd7eabf5a7a67b18a,23,43),(0x159af694bf53af2b4,24,44),(0x263082fdc9234f0e48,24,51),(0x48b205dc4758f10730,24,52),(0x19642b2a7dc39e76b8,25,34),(0x5c9e9adde1e1a64d2,25,48),(0x110ec21b2288bf836,26,43),(0xe2e1b273c40499ee,26,44),(0xdb4afafb12ef2c78,27,29),(0x260bbdb9334cb5b8,27,38),(0x2dea677e781acc5c,27,43),(0x14ae1cf467d80a05a,27,44),(0x3b9768a41a3b8c3fe,27,52),(0x12c5354e7714410,28,43),(0x398e0271fe513620,28,44),(0xa1545b810b2416600,28,52),(0x1a6a7fb763e22c248,29,31),(0xffb7516f652ec8ee,29,44),(0x2c87270babd1e5866c,29,46),(0x2dca069a5029898020,29,52),(0x75dc9ae941b52166,30,43),(0x80ae5891163e056b4,31,52),(0x2f6fab1179125ab11c,32,48),(0x2a9dd502bfaba8f4c,33,43),(0x1d10b3ebd6ce2f11f2,33,48),(0x1202ffe586b039a5158,34,34),(0x2563a1513a696f751a,35,47),(0x56f9289a8da1e564,38,43),(0x42ddfdeeed9f00e,38,44),(0x1c11956e43fae519a,38,46),(0x3cc88467048820ca,41,43),(0xd73f2c40690fc73,41,44),(0x2cc7aab51eaa22a11,41,48),(0x3af2e7c5749e71b4,42,43),(0xfd14ef95ebdc3ab,42,47),(0x1ec6a532f5d63345d,42,48),(0x54d70037c67c8a5849,46,46),(0x37c93d731bada8d4ad,48,51),(0x4968ddc2f46e30b384,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t306 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N306

namespace W113Vega13.C12.N307
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t307
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t307.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xc64e24aa76da76572cf8,0x10210101100,[.raw 2 0x3df775f 13 0x12e021933012c0129320c1909]⟩,⟨2,0x3c132e5d742789efc4be,0x1201110000,[.raw 2 0x3f7d5ff 32 0x132020f9e30342b1b2a0a21028e1f0a1a0284160a14028e120a0f0a0d0fb717]⟩,⟨2,0x671e756d20f694d50c6e,0x1102110000,[.raw 2 0x3f5f5ff 14 0x132020133013101300223020c0a]⟩,⟨2,0x439b6a7804073e8d404a,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f020131020c020b06]⟩,⟨2,0x8232a10b2479e81a7baa,0x10110101200,[.raw 2 0x3dd777f 28 0x12e021d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13]⟩,⟨2,0x8fa85f46932374d5f832,0x1010110201100,[.raw 2 0x1dd7f5f 13 0x12d021933012c012932231909]⟩,⟨2,0x1df64e89e4e7ab2b63a8,0x1101001210011,[.raw 2 0x177ddf5 27 0x72c02de230420021e041a02164c134812020e4a0d02ed15012e02]⟩,⟨2,0x4dde82bae71c29df800e,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f020c040131020b04]⟩,⟨2,0x1f0d1552a8be10538ea4,0x101201010011,[.raw 2 0x377ddf5 11 0x1933012c01291907012d02]⟩,⟨2,0x263c981dadf926b25c4c,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩,⟨2,0x28327433bc301d11e908,0x1101100111200,[.raw 2 0x175f57f 15 0x1933012c01263222320c190b013102]⟩,⟨2,0x439c8c3253f6c4c7ace2,0x1001101210000,[.raw 2 0x1f5ddff 16 0x132020c04013301310130022302220a]⟩,⟨2,0x1a75d6bc88717301742c,0x1001101211000,[.raw 2 0x1f5dd7f 12 0x12f020c0401310222020b06]⟩,⟨2,0x67072e4ee0f9310c9332,0x1110210000111,[.raw 2 0x15f7fd5 11 0x1930012b012a1907012f02]⟩,⟨2,0x3f2eca38dff2b04375c6,0x101100111200,[.raw 2 0x375f57f 15 0x1933012c0126322219090131020c04]⟩,⟨2,0x59bdcf67a41bb23ec946,0x110110101200,[.raw 2 0x35d777f 35 0x12e020b0408b32f332c312b282128172815281414123c1103c20e3c0d10e60c09fb19]⟩,⟨2,0x187af124c15e02cb0816,0x1110010201110,[.raw 2 0x15f7f57 15 0x1300223041932012b012a19283209]⟩,⟨2,0x1d24fa0c90dcaff666ba,0x1010010100112,[.raw 2 0x1df77d7 10 0x1310222020c06013302]⟩,⟨2,0x317677b5ef01a0c1440c,0x1001101120000,[.raw 2 0x1f5d7ff 27 0x132020c0419331430142e012c012b2823021e0216020f0a0d1915]⟩,⟨2,0x14f26996d58373582c5c,0x1110210001110,[.raw 2 0x15f7f57 13 0x130021932012b012a19283209]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t307.length) := [(0x26427f9cca11b73093cb8,3,26),(0x31fb942dad08be734b88,3,38),(0x2955e7134c7ba336968a,3,41),(0x296356f87c9142e4929bc,12,24),(0xd8f70e401fe613f684ec,13,14),(0xef16d0389f574569ab54,13,22),(0x62f747e85500e27f7c,13,33),(0x36da9cc17083bb9c6994,13,38),(0x1b1c3a8a534ae6167e4,13,44),(0x1feda61a5ce246394a218,13,51),(0x899377340a03daef7a8,14,14),(0x2f48cca968f6356dba,14,43),(0xc5dba9509f5680b511e,15,43),(0x10d90b0e29a5e6dd5b180,16,16),(0x2625a90b620743e19e,16,43),(0x2fc0fc568184b062e37e,17,44),(0x124b565bd9911a0f59fd0,18,18),(0x71766517ee963ba1b7a4,18,25),(0xd0178d35f1e41606ef4,18,43),(0xcca6cdf1a2049fdd648,18,44),(0xbd41aff21a9fe6d52f4,20,43),(0x316e4e105bada50dfdb6,20,50),(0x1f02577f60613db0fb610,21,48),(0x3b12a2b2a41ff6788fc2,21,50),(0x6511b8623eace70df3e0,22,24),(0x3e6df1abf4d38136fb8,22,38),(0x1dcf16266a2c02f00f0de,22,51),(0x21dab72418f922f421ec,24,32),(0x75acd2618652aeb81a93c,24,35),(0x64ec1c8bde42cece214,24,38),(0xe478a9ab2ab978104dde,24,47),(0x5781b27ef70c1424ba4,25,25),(0xa6cd72823fa525bc7028,25,36),(0xfa816c024206e85d266,25,44),(0x679a0dd62b7dcaeb153c,25,47),(0x3c1df63d210895c4a0d14,26,35),(0x158422ffd35f99376918,26,43),(0x11261591db54a67155ca,26,44),(0x313be88152029c95364a4,27,35),(0x483653d3eba1fdd4734,27,43),(0x9898af7859d7658b804,27,44),(0x1a64de0b6a37ee6ae692,28,44),(0x1812e901d9cb2ced5790c,28,50),(0xbdcc52e2a8b258dd7732,28,51),(0x1c629bfc298861b1d648,29,29),(0x8bdda49657b36ae0f6e,29,44),(0x87e13962064218327c0,31,43),(0x6b64975e2c5bce1d8cda,31,49),(0x8edfa797fa514534f3de,32,48),(0x16f0cae930cfa8ae3fc4c,32,50),(0x51967f2118d77c142cea8,32,51),(0x12217715d0e048ebcc1a,33,43),(0x3af72d0456e27a265e366,33,48),(0x771505098a8b7f4747d2,35,41),(0xeaeb02496f9b56d4ea,38,38),(0x19272e172915670ebcf,38,43),(0x2000e301d2daa9ec26d,38,44),(0xffe396f7fd4b3f63cdb,38,45),(0x3ad4af2ec0f1394f8200,38,46),(0x222b6bd1af81c6065a9f,38,47),(0x35d077b1af36fdc275a,41,43),(0x317531c927d5ae97bec,41,44),(0xb3af60f54a2bd6eec09,41,47),(0x3a8b6eb75d0e2dda596f,41,51),(0x17ba72d7e8276a9d169,42,43),(0x1b811b3ac09766412fc,42,44),(0x21cc5dfbb374ebb8e15a,42,50),(0x29717e829e348ce79974,43,48),(0xb2e840a6cbc63631c3a6,45,45),(0x2ee98ac08e5cd27a28b1d,46,46),(0x70eb7d96623c3aba1eb,48,49),(0x25bac4a1dc529f9bfe0b9,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t307 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N307

namespace W113Vega13.C12.N309
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t309.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xe17a1e155380801390,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x237b1ae5b69209d5c0,0x1001101211000,[.raw 2 0x1f5dd7f 15 0x12f020c041933012b012a32231909]⟩,⟨2,0x6825f79c4f3269818,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f020131020c020b06]⟩,⟨2,0x63d99a82945b730510,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f020c040131020b04]⟩,⟨2,0x10aa18e45c6e201200,0x1101102111000,[.raw 2 0x175f57f 10 0x12f020c020b06013102]⟩,⟨2,0xa0bc36d72de9d2ed8,0x1110010001112,[.raw 2 0x15f7f57 11 0x13202192f012b012a1907]⟩,⟨2,0x487de14a7a253b9b10,0x1201111000,[.raw 2 0x3f7d57f 11 0x12f021930012b012a1907]⟩,⟨2,0x1525728409223b7070,0x110012000111,[.raw 2 0x35f7fd5 10 0x131020b04012f020c04]⟩,⟨2,0x8f9691e5ad9a0260a8,0x1110012000111,[.raw 2 0x15f7fd5 10 0x131020c020b06012f02]⟩,⟨2,0x4534038551d05f9a0,0x1101110002,[.raw 2 0x3f5d5ff 11 0x192f012b012a1907013202]⟩,⟨2,0x72450b978a22426998,0x1110010201110,[.raw 2 0x15f7f57 13 0x130022304192f012b012a1907]⟩,⟨2,0x1ae3c7e42ab2103ce0,0x110210001110,[.raw 2 0x35f7f57 13 0x13302192f012b012a320c1909]⟩,⟨2,0x5a9f5084a7231417e0,0x10110101200,[.raw 2 0x3dd777f 28 0x12e021d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13]⟩,⟨2,0x31f09eddaa98e5b438,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t309.length) := [(0x14fbebbc8260bdaee8,3,41),(0x1b75cf3782a3081cf00,10,24),(0xad1a33a065c6e8f40,10,38),(0xdb878cf444db978970,11,13),(0x168afb9d987a9f17560,11,19),(0x765d13c7e0828e41f0,11,32),(0x7248ca5a877c2aa0420,11,35),(0x1045acd4c750d22b40,11,41),(0x3ba65d9e32df54c3fc,11,44),(0x5eb089624600af53ac0,12,23),(0x3da988c62c09ba82390,12,24),(0xf935274f1d812f3d40,13,14),(0x3fd9b26dc83d868230,13,24),(0x1a9b86441fc7830420,13,25),(0x72dd3852197190b2c0,13,26),(0x16a3e9962efcbfda00,13,30),(0x6fef4c35f948075670,13,31),(0x18f168471742cc476,13,43),(0x13806d9e83b2c001ab8,13,50),(0x97162b074a7d0c4fc0,13,51),(0x9f9cf65ba64936e10,14,14),(0x95ef53ab984a240830,14,35),(0x57115e9d1eb1b39438,14,37),(0x14b54f58e0e340f9f8,14,38),(0x734ddecf00cbb7cc4,14,43),(0x1abf6e30eaae922018,14,44),(0xba0fe05d3d50b59fd8,14,46),(0xd79e3da1ed2b042b80,14,49),(0x479a044223c4eb2c0,15,44),(0x1c503d4f372461f59f0,15,50),(0x5345c9c30178b28c30,16,18),(0x76f63e935d7179ade8,16,50),(0x1db8be54931e64b14,17,43),(0x1b2f70fdcffd7917fc,17,44),(0x1196250a7416c6def80,18,18),(0x14457b859a1f8790c40,18,35),(0x165c4dff1b707b72e4,18,44),(0x6fd681a568351b19c,19,44),(0x6f8a10f3e9e74890c,20,43),(0x84ed6adac80d0261f0,20,47),(0x1541ce74a185b57640,22,24),(0x277895db072b23bb650,22,51),(0x12aace05040ac137fe,23,43),(0x59295b8e8aa8499b5d0,24,35),(0x33d318fe46d2a1f90,24,43),(0x898fd29cfed3401a4,24,44),(0x432a664c89b3508680,24,45),(0x3524842393ce45a7a0,24,49),(0x12cea895c22fe397a0,25,25),(0x16393bdfaade4635f4,25,44),(0x17cfb643457588c2be0,26,35),(0x3771e96ff703d6ab80,27,35),(0x35fd1bf71407cce1e,27,43),(0x10fe8be50dabe49d80,29,31),(0x4510bb4f130d032b60,29,32),(0x9108f738693fae2a0,29,36),(0x979a7cf80598c0360,29,37),(0xa3fc45d9deb5b9268,29,38),(0x5234908a3917e90600,29,51),(0x3a3365010538a41ee,31,43),(0x42f04ab0a2f5f3464,31,44),(0x249ca3fe8ca0f74a0,32,38),(0x3885c5b901b98c24570,32,51),(0xd125c0c72741c058e,33,43),(0xe7c00fbde29441c8,38,38),(0x2734e7fe7044db1fe,38,43),(0x374ada845097b9f848,38,47),(0xd3e8584c3a631ca5,41,43),(0xf348571d0308aca4,41,44),(0x16649edd222ed0c93c,41,47),(0x18a55c46f192e2c0a,42,44),(0x248e48954bcec5ae4,43,44),(0x2dc0240d106d1c713,43,48),(0x5eb720ba844f5e85d4,44,48),(0x136b9331d607c728b20,45,45),(0x28744dc974d70a33680,45,48),(0x12a3b2487f0cfb17dd0,46,49),(0x1446512a4a3d76c1088,48,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t309 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N309

namespace W113Vega13.C12.N311
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t311.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x28675c68795fc7ede,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x4ba7bdef4a53288,0x110110201100,[.raw 2 0x35d7f5f 29 0x12e020b045f3328322d2f022c0221121d1419021602121410020d6417]⟩,⟨2,0xb4a4a4a780675194,0x110010001112,[.raw 2 0x35f7f57 23 0x134024b33192d012c012a3224141d0a180a170a126413]⟩,⟨2,0x346678e0122264e6,0x1110012000111,[.raw 2 0x15f7fd5 10 0x131020c020b06012f02]⟩,⟨2,0x6f5a62af1e7c6b50,0x1001101112000,[.raw 2 0x1f5d5ff 8 0x12f020c04013402]⟩,⟨2,0x14b1490731792ad12,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f020c040131020b04]⟩,⟨2,0x3a7c94d848eb026e,0x1010010200111,[.raw 2 0x1df7fd5 21 0x193319321931192d012c01293222320f012f020b04]⟩,⟨2,0xf42f9f545ed8199c,0x1110010201110,[.raw 2 0x15f7f57 13 0x130022304192f012b012a1907]⟩,⟨2,0x6204ea358279e8c6,0x110112001110,[.raw 2 0x35d7f57 12 0x1310130012f020b08013302]⟩,⟨2,0x13b1fc6943093378,0x1001101110200,[.raw 2 0x1f5d5ff 25 0x4b33192d042c012a03263224141d0a180a170a116415013402]⟩,⟨2,0x758de3020ba91be2,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t311.length) := [(0x788c9489c35eeafac,11,18),(0x6081b3df373928f88,11,19),(0x5d333c762ccf61dc,11,32),(0xc1e6f427572fd73c,11,35),(0x135281df0ccf4519e,11,44),(0xa0cd0bd98f9f069c8,12,24),(0x7a34496ebe7e38b0,13,14),(0x16821d013bd939564,13,24),(0x1221b012f3b890d38,13,25),(0xc3d0087360db3ccc,13,27),(0x7d6a32356a4d13f4,13,31),(0x11c5d20358ba7250,13,38),(0x26e5097cd0a407c4,13,44),(0x2add469fd6c2d9e04,13,52),(0x4941f0943f4d02c0,14,29),(0x6650d05a0148cbe,14,38),(0x1a2e94f2a3d6b48d0,14,46),(0x1a68dd3f7ca579600,14,49),(0x21b2fafab4afc6c2c,15,47),(0x1d2964fedaefe8d90,15,48),(0x394deab9f39202ef2,15,52),(0x5dc4189be051f46c,16,18),(0x42dfbaf3d9a7f76,16,43),(0x5c4cd6dbe73af14,17,43),(0xb5a57dfe05a2d0fa,17,47),(0xdade5b549358b5b8,18,18),(0x15ef9341784836c0,18,44),(0x1e5d3e74687dd6b0,19,44),(0x11c7d0b8bd539088,20,43),(0x5acff04715d0b229e,20,48),(0xa15e57231f7a2ca6,22,48),(0x20bd3ba104a7226a8,22,52),(0x85dfeff16d277e0,23,43),(0x485425e492982c2fa,23,47),(0x5423cc03bc2e1748,23,48),(0xcc62eebde524664,24,32),(0xddc119233c8cfbcf8,24,35),(0xf6a4f3b7f4a35ac,24,38),(0x1bcbf4b297ddd490,24,43),(0x3d2144ebc9083650,24,44),(0x25d0abb6a7b813a70,24,45),(0x446ed6cb026f9daa,24,47),(0x7e4dfcd5fe4a9aea6,24,51),(0x1685facfdef06bf7c,25,35),(0x1391289d7076ae546,25,50),(0xe6f0cb287b5a42d0,26,48),(0x2a8f85ca79494ca0,26,52),(0x525f83152457da,27,38),(0x38431a19444037fe,27,44),(0xcc62eebde524664,29,29),(0x97622890b316b2bc,29,37),(0x3ae1862db8379c26,29,38),(0x210ab71ae7020cee,29,43),(0x3705f4505d62a00,29,44),(0x4bc9e89378a4e78f2,29,46),(0x3fdeea9b579b5ff4,29,49),(0x6f97992a97baa6,30,43),(0x26ef86a056efca02,30,44),(0x5da645d6a2453676,30,52),(0x2d8a55ca490a26f4,31,43),(0x341c73800adbdbd06,32,48),(0x11c7d0b8bd539088,33,43),(0x42986c5102d25d1,38,38),(0xa092686c98909bc4,38,47),(0x4233fda9b58210a9,38,48),(0x2ec008d0f1b78edc,38,49),(0xef41c85d4a633890,38,52),(0x2b95b1fc55e1c48,41,47),(0x8944d069464a7d8a,41,51),(0xb01533b3f7b3499,41,52),(0x4be59fbd47509189,42,47),(0xed865b0bc6a636,43,44),(0x6e2baf42d49050f,43,47),(0x3702964bdcd32785,43,48),(0xfd089dedde647c,44,44),(0x3ac7deeaaadfb3d2,44,47),(0x5b41c1324f6ed3b,44,52),(0x2f4a9b108bb2661d0,45,48),(0xbcef36de807ff9986,46,46),(0x4fd6a5422d8237f1,49,49),(0x292e700a8218407b0,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t311 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N311

namespace W113Vega13.C12.N313
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t313.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xb1eb4b2bee15d29084,0x1101112000,[.raw 2 0x3f5d5ff 6 0x12f02013202]⟩,⟨2,0xc4494b1de4e196c0c,0x1101211000,[.raw 2 0x3f5dd7f 31 0x12f02492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0xb1444a3e2890bead5c,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x80fa6fda88069658bc,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1340203040131020b04]⟩,⟨2,0x13a7e0112c5aad72ac,0x1101102111000,[.raw 2 0x175f57f 10 0x134020b020306013102]⟩,⟨2,0x9f2c90c8181bd0018,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x134020131020b020306]⟩,⟨2,0x3602db9ab2f391b860,0x1110210000111,[.raw 2 0x15f7fd5 11 0x1930012b012a1907012f02]⟩,⟨2,0x398847a061a07df090,0x2110110001110,[.raw 2 0x35d7f57 6 0x13002013302]⟩,⟨2,0x35d42c67a6b3bf52a0,0x1110010201110,[.raw 2 0x15f7f57 13 0x130022304192f012b012a1907]⟩,⟨2,0xb2ae634327e7d750c,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117012f02]⟩,⟨2,0xbf930e35b0f50f61fc,0x10110101200,[.raw 2 0x3dd777f 28 0x12e021d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13]⟩,⟨2,0x45a16f0149e42820dc,0x1110010020111,[.raw 2 0x15f7fd5 28 0x102c202b03291e211e1a01a01001be0f01be0e01a00d06eb13012f02]⟩,⟨2,0x34b1216cbbe7f0cc8,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t313.length) := [(0x144a1ae0e5ae62f960,9,38),(0x8204cf24c6d514d12d8,11,11),(0x13bcf59f3b6ab86680,11,14),(0x7c1aff8d2ac64ef1ff0,11,29),(0x5e99637357fd6cb168,11,31),(0x19f1d6f74bbb90f994,11,38),(0x1b9ea0b1c234e597d4,13,13),(0x236c5136528a5b35260,13,14),(0x2073ef9fde673ec790,13,24),(0x1bd93f4ae750f62064,13,43),(0x256d9e49b4cae97c1f8,13,47),(0x67752758ac69c8caa4,13,48),(0xaa48b9f259f9747ac8,13,49),(0xe5e199fa8d00bef3b8,13,53),(0x1f09c69f16179e9268,14,38),(0x8f381420caaccaddc,14,43),(0x19d02bb00f4308b728,14,44),(0x1bc44318b33296adef0,14,46),(0xa235d7651bf2480d0,15,43),(0x207c4ce799d3263bf4c,15,48),(0xb38c7636c6ebc2e0bc,15,50),(0x16f702977b9872c110,15,53),(0xb295f88c578b31a50,16,43),(0x14731b6e336fda93484,16,50),(0x12b24bd6a26f28fc618,16,53),(0x2eec2d82eb302b6f7e,17,44),(0x18143db05cd5cc4adbc,17,48),(0xf794f1379e9115238c,18,18),(0x241be3b4e62a12b68,18,43),(0x3e8d8f5f723854262,18,44),(0x729bbb76b3f038b230,18,52),(0x3dffc6bd7345b6c608,20,34),(0x1082064293168e6730,20,43),(0x191d2b8b0fd659fe944,20,48),(0x6f655c4794905b5c0,22,25),(0x5724250b939715e88,22,34),(0xcd706a1a9c007c9c,22,43),(0x142602e0b218d8940,22,44),(0x64146545fa9133bc60,23,34),(0x1eee891aec53be654,23,43),(0x2605ac1cb88d8748ca8,23,52),(0x49e3bdff6a1e2903600,24,35),(0x10858462195401e980,25,44),(0x23c77c7db9b2ed03a7c,25,50),(0xc9e728363fb7b76cc,26,43),(0x54dd7e3f265741fb0,26,44),(0x1a42d7f133900439d8,26,47),(0x3507a11f8b7607a950,27,32),(0x23c91f7e4a78a462010,27,35),(0xc153964ec80fe34a0,28,44),(0xd7d3502d5b3080750,29,29),(0x2bb74125950280c7414,29,46),(0x1252db9bb8468a303f8,29,48),(0xef2681aced07c358,30,44),(0x48a2a1cfc96ac61098,30,50),(0xeb977c7f5af85f550,31,43),(0x21b90487163f941248,32,53),(0x156d2a9529c39e3b60,33,43),(0x6d35a5171493575948,33,47),(0x12d642ed8ec7af27640,33,48),(0x1d5e9432c5da138584,35,44),(0x166e2ca43c9fe3cd874,35,50),(0xf10a7e51ba4ef86fec8,35,53),(0x2801c38ce87a95f1c,38,43),(0x23e39d9c6ca21e6f,38,44),(0x3dd8b147d1eea01778,38,46),(0x942dca1bcb5f093b3e,38,47),(0x11f37450d013605aec,38,48),(0x95784fc41347027e,41,43),(0x419d6b399f68cc388,41,44),(0x1d29666c83dd899566,41,47),(0xda86b29aa373f8da,42,44),(0x945f7fda40b238141d,46,46),(0x5b379d274bf1cbb75ce,46,50),(0x219de5a01c175635a6,47,53),(0x21186af5ab7c7bc49d6,48,48),(0x1c3f6856a34cec70e26,50,50),(0x31cd76e8e6805099302,50,53),(0x69c026b366cc10e2d50,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t313 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N313

namespace W113Vega13.C12.N316
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t316.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x14ce8935f27aa8f85e,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x17e11183afc70c84a6,0x1201111000,[.raw 2 0x3f7d57f 11 0x12f021930012b012a1907]⟩,⟨2,0x12bc27e6b2803e12cc,0x1101121000,[.raw 2 0x3f5d77f 28 0x12f02102c202b032a1e211e1a01a01001be0f01a00e01be0d06eb13]⟩,⟨2,0x1806ca2d71dae82346,0x101102111000,[.raw 2 0x375f57f 12 0x12f020b0401340132013106]⟩,⟨2,0x279407ee08f546b22a,0x110110201100,[.raw 2 0x35d7f5f 32 0x12e020b0419357d3319324b2f042c012b141d1e190a1614122810140d01af19]⟩,⟨2,0xd2c9186d875d566d8,0x1101102111000,[.raw 2 0x175f57f 12 0x1340132012f020b08013102]⟩,⟨2,0x2e27e61b87064731de,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1340201320131012f020b08]⟩,⟨2,0x136978df1db9b96b98,0x1010010200111,[.raw 2 0x1df7fd5 30 0x32376435322d072b02296423141914160a154610140e01e117012f020b04]⟩,⟨2,0x85b1306e49329b2f2,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13202012f02]⟩,⟨2,0xa7a8f0f5a95254e4c,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117012f02]⟩,⟨2,0x1107136b27ee3424be,0x1110010001112,[.raw 2 0x15f7f57 11 0x13202192f012b012a1907]⟩,⟨2,0x262276977c1c6b18ba,0x1001210100100,[.raw 2 0x1f777df 29 0x13702143523320530372f012b1e24021e081d02120810080d1e0b2819]⟩,⟨2,0xe61ce7f8494f101ae,0x1101210100100,[.raw 2 0x17777df 19 0x137020b04193519321930322f012b0129190d]⟩,⟨2,0x131f5074679cfd8f86,0x110201000110,[.raw 2 0x35fdfd7 21 0x1360135012f020b0819373232322f012b0129190b]⟩,⟨2,0x115db4699ecb1edd94,0x110201001110,[.raw 2 0x35fdf57 21 0x1350130012f020b0819371932192f012b0129190b]⟩,⟨2,0x6b0da8488b0cf49b8c,0x10110101200,[.raw 2 0x3dd777f 28 0x12e021d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13]⟩,⟨2,0x3289032a3abcd4ea6,0x1001001010211,[.raw 2 0x1f7ddf5 32 0x2f735112c032b01821814171414018c121e110a0e01a00d03a915012e020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t316.length) := [(0x3affecc96a917bb26c,3,38),(0x1d615732bfc75b191a,3,41),(0xfbdfa811a635e8a35c,7,13),(0x4945b7dfe5e123184,9,38),(0x7e1baaad4ce2e47674,11,29),(0xe9bc41cb0c0420b6b0,11,32),(0x45f52396e27329b800,13,14),(0x5cc3e95aacef0dbde8,13,24),(0x2b0d8a7789ecc3a36,13,38),(0x7bb670eecee7f8334,13,44),(0x623ae07325c5303f0,14,38),(0x724a68006f12c05c,15,43),(0x16afc0a5225a466038,16,16),(0x944ba44c470babee60,16,18),(0xac057a178bb0d3ebc,16,43),(0x10c04fbcc0e7320ed0,16,44),(0x797fb903f899ec91c,17,44),(0x4eec7a264a6680212c,18,18),(0x9c39b100aeabf4344,18,43),(0x147721ad8041808d12,18,52),(0x1e6428f761a563edaa,18,54),(0x43a8c7ee950b1b254,19,44),(0x68103a04a6e4064914,19,47),(0x2c43ea46cf39e4800,20,43),(0x766e6a04fa7f6c20,20,44),(0x525693df23aa7cbd54,20,48),(0x606f35d3d579f484c,21,43),(0xf246fe6efc42f1fa,21,44),(0x83955e2f2f70ff876e,21,48),(0x3c8d9099705aba0e0,22,46),(0x452a1e0ea3ca750800,22,55),(0xb78eb57a2310b4074,23,44),(0x28265af81412bc7902,23,51),(0x1727fd112018de9290,24,24),(0x13e226ea8ecf2675f68,24,35),(0x167731b1efe3948f6a,24,45),(0x683bb7c020cc5180ca,24,46),(0x16f901e842a731563a,24,53),(0x46451cb43e93b4b648,25,35),(0xddeb626bc660e38dde,25,51),(0x980ca4898b08601524,26,35),(0xcdfaf419b2106eac,26,44),(0x1c6073d511ad66c4aa,26,50),(0x1afa2d331b34d2b669c,27,35),(0xe4977e2e99c3a560be,29,53),(0x10358482c14cff0636,30,50),(0x9f6d601ff5f93058be,31,53),(0xccc7586160d90266,32,43),(0x102b1e6eb1fe05ed5bc,32,47),(0xb0527a9adc240fd93a,32,48),(0x78eccde37f48af91ee,32,54),(0x109c7b1d9a03109d68,33,43),(0x47506cfc66362786,33,44),(0x76fb0db752c13294c0,33,54),(0xa6deb9eea6b6ca19,38,43),(0x2b19dda9648c7cab,38,44),(0x614e82b2c8e362813,38,46),(0x3c28015f264d4839a,38,47),(0x4e04b3690c9293b17,38,55),(0x3ff9e9feb922df76,41,43),(0x21f97d0dea11b50f,42,43),(0xf59eb5d54661848,42,44),(0x167ac6074d1c8999f6,42,47),(0x4188fdb355c5dc6e,42,48),(0x215fe1f3a75cd833c6,42,54),(0x13c8d3c8264dc6845,43,45),(0x15089059dc49a1c52,43,52),(0x22a3847ff6d50bc2f,43,53),(0xa124a831754d9f04,44,44),(0x9cb2e6e5fe83e4a0bd,45,48),(0xc8a1d85fbbf732d79,45,55),(0x28c94db8f0c10ebc24c,51,55),(0xc53007cc97eb0344e3,52,52),(0x250c4bb59b991e43a,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t316 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N316

namespace W113Vega13.C12.N317
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t317
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t317.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x9d697f2cb21fa52aca356,0x101102111000,[.raw 2 0x375f57f 12 0x12f020b0401340132013106]⟩,⟨2,0x1269a2f9bd067333df90d0,0x20110101100,[.raw 2 0x3fd775f 12 0x12e02013701360133020908]⟩,⟨2,0x8818024ad4079197e4498,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12e020537022c7823021a1c1314120211020e160d7d13]⟩,⟨2,0xb0087072694f01bd728ae,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1340201320131012f020b08]⟩,⟨2,0x1510c2a34ab87aad166eba,0x1110010001211,[.raw 2 0x15f7f75 15 0x13202192f012c012b012a0126190b]⟩,⟨2,0x8638d110ee994e1c717a8,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117012f02]⟩,⟨2,0x36af3a03457da87085df0,0x1010010200111,[.raw 2 0x1df7fd5 29 0x64366435642d092b042a01c823281928160a15321002c515012f020b04]⟩,⟨2,0xf6a24bdfa2290a0024d98,0x110102000110,[.raw 2 0x35dffd7 18 0x1360135012f020b0801330132012f020708]⟩,⟨2,0x368227fc2a60765146eae,0x110102001110,[.raw 2 0x35dff57 14 0x1350130012f020b080133020704]⟩,⟨2,0x49d4411d8e06a303ca186,0x1121001010011,[.raw 2 0x177ddf5 12 0x13701360133020908012e02]⟩,⟨2,0xf897bd0295d8ea0405e8,0x1010012000111,[.raw 2 0x1df7fd5 12 0x1340132013106012f020b04]⟩,⟨2,0x100d4fcb4a034ee73ce73e,0x1001110120100,[.raw 2 0x1f577df 19 0x32c032b022a02290226192532187d0f013702]⟩,⟨2,0x1c5ddd671dbcd52122940,0x1001110111200,[.raw 2 0x1f5757f 26 0x12a0229032614210a1f1e1a66180a140a120298130135020b04]⟩,⟨2,0x1187357c7c476fb34138,0x1020110100100,[.raw 2 0x1fd77df 12 0x1360133012e060137020904]⟩,⟨2,0x25bc36397a6849ccb7a30,0x1001001210011,[.raw 2 0x1f7ddf5 32 0x39037039034039033102c01260a2101aa1901aa1601aa1309c913012e020b04]⟩,⟨2,0x1c6cb09ef5b126f6ef88e,0x1101001210011,[.raw 2 0x177ddf5 23 0x537022c7823021a1c1314120211020e160d7d13012e02]⟩,⟨2,0x3168fb16ed3d13029a75e,0x10102000110,[.raw 2 0x3ddffd7 18 0x1360135012f0601330132012f020b02070a]⟩,⟨2,0x431591f10eb4dde542c4,0x1110010200110,[.raw 2 0x15f7fd7 8 0x136022304012802]⟩,⟨2,0xf59ba597d99cf5c8d30,0x1101110020,[.raw 2 0x3f5d5ff 11 0x192f012c01291907013202]⟩,⟨2,0x3efca41485cd6776c06d2,0x10110101200,[.raw 2 0x3dd777f 28 0x12e021d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13]⟩,⟨2,0x5692a39d387a41c7ca68a,0x1001001010211,[.raw 2 0x1f7ddf5 32 0x2f735112c032b01821814171414018c121e110a0e01a00d03a915012e020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t317.length) := [(0x20218f2bb1f42d03f1612,7,38),(0x354cb76570a92e42b475c,9,38),(0x4deddf744a52465a19860c,11,28),(0x3f63e05c569238575c2918,11,32),(0xdfe0cca476bfaeb3e356,11,42),(0x2e9215a3a47a8305dd5c4,13,13),(0x34004eeb0581a010ff5500,13,14),(0x78216dba102c1440585f0,13,22),(0x1c564067ed680259c1a694,13,24),(0x5f5e8df4ba13354d92e6,13,43),(0x176e8617c1e468742d72a,15,43),(0x10e16e73c433a57f2de128,15,46),(0x16fe939f474b46f39b36,16,43),(0xe7c5f2988917f1f92c54,16,44),(0x5329abc7b5aa1c09463a0,16,50),(0x2a4abfa00b1b74b680cc,17,43),(0x2f9d79713ca55a0c8468e,17,44),(0x4e45811576f20c750af806,17,54),(0x1116811326119cfe65e454,18,18),(0x20d25ca4b7001b2dad162,18,43),(0x125dffb5505f4851015248,18,52),(0x1e2e4a86b7b1bcbbfb74e,20,43),(0x884ee266da5bcdaaf9b22,20,50),(0x5197759fcf0d63961992c,22,24),(0x34f9521a5e5c1a8adf3dc,22,25),(0x8c9424267d583246a66b2,22,46),(0x2300e490fb7f7083c67192,22,54),(0x129d63bff34d5885ae78,23,44),(0x28aec7aa8f643b1f9ae2b8,23,51),(0x61da88df18bce6eeee8f0,24,25),(0x2cf3b32c83f02d3ec168dc,24,35),(0x13e848f4282f9b839171c,24,38),(0x69c2d60e9f2cc326a764,24,44),(0x9cb08979b565d0fba270,24,51),(0x326d3f4890ae7e1ce79752,24,53),(0x964bd57f46ee067e271dc,25,25),(0x5ef2a0bfc5e3ab6d721e,25,44),(0x1483ca8841e483e4f99e48,25,51),(0x3219314d960f3a0224ecc0,26,34),(0x57a94cb3f05659fd00d508,27,35),(0x1dc5cc690d605a03951238,27,53),(0x4db03ddc36a77a0ee98e4,27,55),(0xc013ade3c96accb694a8,29,43),(0x304b102dddd1c89b8870da,29,53),(0x2b9ebf5465fa8aec8447b0,29,55),(0x1e69c90f88ad99bc067600,30,34),(0x24b335f8caee9904bf2b44,31,53),(0x21179e93a50e85ca984612,31,54),(0xb3fd7b2ff72b2b82df16,33,43),(0xc3f615238078ea6b9ed94,33,54),(0x5bcd015eb02e7c4a50d2e,34,42),(0x21ab477034d20af37537,38,43),(0x4435cd13650211fde47e,38,44),(0x4c542ca624c2ad02d5084,38,46),(0x13271e19cb95f4bd002096,38,47),(0x2ca6143399af1f01aa112,38,48),(0x5af483de721d96be15bee,38,54),(0x19aad516b72d59c086c2,41,43),(0x3327d01b3aa3eb7e6a95d,41,47),(0x23a7912fd99850cf50b,42,43),(0x316961a94a7bc5a8decc,42,44),(0x4aa824661363b061ad655,42,46),(0x53d94ec80545f5d7d6a81,42,47),(0xcc2ce467c73901c740ca9,42,54),(0x246f749e8207849fa5a60,43,53),(0xd749b26b3cd78da73cad6,43,54),(0xfd9a26c7a77f4fab0ae,44,44),(0x553c0aec5e2222288fc43,44,52),(0x16dbea7b08e988a2523a8,44,54),(0x2a7cc4bb825e9eb6773ec9,46,46),(0x13720496bbecd58e3d7fd4,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t317 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N317

namespace W113Vega13.C12.N319
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t319.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xd957c5f43b3b61dabb0,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x6f2c37148c72b026124,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340132012f060131020b04]⟩,⟨2,0x476d2d37286413dd474,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1340201320131012f020b08]⟩,⟨2,0x4273f3653342f9876a8,0x1101112000,[.raw 2 0x3f5d5ff 6 0x12f02013202]⟩,⟨2,0x2f2bd2258d4954bb990,0x1201111000,[.raw 2 0x3f7d57f 11 0x12f021930012b012a1907]⟩,⟨2,0x289d1e43a23b444a30,0x1001101210000,[.raw 2 0x1f5ddff 34 0x134027d36019632642e042c012b01c82303c222461f141e0a1b280d01c80b02de19]⟩,⟨2,0x11915c6cb309a3e0ae68,0x10110101200,[.raw 2 0x3dd777f 28 0x12e021d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13]⟩,⟨2,0x869afbff44124b3818,0x110100201110,[.raw 2 0x35dff57 16 0x1350130012f0222020b0a0133020704]⟩,⟨2,0x76b89a0c9bf98aab838,0x1101210101100,[.raw 2 0x177775f 15 0x1370219351930192f012b0129190b]⟩,⟨2,0x655ddda40927bedf244,0x110102001110,[.raw 2 0x35dff57 14 0x1350130012f020b080133020704]⟩,⟨2,0x371760af52d68100dbc,0x1110010201110,[.raw 2 0x15f7f57 13 0x130022304192f012b012a1907]⟩,⟨2,0x479638a89529736a6f8,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117012f02]⟩,⟨2,0x174eed9d1ca645c6748,0x1001001210011,[.raw 2 0x1f7ddf5 34 0x4b3619354b3432331932042c012b141d1e190a1614122810140d01af1b012e020b04]⟩,⟨2,0xdcd0f1ecc12e612458,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩,⟨2,0x2c6cba87745f19e339c,0x110012000111,[.raw 2 0x35f7fd5 12 0x131020b0401340132012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t319.length) := [(0x397b9329337af6f6f7a0,7,13),(0x434f0d499962b38adfc0,11,27),(0x2d2eea62f554583832e0,11,29),(0x12a9f917125e93628d30,11,31),(0x530defaa00b574110d8,11,38),(0x4e4beefe9a339a92fa,11,44),(0x5d0d7022f7f61cf3c70,13,13),(0x3ae71486d1bbf914d40,13,24),(0x1efce29adaba21369bc,13,38),(0xc57c704f7363e5263e,13,44),(0x1736893e905f4ccd0c5c,13,50),(0x1138c748e4cc3ca59064,13,54),(0xbc80e041ec7d3028b00,13,55),(0x15d8cbf5377d4d89358,14,38),(0xe0d4a7cc1c3e3ca134,14,43),(0x14eec2767ec226b51c8,14,44),(0x3917e87d4a213b8ad6,15,44),(0xaafbd45471e84ee08da,15,48),(0xd7eb1ded121e5012da0,16,18),(0xe85292e4126329266a,16,43),(0xdc914882578d5e9980,16,44),(0x18d23076150d5386e83e,16,48),(0x1077d1119672e080486,17,44),(0x9217ce03bf6d24458d6,17,48),(0xe94d21dc2dfc3b463d0,18,18),(0xfeb250764713fa9380,18,36),(0xcbd6dcc888b7491f96,18,43),(0x7614df829907027794,18,44),(0x7c932de8ff66e059ed0,18,47),(0x104dab1c90588aec837e,18,48),(0x1f980c3a071312112eb4,18,52),(0x7e41e56e7fca6fdf34,19,43),(0x1bc90ddf0b0f605778c,19,44),(0xc4e680eca8210507728,21,48),(0xc9c298bf180d75f9fe0,22,24),(0x84e81642e680cdc242,22,43),(0x274132e1219ff8ed930c,22,48),(0xac10af714a2b4788334,23,52),(0x29d22b821197482c3cc,24,50),(0x64f6d7f8363751d4874,24,51),(0x1b85d534b9171b670d4,24,54),(0x10d35f7fe8824967030,25,25),(0x1fddfd91523f360adee0,25,35),(0x14d4f8fec2391d059a2,25,44),(0x14ff4b4cde958f425144,25,51),(0xe970bb24f3540322940,25,54),(0xc52ac571903b58b52c,26,43),(0x14740997adf11940c2c0,27,35),(0x30444677bf62cfa914,28,43),(0x10a899da5d21c6630c,29,38),(0x339c77191166718e6478,29,53),(0xb52c5cbaa5e39d6b56,30,43),(0x131535da8cee2558e3e,30,44),(0xf740c4557b2edf3a008,30,54),(0xe963c9ad146ee43c31c,31,50),(0x14160f3b35a4571f54c8,31,53),(0x31cbb2822d5de3541dc,32,43),(0x53a7ecda5fe5fc32be,32,44),(0x2a74feb4088474bd3fdc,32,47),(0x4e70e6748288e75e72f4,32,48),(0x1236816b5a01a0b4f290,32,55),(0xa22b263a91e70882dc,33,43),(0x1ee490b1db4c1875b18,33,48),(0xd45bbdf7c9ebff11b2a0,35,55),(0x130bb9bea6808462c2c,36,44),(0x215c10ce2b501e8a91,38,44),(0x44b1445606d9587c498,38,46),(0x62f1ee7e783fa8b5028,38,47),(0x2b5d6f018448a8ad764,38,53),(0x379b7d769978c4389,42,43),(0x20c9ee9fbbc4ffcb716,42,47),(0xbb9ede3a6f6b760c5c,42,52),(0x45691f453cf0f315104c,46,53),(0x4ea7c4a84822d98b324,51,55),(0x73e8849e48be109be74,52,52),(0xe5d15ad3888c694d012,52,55),(0x94152278f5eea3661f8,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t319 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N319

namespace W113Vega13.C12.N320
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t320.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x22b6eef006c05477cf3a,0x101102111000,[.raw 2 0x375f57f 12 0x12f020b0401340132013106]⟩,⟨2,0x32fc1b5c480b5b625548,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340132012f060131020b04]⟩,⟨2,0x1998ade34ab663e96e64,0x1101102111000,[.raw 2 0x175f57f 12 0x1340132012f020b08013102]⟩,⟨2,0x6d73c5d901f1edeaa93c,0x20110101100,[.raw 2 0x3fd775f 14 0x12e02013701340132020b02090a]⟩,⟨2,0x580b8210422da5fc23f2,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x40f22804ea563a0118de,0x1020110101100,[.raw 2 0x1fd775f 10 0x12d020137020b020906]⟩,⟨2,0x192b5d3f16f1bb65af64,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13202012f02]⟩,⟨2,0x38a593d90500431010d8,0x1110010001211,[.raw 2 0x15f7f75 15 0x13202192f012c012b012a0126190b]⟩,⟨2,0x2537cdf498c317f4a1b8,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1340201320131012f020b08]⟩,⟨2,0x142617746660217f5e10,0x1101102110000,[.raw 2 0x175f5ff 12 0x134020b0401320131012f06]⟩,⟨2,0xe9a333df0c3e7384c0c,0x2110010001111,[.raw 2 0x35f7f55 6 0x13202013402]⟩,⟨2,0x31707d886bc0d7fa5194,0x110102001110,[.raw 2 0x35dff57 14 0x1350130012f020b080133020704]⟩,⟨2,0x5f0f46558be87c9a868e,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117012f02]⟩,⟨2,0x28262a970661d8bb3348,0x10102001110,[.raw 2 0x3ddff57 14 0x1350130012f060133020b020706]⟩,⟨2,0x38a114d88c9b7450edfe,0x1001110121100,[.raw 2 0x1f5775f 26 0x12a0229032614210a1f1e1a66180a140a120298130137020b04]⟩,⟨2,0x1e12e697a7c39d14c0,0x1101210001,[.raw 2 0x3f5ddfd 13 0x192f012b012a19070130022304]⟩,⟨2,0x188749be42acd485fdf2,0x110001020011,[.raw 2 0x35fdff5 26 0x137020b04012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x3c833629a35cfd1b7124,0x1001110111200,[.raw 2 0x1f5757f 26 0x12a0229032614210a1f1e1a66180a140a120298130135020b04]⟩,⟨2,0x1c8bd53eba466c46758e,0x1101001210011,[.raw 2 0x177ddf5 27 0x72c02de230420021e041a02164c134812020e4a0d02ed15012e02]⟩,⟨2,0x2207fec73ffcb75ad8c,0x1010010200111,[.raw 2 0x1df7fd5 33 0x64357d2d012c062b012a0129322301962228190a163210280e01fa19012f020b04]⟩,⟨2,0x476664d272d82fb47760,0x1001001010211,[.raw 2 0x1f7ddf5 32 0x2f735112c032b01821814171414018c121e110a0e01a00d03a915012e020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t320.length) := [(0xc763d87d48938df986e4,7,14),(0x5f0332784c2d1b9b8600,9,13),(0x33251cecb5292001ede2,9,38),(0x27c56928390c3fc54f588,11,27),(0x15ab26843094797529328,11,28),(0x133952cd2c82ae6969464,13,14),(0x58e613e6f11aa843eac0,13,24),(0xff16f5b2fc3adb7cb60,13,25),(0x4bd69d19ce401311baf2,13,54),(0x1176a77d36bdeeee734,15,44),(0xd0de3eb67b2eb3b74740,15,48),(0x18e15389a10d94725708,15,50),(0x9be1d4ce2dd2dea80750,16,18),(0xbfbc2d9f3b73a39581c,16,44),(0x53c2430fad4d2879c5d0,16,46),(0x2e4baca80de99cead582,16,50),(0x722014ba40ffd5109f6,17,44),(0x6afadeeb3efaec195324,18,18),(0x22035b57702d55766e154,18,36),(0xcd2e1bac39207ca8c20,18,43),(0x525e5f957d0549dbeea,18,44),(0x6cc9f2a271a9f731b350,18,52),(0x5a48e0d45e21a14ebbe,19,44),(0x1f546c8e9c52305dee8,20,43),(0x70b1ce9387b60261145c,22,24),(0x29d5cd2b846c91771620,22,25),(0x20a3bd80ca74700c4548,22,46),(0x1804e45ff238dcafc359c,22,48),(0x7967e3b09f3c65629de4,22,50),(0x30de27679057814d45c,23,44),(0xe78767c9cf49f3f1de40,23,51),(0xcbf74a71a422b7bc8308,23,55),(0x49b83f0f2e91eca6ce24,24,25),(0x13e3f505f44c42c23f498,24,35),(0x7fed6f002e438759bf2,24,38),(0x10996bfd78aff637e48e,24,44),(0x249c8ef7c8ef09090340a,24,51),(0x1c281e368e44ce4deefc,25,25),(0x6e034f31d1832abc423a,25,51),(0x2d1b15a125a593a2be,27,38),(0x6e8aff1379ff0d7e265a,27,53),(0x14b2f18793e0e16cb58ee,27,55),(0x3b6b0d97e8425f603b98,28,46),(0xde48c39702bb6987178,29,29),(0xff1c32a1099142740dc,29,43),(0x14054dba5c006080e2a3c,29,53),(0x11252566213c12c73a4,30,34),(0x4e7a553135b76a3494e,31,44),(0x155cb38a8e93cc2cbca0,31,53),(0x14fb175c82f73ac328e1e,32,48),(0x96ddb08f261f81ab8bc,33,44),(0x4094cbc88ae1e8564af0,33,48),(0x3542d4a132f3c9907e7c,34,41),(0x2ab4cf13547c518a5ca8,34,42),(0x4645ae3177f930198504,34,43),(0x309772984eda8723c01,38,43),(0x11555b512bedbf20eea,38,44),(0x1fab6dedd8e1bd5a6cbd,38,46),(0x688b703a9dfcf018ecf3,38,47),(0x257b08dce86dfa7b7097,38,48),(0x109bf149b413c36ec3d8,41,54),(0x188bf7c6425dc2d9650,42,44),(0x132f99946a0c773d4e02,42,46),(0x222a26aec059ba04e0,43,43),(0x2c9046b498e07271b639,43,47),(0x32d2703b95ad4ad9dc38,43,48),(0x35e3c96afdb8e49f8e43,43,50),(0x22ad626e8aa57d1222af,43,55),(0xecc35c49cee99cb0daa,44,52),(0x2ddc0b766b9e4f7c28341,46,46),(0x18e26a920ac5e321d030,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t320 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N320

namespace W113Vega13.C12.N323
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t323
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t323.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3f239144a95489824,0x1101211000,[.raw 2 0x3f5dd7f 31 0x12f02492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117]⟩,⟨2,0x194f4d12f9c26edf14,0x1101100211000,[.raw 2 0x175fd7f 28 0x132026430642e042c012b01c82401c823281f0a1e3215280d01e115]⟩,⟨2,0xb820b19c572e19d00,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0xd655da114401c9e0c,0x1101001210011,[.raw 2 0x177ddf5 27 0x72c02de230420021e041a02164c134812020e4a0d02ed15012e02]⟩,⟨2,0x31e5c55b2b2f20c0f0,0x110110201100,[.raw 2 0x35d7f5f 31 0x12e020b041e30052f012c0a2414230a1d0a190216021204105a0c1e033219]⟩,⟨2,0x24097f3f36f56caf6c,0x1110110201100,[.raw 2 0x15d7f5f 34 0x12d020b0402de30322f092c012b64230a1f5a1d5a190a160a12461002ac0303c219]⟩,⟨2,0x1061b20739d1270320c,0x1101121000,[.raw 2 0x3f5d77f 28 0x12f02102c202b032a1e211e1a01a01001be0f01a00e01be0d06eb13]⟩,⟨2,0xa85c171c70e3558750,0x1101100121000,[.raw 2 0x175f77f 36 0x1320201fa3001af2f01af2e03a92d1f2c152b0726462001be1f4619141502b60d058a19]⟩,⟨2,0x4afe7063a81573c910,0x1001001210001,[.raw 2 0x1f7ddfd 33 0x130020c0401e13201c82e082c022b02de22461f641e0a1b0a160a10500d03a917]⟩,⟨2,0xfa70e23081b8179928,0x10110101200,[.raw 2 0x3dd777f 28 0x12e021d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13]⟩,⟨2,0x1c729452bf4b2c6278,0x101001010211,[.raw 2 0x377ddf5 38 0x6a03206eb30392c132b102602de1f1e1c1e1b1e1a3c1101a00e01dc0d01960b08811b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t323.length) := [(0xf4a6439f34e46873a0,3,15),(0x1e5c4291d150e2084c8,3,25),(0x277699a2fffe757cf8,3,38),(0x188e32c4bbfcb39330,3,41),(0x19279a88b57bcf20f8,3,42),(0x19ad35f72a986bb2ad0,11,16),(0x1efc73b59f04a5f5a40,12,14),(0x17a92276622b848fb68,12,20),(0x56558012f38c7eb4388,12,23),(0x10504794cc409c72520,12,27),(0x4282ed2319a73decf8,13,13),(0x16f9e3b8090090142d0,13,14),(0x39dd0f14628d589ad8,13,22),(0xfddd9acc52f63dedc0,13,24),(0x51278d5be2bfec77b0,13,29),(0x6709205e47512f8780,13,31),(0x8be8db2b479a2a708,13,33),(0x4c2822a67d8f59854,13,38),(0x1561afdae9c48805c70,13,47),(0x128bcbd54f56c5bea0,14,21),(0x1a59ee2ce2127d65a8,14,22),(0x31cba5b5f9a7430bd0,14,25),(0x10b12a2fad80a471488,14,32),(0x12c21ce879910d0c7f0,14,35),(0x7310bd58a969e39a70,14,45),(0x36212c238bf19f4dbc0,14,48),(0x91909ebf94ab473928,15,31),(0x20fd896865928736d0,16,43),(0x81417da63f8daf286,17,44),(0x292fd07305b0d9e6bc8,18,36),(0x1111d3a143abc48dc2,18,43),(0xbe729ee211338d8f0,18,48),(0xc2e9168fde1b4b32e,19,44),(0x9b5f4862b6abac50,20,43),(0x51194ab3cd3e13aaa,20,44),(0x14db7f5b04fdacf74a8,20,45),(0xe77a2804d1f6eee92,21,44),(0xfa83afc35d78faa92,22,43),(0x2e417c7b218f6c1b6,23,43),(0x74c034854b0dcaf2a,23,44),(0x34cbbca9106e7c32e4,23,48),(0x55af1dd82762a3bbf8,24,36),(0x693a928630b82899d4,24,45),(0x65e38436ea767a4ae4,24,48),(0x15b9e4d59d64f6d96c,25,43),(0xa1c00a290d6d7fc78,25,44),(0x16d4565e1bbf89ec3c,25,49),(0x54ca9945fe429c092,26,43),(0x127b2dabfb47dc35b2,26,44),(0x13356ac81ab4262d710,27,48),(0x743626f4bb7c0477e,28,43),(0x14e80ef16930231450,28,44),(0x71412a387c1326670,29,29),(0x1cdb5a7d4c7ef1f0960,29,36),(0x96cad56d823c8ac74,29,38),(0x7ef36ffc55c9b0cbbc,29,47),(0x11fb9d2214d2cdd76,30,43),(0xb134fc261113163c8,30,44),(0x55437553d36ea09b70,31,31),(0x1960d790d020901000,31,32),(0x398c0974f89019081e8,31,35),(0x360d7241d10bcf44e,32,43),(0x288684f6ef2287ec54,32,49),(0x10ae78cfcdec03286f8,32,50),(0x9355c148915c254960,33,36),(0x2028191e4bce4ff404,33,43),(0x176d4fea66957d577d0c,35,49),(0x66f7891f8e3a20c0d74,35,50),(0xc857d51424c278b7304,36,47),(0x14503aa7591c68916,38,38),(0x3396819b0a81d75e9,38,43),(0x273ce8d0082cfe148,38,44),(0x18ad31e4d0e2fad11c,38,46),(0xe7b29d90af94bd26a,38,47),(0x143edb4d2baf6ce02,42,44),(0x4980034c8371b7c10,42,48),(0x4c70f73faeab1652d,43,47),(0x6d077a7b61ae52d6,44,44),(0xcea005abf46732dd14,46,50),(0x6c3c8d45c5920e42b44,48,48),(0x54ab27077068e4a9bdc,48,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t323 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N323

namespace W113Vega13.C12.N326
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t326
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t326.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7b39a7c0e791cd3c,0x1010110200100,[.raw 2 0x1dd7fdf 30 0x133020c042330012c0a230a22021e0a1d0a19021204105a0b018c033217]⟩,⟨2,0xbfc954efbe42cc0,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x12d022330012c0a230a22021e0a1d0a19021204105a0b28033217]⟩,⟨2,0x6d308cf01df79cd8,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f020132020c020b06]⟩,⟨2,0x2ebdfe6abb580c30,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f020c040132020b04]⟩,⟨2,0x143cf4c5569a7750,0x101102111000,[.raw 2 0x375f57f 10 0x12f020b040132020c04]⟩,⟨2,0x330c491571b0b08,0x1001101211000,[.raw 2 0x1f5dd7f 12 0x12f020c0401320222020b06]⟩,⟨2,0x1e3690037511d084,0x110110201100,[.raw 2 0x35d7f5f 31 0x12e020b041e30052f012c0a2414230a1d0a190216021204105a0c1e033219]⟩,⟨2,0x2ee010457ed63ac,0x1110110201100,[.raw 2 0x15d7f5f 21 0x12d020b042830012c081d021c0a19081028032d0f]⟩,⟨2,0xdce6c65f65f35a8,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117012f02]⟩,⟨2,0x21a653cda1583380,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1320222020c06012f020b04]⟩,⟨2,0x604be0f35186ae8,0x1001001210011,[.raw 2 0x1f7ddf5 31 0x1e30052f012c0a2414230a1d0a190216021204105a0c1e033219012e020b04]⟩,⟨2,0x286de91d0e115864,0x10110100200,[.raw 2 0x3dd77ff 25 0x13302072c032b0a210a1a28122811280e280d02de0301c813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t326.length) := [(0x7c578742457313a0,3,13),(0x3da6ca3c97c597c28,3,15),(0x6d94697429b58598,3,30),(0x30b7641733635fd8,3,32),(0x40fa11e5118171b0,3,41),(0x5567a381b18189fc,3,47),(0xd151facd30586d78,11,13),(0x12dc7fd2faa9fbd98,11,18),(0x21384cdaecc837740,11,19),(0xf74d16dfc20fd400,11,32),(0x1115dbcf83c7d6660,12,24),(0x10d2e4cb28fe721e0,12,25),(0x20926d536b9e3ef8,12,41),(0x52ce74bc89f2568,12,52),(0x46e9e1204220b63c,13,13),(0xa8eb77cc511b4b60,13,14),(0x2e084ec7259718c0,13,31),(0x7d5816de7debe18,13,38),(0x2bf4c87fcc723a0,13,43),(0x1fb15160f3acd48,13,44),(0xea1ec027796970ac,13,48),(0x7d1d73e240b0aaa0,13,52),(0x1585f23e7be4538,14,38),(0xf34a12258dfa48c8,14,51),(0x8a488e1256363c0,15,29),(0x3946c26c9f1d238,15,43),(0x8f3e77b7e4cd5d20,16,36),(0x9be3dedc692db6e0,16,47),(0x55273433e988eb18,16,49),(0xba0cd1a5e7f61fa,17,44),(0x251fc865ad0c1924,18,18),(0x27a7c5c167ee76,18,44),(0xf9324f97fc202550,18,47),(0xa77415d73f71751c,18,48),(0x3590d896f7731b08,18,49),(0x4cd63fbaf7452d0,20,43),(0x2412153ef95656c,21,44),(0x5d3e2018b586428,22,43),(0x1f1b1501c76f8598,22,49),(0x757d2877966b638,23,43),(0x120d59431e6d310,23,44),(0x8aa5d846b51e8908,23,47),(0xa52401f05bd408c,25,44),(0xbf1f929ac58936c8,25,47),(0x184b0ec1a69180,26,43),(0x73a91b370b5fb5c,26,44),(0x4587a273cf63314,27,44),(0xaea71cdb64a4378,28,44),(0x1d6c728337815b30,29,29),(0xc2967797778bb20,29,32),(0x9c238ccaba4845a0,29,36),(0x2a8b523946a2f30,29,38),(0xda770d29bf978c84,29,46),(0x40f11f6e7315c858,29,49),(0x1ec499bdfb89b9a40,29,51),(0x5121dc7e0b6e1a8,30,43),(0x15cb4f7436ade00,31,32),(0x9c238ccaba4845a0,31,35),(0x2ec1dc8e1a4cae8,31,43),(0x14ebb6a23fe269c,31,44),(0x8697265947f390f0,31,47),(0x27058189425b6f70,32,52),(0x41cba56959c8440,33,43),(0x5b346a741d31a98,33,44),(0xb18756f689174fc50,35,49),(0x7183d55a7881406b8,35,52),(0x2d1a912537c77470,36,36),(0x10391b34084c46c,38,38),(0xf2179e26a7f6bc,38,43),(0xbcd969dcf1158d,38,44),(0xaa20c334d02a5a6,38,46),(0x1393b1ac2128f1ce,38,51),(0x1785fd30bfe490c,41,43),(0x119546da334d912,41,44),(0x6e8d3c5246ba7c,43,43),(0x1e247b55edd090b74,45,51),(0xff93168790ee2d27,46,46),(0x10b4662a636ee56ec,47,47),(0xc70a82ef4d2a49dc,47,49),(0x6343a4d8ffa260c4,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t326 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N326

namespace W113Vega13.C12.N327
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t327.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x130d57ce9262e2b5e14,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f020132020c020b06]⟩,⟨2,0x908c90224855a36ae8,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f020c040132020b04]⟩,⟨2,0x9e7d589ffd2890ae04,0x1101102111000,[.raw 2 0x175f57f 10 0x12f020c020b06013202]⟩,⟨2,0xfd56493756ba5a6d0c,0x20110100100,[.raw 2 0x3fd77df 8 0x133020134020904]⟩,⟨2,0x97103d3205a7367464,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x17135512703e365c50,0x1010110200100,[.raw 2 0x1dd7fdf 30 0x133020c042330012c0a230a22021e0a1d0a19021204105a0b018c033217]⟩,⟨2,0x1b586926b38664f6e4,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x12d022330012c0a230a22021e0a1d0a19021204105a0b28033217]⟩,⟨2,0xd3331c106d9b7dde1c,0x1110012000111,[.raw 2 0x15f7fd5 10 0x132020c020b06012f02]⟩,⟨2,0x44c1f6bc1db98e0be4,0x1001120111000,[.raw 2 0x1f5f57f 8 0x131020132020b04]⟩,⟨2,0xea27160f26c64294,0x1101120111000,[.raw 2 0x175f57f 8 0x131020b04013202]⟩,⟨2,0x762ee04c88edd896d4,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117012f02]⟩,⟨2,0x55dd3d7761b9695318,0x1101001210011,[.raw 2 0x177ddf5 27 0x72c02de230420021e041a02164c134812020e4a0d02ed15012e02]⟩,⟨2,0x24d4ef18c5931c0e1c,0x10110100200,[.raw 2 0x3dd77ff 27 0x133020534022c012b021f021d041a0a120e110c0e0a0d64033c17]⟩,⟨2,0x21ad66127afcdaf340,0x1110110200110,[.raw 2 0x15d7fd7 21 0x32c012b022a022919251e10140f7d0f0130020304]⟩,⟨2,0x845e79d23081ba5aa0,0x110110100200,[.raw 2 0x35d77ff 37 0x133020b0401963402c52f322d112c0d2b281814171414281201aa0e01fa0c03c20302f719]⟩,⟨2,0xbd25b2504df5314c4,0x1001001010211,[.raw 2 0x1f7ddf5 37 0x643407cf2f352c312b0226281d501728152814501103c20e140d0f9e0c09fb1b012e020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t327.length) := [(0x1d942b1c2bc85d9d04,3,38),(0x381e75ba13f9808fd4,3,41),(0xf3321a8dcc5188ce8,9,38),(0x674e56cbd5756854200,11,28),(0x24825a43b19d3f3b7b8,11,31),(0x1f7ce9ebcb856ad8cc,11,38),(0x3dd52f4e171c370b6a8,12,18),(0x3f225de40eb7de9fb08,13,14),(0x28d15a839f6c18fb80,13,24),(0x1116ce759644bced00,13,43),(0x8c701ad76e3b623ee,13,44),(0x121da0b0b280c4a0dfc,13,46),(0xfa19105e0da6eda298,14,14),(0xf0f32c330e85b04dc,14,38),(0x2b3d8c222d090b4e04,14,43),(0x276e2eb7fca379744a,14,44),(0x173949aaeb1e91ecd8,15,43),(0xff9e6f5aa5573ff48,15,44),(0xc3b69157980e1662c8,16,18),(0x6aa706398621c0c940,16,20),(0x14866725a78f5e04e4,16,43),(0x1cf317dfaf1c6f7420,16,44),(0x3aa72376d981cfb724,16,45),(0x1439cb954616b2adb48,17,49),(0x50a80c25aa2f11c2f0,18,18),(0xfa8dcccf9fa12f5808,18,19),(0x149914b5a78c777f80,18,25),(0x675b7db198ea1cf028,18,48),(0x2d8f90575b963ca0,18,52),(0x2b97157b7a4379d950,19,44),(0xf65c4422118c6ad18,20,43),(0xa68913ca09526bac24,21,49),(0x51a1c827e8c7c547528,22,49),(0xdbe094a35940736d90,22,51),(0x8a05e6ed00871a798,23,43),(0x11f67f6cfb806d4f3c,23,48),(0x28ede4146d7d9319ea0,24,35),(0xcfcbf37a995f82ffc,24,38),(0x6ed280591bee8611c,24,43),(0x5b4ac0ce81423da8c4c,24,52),(0x8bb63f1e55b3ad18dc,25,48),(0x32bc78ccc0ac38fc858,25,49),(0xad592cdaffeab2b58,26,43),(0x22c81578a5df1b7c04,26,44),(0x40ea3635d29d817458,27,35),(0x1c2484632e61fab00e,27,44),(0x26b7cf9553f18ad58f0,27,48),(0x573cc7b92fcbcfddc7c,27,51),(0x48cd3bc5ea375d04b0,28,29),(0xba25264e85613718e,28,44),(0x140c7f4fb27445b5314,28,51),(0x1fb7cb1d6c241535b0,29,29),(0x688506e3565b723a60,29,31),(0xc9c3e14325a34c06f0,29,32),(0x85a915f1923a6629b8,29,46),(0x3ae29fafbe4a87bebd4,29,52),(0x48a2efba27e44c006,30,44),(0x2286e1ecee1b65d48,31,43),(0x77f5e3086fa58ab50,31,44),(0xa12b17baee0a8270c,31,51),(0x4bd8b49a998ec92e24c,31,52),(0x422fbbf4011450ccb28,32,49),(0xa67851661a5c1e468,33,43),(0x419ab4b9d35c1991e,33,44),(0x1ac3078c43a6cd40e,38,38),(0x6472fc71cf2292d0,38,43),(0x6e857d2f49cdff731,38,44),(0x4c39bb4527d3e4db4a,38,46),(0x3c5efceb6ccf241e8,38,49),(0x1a14748c2683e229e,41,43),(0x44c63c5577642757a4,41,49),(0x3d869c7e6b46888d1,42,44),(0x3d788300e1c3f59935c,45,45),(0x48107b69ec9d68936e0,47,48),(0x1fe3e388b166935c6aa,48,48),(0x221079c4a95dbc4aed2,48,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t327 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N327

namespace W113Vega13.C12.N328
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t328.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x28b08102da2cc9500,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f020132020c020b06]⟩,⟨2,0x314bddeebe374c100,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f020c040132020b04]⟩,⟨2,0x15cbae1f85794c0b00,0x10110102100,[.raw 2 0x3dd77df 6 0x12e02013302]⟩,⟨2,0x46e63252d0e3dc080,0x1101001210011,[.raw 2 0x177ddf5 23 0x533022c78230220021a1c131412020e160d7d13012e02]⟩,⟨2,0x679e57d48cb57d180,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12e020533022c78230220021a1c131412020e160d7d13]⟩,⟨2,0xed480b1b7738adc80,0x1101102111000,[.raw 2 0x175f57f 10 0x12f020c020b06013202]⟩,⟨2,0x2885b188c77e38f80,0x1101120111000,[.raw 2 0x175f57f 8 0x131020b04013202]⟩,⟨2,0x102d766771d348e080,0x1110012000111,[.raw 2 0x15f7fd5 10 0x132020c020b06012f02]⟩,⟨2,0x113b9efaabd90e900,0x1001001210011,[.raw 2 0x1f7ddf5 17 0x19331930192d012c0129190b012e020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t328.length) := [(0x77d49050f5f4f3d00,10,24),(0x7597c37543356d4700,11,32),(0x8e2f611aed72f480,11,41),(0x1b07767dc4c83f680,11,42),(0x10422284867b741080,11,48),(0x301bcd0a8013b98000,12,18),(0x39f7d8e9f848a60100,12,20),(0xa3f4ce6b25f370b200,12,24),(0x2e22a75570220e5800,13,14),(0xb3de2e73c18228500,13,24),(0x8d97eb3f3feb59d00,13,31),(0xfc7e6641276db600,13,38),(0x282d30bc89f966600,13,43),(0x9951bd8bc66a18780,13,46),(0x4cd573ec04aab00,13,47),(0x43f09851c595d100,14,32),(0xcd120b3071cedcfe,15,44),(0x2949e90a40f4d7c300,15,51),(0x18951b2bf917639c00,16,18),(0xb6e64e7ad45978700,16,31),(0x1c80ec3ce93beac500,16,36),(0x1dfb6dfc21b106800,16,43),(0x3590207793a4462e00,16,49),(0x2029e86deda3012800,16,51),(0x2553f30fd19274bf00,18,36),(0x401c59b390f50d3500,18,48),(0x2df1617097fcc265c,18,51),(0x1c9d35e9cf07b7c0,19,43),(0x210d2f2e32d6d591a4,19,51),(0x1f2607abcee82440,20,43),(0xccdd334801ea8ec80,20,51),(0x33d1d9b0bff8c9200,22,36),(0x10a10b942df39d144,22,44),(0xa11e50ede11ee1700,22,49),(0x3542cfe2496952800,24,29),(0x18d15ffc740423dc0,24,43),(0xbc42296cfa3319d80,25,48),(0x72f0bb7f044445b00,25,51),(0x53c94d8a092c4400,26,43),(0x84127321105a22c0,26,44),(0x322e6e36f019d4a800,27,35),(0x95feccd833462540,27,43),(0x242a7924546fb4be,27,44),(0x96ff720dab9a87a80,29,29),(0xc9382dcbd1c09000,29,32),(0xd646b0c23d303e00,29,33),(0x226833e5c1736ea680,29,36),(0x8973aaa21af1540,29,38),(0x12e09e0da01db86a80,29,45),(0x27a74d0e179ba29900,29,46),(0x371640a78e95b05780,29,47),(0xbe77cd106d1e27ac0,29,49),(0x155172eb4b4331206,30,44),(0x459bb2465e31c4900,31,35),(0xc934aec364947300,31,43),(0x3ae152f9bfb803800,32,49),(0xf8bf483f5c07bd300,32,51),(0xcc85296895ee2900,33,43),(0x2fb48ab158e28bdc00,34,36),(0x9fb51525e934c50a,34,44),(0x2cd4d7f32b1610dac,35,44),(0x1c926c9ae25be59a180,35,49),(0xd88b60a306623cd40,37,48),(0x636c89f016090c0,38,38),(0x11f05c632ef11a80,38,43),(0x5b3f655bba9d8a34,38,44),(0x9eacdc2260ddde480,38,46),(0x229de189aae8260,41,43),(0x143b948c6679330d,41,44),(0x52a266a500c5c316,41,51),(0x546b46ad816d779a,42,44),(0x1028a0e68a94fd54,43,44),(0x10ba2e2d8c5a591c0,43,51),(0x180045e410707f0d,44,44),(0x2441c0e203a03d2140,45,45),(0x41290cf82c155f39c0,45,49),(0x1276e942345ac6d0c0,46,46),(0x82b6c53c00091b3c0,47,47),(0x19f36df90dc8447100,47,49),(0x5797014a8b4b8de6c0,47,51),(0xfaa555c2e415c2d00,48,48),(0x45447a092caddf3a40,48,49),(0x377b37538e73783400,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t328 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N328

namespace W113Vega13.C12.N332
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t332.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x115d9cd725334551ac4,0x10210101100,[.raw 2 0x3df775f 13 0x12e021934012c0129320c1909]⟩,⟨2,0x2aa9076b05726ec9546,0x10120101100,[.raw 2 0x3ddf75f 6 0x12e02013202]⟩,⟨2,0x4963397ddce80b1a4f8,0x101201010011,[.raw 2 0x377ddf5 11 0x1934012c01291907012d02]⟩,⟨2,0x19a79b8dbf32d412d8,0x1101201010011,[.raw 2 0x177ddf5 13 0x1934012c0129320c1909012e02]⟩,⟨2,0x10a717fbc466778295c,0x1010210101100,[.raw 2 0x1df775f 11 0x12d021934012c01291907]⟩,⟨2,0x1608878894d5a3e8bc,0x1010210100100,[.raw 2 0x1df77df 27 0x133025f34052f022c021f141d021a121902121410020d5a036417]⟩,⟨2,0x3a6b71705dd8fb5f668,0x1110110201100,[.raw 2 0x15d7f5f 21 0x12d020b042830012c081d021c0a19081028032d0f]⟩,⟨2,0x1d54031fe156df9b4f0,0x1101021010011,[.raw 2 0x177ddf5 6 0x13202012e02]⟩,⟨2,0x155642cd46ffd011854,0x1001102111000,[.raw 2 0x1f5f57f 12 0x12f020c0401320131012e06]⟩,⟨2,0x4692bbe749113a84114,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f0201320131012d06]⟩,⟨2,0xc61da3b464d616a9c8,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1320131012d06012f02]⟩,⟨2,0xa854006127aeaddf48,0x1001001210011,[.raw 2 0x1f7ddf5 35 0x19317d30322f042c012b3223281d32190a160a121e1003900c640301e11b012e020b04]⟩,⟨2,0x97e708031b058f0c,0x1001101211000,[.raw 2 0x1f5dd7f 14 0x12f020c0401320131012e022208]⟩,⟨2,0x778ff45c3942555d60,0x101201011001,[.raw 2 0x377dd7d 11 0x13402192d012c01291907]⟩,⟨2,0x90037b0b915a5af784,0x1101001010211,[.raw 2 0x177ddf5 28 0x1d2c102b1e211e1a1e1301821201be1101be0e01a00d06eb13012e02]⟩,⟨2,0x1c3f9d3bb31db29e32e,0x10102101100,[.raw 2 0x3ddf75f 10 0x131012f012d06013202]⟩,⟨2,0x7ac1fdf90f1e073a58,0x1001001211001,[.raw 2 0x1f7dd7d 17 0x130020c020306192e012c0129320b1909]⟩,⟨2,0xd8cef9f20755376bbc,0x101101011002,[.raw 2 0x375dd7f 19 0x1340214331431012b0819081602150a102d0f]⟩,⟨2,0x9a5d3450133767e28,0x110110101200,[.raw 2 0x35d777f 35 0x12e020b0408b32f332c312b282128172815281414123c1103c20e3c0d10e60c09fb19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t332.length) := [(0xa147abb096011cf610,3,41),(0x11266f4f34c79b4a6cc,3,43),(0x18326b0cdc72f0de538,12,43),(0xe98450ac13915df858,13,13),(0xd30515237ba5e1bc96c,13,14),(0x143624c821f34e2a7ac,13,20),(0x18a606bfb0749dafd10,13,23),(0x2e7b9e6aeeba7438efc,13,24),(0x47a2b6ec24f1948128,13,29),(0x10985d3f2aa6661780,13,33),(0x24cdf4a89776959cbc,13,43),(0x86d56108c35bbb44e8,13,52),(0xcb1981a8691f3f41ec,14,43),(0xb929c8e5c4e75a4662,14,44),(0x23708a360862e5b6bf8,15,15),(0x92657151f54dcfb720,15,43),(0x5d9a021efe02507de60,16,16),(0x9ebb448c75cd22bed8,16,32),(0x3824fe775d426447dc,16,43),(0x7cab478b5b9727a464,17,44),(0x4937f9cb2ef32aa86a0,18,18),(0x10cbb4f8d204dc8f2b8,18,25),(0x7f2173ff8aa1ee207e,18,44),(0x54610315de20bc93524,18,50),(0x104987e83fe2a2ff9e,19,44),(0x46360975f7d4e644cc4,20,47),(0x4a5478782dd28119e40,22,24),(0xbf0b1525500cbc955ec,22,52),(0x2c6f0f271e7f703f6f8,23,47),(0x27eae9fa91dad2be3a8,24,25),(0x1a2c07fef891ca8f38,24,43),(0x192f2f7e459285f7eec,24,47),(0x18d8099b0ae34cccb94,24,48),(0xb9d32d2c728e42c0ba0,24,49),(0x67c0d2856bd2492aa0,25,25),(0x691f2084c75e2ef560,25,44),(0x4939db7b8834fb4c38c,25,52),(0x2b1ab5acdc2b2bc050,26,44),(0x98fa8f6dc2b1441de54,26,47),(0xb6c09b48f8768c78bac,26,48),(0x11f9773f3b4a2e8b54,27,44),(0x127bce56735f6290d20,27,46),(0xa7b925ae97eb1150ba8,27,49),(0xa6913802f518e47f70,28,44),(0x7478f2e3efe5b9bb8e8,28,52),(0x12cf98eea7ba4bc2af8,29,29),(0x194ba616fe777055598,29,31),(0x91de8669d803e06500,29,33),(0x86b8c93823602ba60,29,38),(0x652e258e2700f6ae0,30,44),(0xe9640a42f33967080,31,43),(0x140ab60129f7277bf0c,31,51),(0x1af4c81c814913b20af8,32,52),(0x1d95cfd537ff6d8050,33,44),(0x875338a22da5c1f740,35,41),(0x4eb5b3c55159bd39f4,35,42),(0xdf09f60bdd1f69082,38,38),(0x4232e3ff4e1b9c61a,38,43),(0x1205af5959239cb9102,38,45),(0x5618a17435afcd420e,38,46),(0x4769aca9ec99163dc4,38,49),(0x7a23f1e2d4eef0a452,38,51),(0x23ccbaaa867d6e5be06,41,48),(0x6afdb2c923d9818454,41,49),(0x1dfe4689c8223c19f6a,41,52),(0xd94afe367000c8c01,42,44),(0x231db0ae3821997660,42,46),(0x84db378d7f0ee45f0e,42,47),(0x8850d26715f21ebac,43,44),(0x6b5d9716242606cec4,43,45),(0x133edc1560df72e7856,43,52),(0x1416047ea875f5c0f,44,44),(0xafa57aff381c207de44,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t332 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N332

namespace W113Vega13.C12.N334
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t334.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x51a9c79a0a0ce0010,0x10120101100,[.raw 2 0x3ddf75f 6 0x12e02013202]⟩,⟨2,0x52500f4a0d2032e28,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x3865a3a777f4c1e6c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f020c040131020704]⟩,⟨2,0x36245f472156dc230,0x1101021010011,[.raw 2 0x177ddf5 6 0x13202012e02]⟩,⟨2,0x5728560ebafcdd630,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f0201320131012d06]⟩,⟨2,0x234ef2e4cc8f0ca44,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117012f02]⟩,⟨2,0x52630fa4a8e17f9d8,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1320131012d06012f02]⟩,⟨2,0x4527f0cca1979d04,0x110012000111,[.raw 2 0x35f7fd5 10 0x131020704012f020c04]⟩,⟨2,0xac1527f6566e6730,0x110110201110,[.raw 2 0x35d7f57 34 0x68735012c1f2b012a01290baa2204ec1e141c141a02c0100a0f1295170130020c04]⟩,⟨2,0x3265fb85f9fc9d020,0x1110110201110,[.raw 2 0x15d7f57 31 0x12a0429042628210a1f0a1e281a0a160a14141201c6100a0e03ef19013002]⟩,⟨2,0x97379234d06a97c4,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013102]⟩,⟨2,0x736f3221630aec74,0x101101210001,[.raw 2 0x375ddfd 15 0x192f012b012a320b19090134020304]⟩,⟨2,0x6bb51bb3ba0abe0,0x1110010201110,[.raw 2 0x15f7f57 15 0x134020b020306192f012b012a1907]⟩,⟨2,0xf17d544c76df1084,0x1101001210011,[.raw 2 0x177ddf5 27 0x72c02de230420021e041a02164c134812020e4a0d02ed15012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t334.length) := [(0x15cc9427eb64110da8,3,13),(0x37650e041bba004ea0,3,16),(0x6f6d069c67eadcd58,3,20),(0x2432ef97b038c10590,3,24),(0x13fb0655a463f051a0,3,29),(0x72e3449152d8a09a40,10,36),(0x216d27cfe16b1c627c,11,11),(0x3842933f5065d3880,11,17),(0x44e55ffd61b1068890,11,18),(0x2ba19ce60033f92918,11,29),(0x35dacf1ac12b247ac,11,44),(0x2630c552a2c9582c,11,47),(0x10b09a31aebbe998a4,11,50),(0x90a5650dba12af030,12,16),(0x21d2e838e3336bcac0,12,23),(0x9b782b17bfc06e088,12,24),(0x232683f1b8e942a700,12,36),(0xcb26cf9b56cf1c24,12,43),(0x19381e5b3a1b26e880,12,50),(0xcc4945b67f167a600,13,14),(0x50f25e5c050b02810,13,24),(0x2ab879235a04b6728,13,31),(0x28f8ed4adfe9a5c8,13,38),(0xdc57b830aa807308,13,43),(0x912565ee8867d598,13,44),(0x6916f2f5ec2b498b0,13,50),(0xec430af29894167c4,13,53),(0x22e515ebe322fb6d0,14,14),(0x617983662d3658b0,14,43),(0x63505078a932af5c,14,44),(0x5c8a14111c50bf4,15,43),(0x1703baa358f849b14,16,16),(0x6afd6f2d77df907e8,16,18),(0xbad5f854a13cf08e,16,43),(0xb5a2e8ec8aa6c3b4,16,44),(0x700376a33bde30dc,17,43),(0x12551cf201655529e,17,44),(0x4b3643c3a95c6b92,18,44),(0x158e8a2b6da90d5dd4,18,47),(0x25a487b972a24900,19,44),(0x57319e0a4f13e4668,22,24),(0x3f1d07fb9a7df85a8,22,53),(0x6cd8005aec0378e2,23,43),(0xc3205eee269ee6460,24,34),(0x449348479bf290650,24,52),(0x553d6300f1c4346,26,43),(0x14a28e85d66d38d60,28,53),(0x77f7eb0715f54a46c,29,36),(0x4034691cc9bdba,29,44),(0x4bce9b9cd8790f0c4,29,46),(0xab82dec0a08c55c8,29,47),(0x8669c277d2de78e70,29,53),(0xc85ce126376aab8,30,53),(0x26b06236fc5e7818,31,43),(0x11b0a0c1f93256e26c,32,53),(0xb09c98c2b59005d8,33,43),(0x2427e83a523bcd58c4,34,34),(0x13a3c7c5db01ed2be8,34,36),(0x60d7766d9683142018,35,50),(0x9b0cdfb7e80f3f02,36,38),(0x542d8bec221056b95a,36,49),(0xc696fae2f08aef54,37,44),(0x11bcfb0fc3278b6f,38,38),(0xadbe2574d98aa2e,38,43),(0xa0d322c4cc8316d4,38,49),(0x738b6c68e5814ab6,38,50),(0x61a514b6fc12f2a,44,44),(0x73f697089c00ce85,44,49),(0x260854b6f586a7552,44,50),(0x17978bf39788ea4fe,44,51),(0x13696d8cd8d3567a2,46,51),(0x2f508c99a5a275fc2c,46,53),(0x1bcc0705f2ac531b8f,47,47),(0x1594e0a6f1b93350a4,48,48),(0x35a7296d6fbecb219e,49,53),(0xf9a698e7fc5c29881,51,51),(0x2e394444060de93f56,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t334 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N334

namespace W113Vega13.C12.N337
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t337.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x497b7,0x1001100111200,[.raw 2 0x1f5f57f 15 0x1936012c0126190701320131012e06]⟩,⟨2,0x37e90,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,85223,0x1101021010011,[.raw 2 0x177ddf5 6 0x13202012e02]⟩,⟨2,0x2eeda,0x1110012000111,[.raw 2 0x15f7fd5 24 0x6935022c02212a1f02191610160f420e140d01d713012f02]⟩,⟨2,0x1ff7b,0x101101210001,[.raw 2 0x375ddfd 29 0x19371e30142f012b021e021d0a1b02180a130c12640b50170134020304]⟩,⟨2,34058,0x1101210001,[.raw 2 0x3f5ddfd 15 0x192f012b012a19070134020b020306]⟩,⟨2,118,0x110110201110,[.raw 2 0x35d7f57 10 0x127020b040135020904]⟩,⟨2,16034,0x1000110110200,[.raw 2 0x1fd75ff 31 0x1937193505330f32012c2824021d1218040f040d1e0b371701310209020306]⟩,⟨2,11419,0x1101001210011,[.raw 2 0x177ddf5 27 0x72c02de230420021e041a02164c134812020e4a0d02ed15012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t337.length) := [(2320,0,0),(4968,0,1),(3194,0,2),(3699,0,3),(2935,0,4),(4276,0,5),(3719,0,6),(4842,0,7),(3457,0,8),(3499,0,9),(3493,0,10),(3689,0,11),(3806,0,12),(2207,1,1),(2035,1,2),(3971,1,3),(2887,1,4),(4857,1,5),(4203,1,6),(5517,1,7),(3821,1,8),(3509,1,9),(3449,1,10),(3957,1,11),(3917,1,12),(1985,2,2),(4019,2,3),(4845,2,4),(2998,2,5),(3855,2,6),(3077,2,7),(3991,2,8),(4267,2,9),(4840,2,10),(4055,2,11),(4581,2,12),(1880,3,3),(3760,3,4),(3740,3,5),(3754,3,6),(3765,3,7),(3758,3,8),(3720,3,9),(3789,3,10),(3778,3,11),(3744,3,12),(0x202d43,3,13),(0xc43cf,3,15),(0xe7819,3,16),(0xf31e0,3,24),(43153,3,29),(0x8c255,3,31),(0x37dc95,3,36),(0x6b746,3,39),(71436,3,43),(0x847d6,3,47),(0x1992c0,3,50),(0x2eef25,3,54),(2338,4,4),(3049,4,5),(3582,4,6),(2421,4,7),(3918,4,8),(4182,4,9),(4132,4,10),(3728,4,11),(3783,4,12),(2514,5,5),(4675,5,6),(4089,5,7),(4415,5,8),(3021,5,9),(2200,5,10),(3749,5,11),(2228,5,12),(1611,6,6),(3763,6,7),(3714,6,8),(4610,6,9),(2978,6,10),(3718,6,11),(3226,6,12),(2857,7,7),(3241,7,8),(2925,7,9),(3990,7,10),(3759,7,11),(4394,7,12),(2027,8,8),(4254,8,9),(2976,8,10),(3785,8,11),(2919,8,12),(1318,9,9),(3818,9,10),(3713,9,11),(3363,9,12),(2816,10,10),(3728,10,11),(5606,10,12),(1867,11,11),(3737,11,12),(0x7dca2,11,17),(0x16ca14,11,18),(0xeb5e0,11,19),(0x3c51f,11,29),(0x53419f,11,36),(0x18aaa,11,43),(53767,11,44),(0x2a477a,11,47),(0x1eff81,11,50),(0x1e18f,11,54),(2817,12,12),(0x144d68,12,24),(0x3e407f,12,34),(0x21d42,12,44),(0x4533b,12,46),(0x193c4b,12,47),(0x275def,12,50),(0x15cf9f,12,55),(0x44fb8,13,24),(0x27d9b,13,29),(0x83570,13,37),(34861,13,44),(0x205c8,13,50),(0xb20c3,13,54),(71258,15,24),(25398,15,29),(15210,16,24),(0x37af7,16,29),(2723,16,38),(6606,16,43),(28387,16,44),(0x9cd9a,16,46),(34913,16,49),(22600,18,44),(6485,24,24),(0x6ba1a,24,34),(33674,24,43),(12185,24,44),(0x4cea0,24,47),(0xaa119,24,52),(0x18b51,24,54),(0x28d82,29,36),(33383,29,43),(8891,29,44),(0x65b61,29,46),(0xc354b,29,47),(71571,29,53),(35244,31,36),(0x30dc2,31,49),(0x68c4a,31,53),(0x24ba82,36,36),(10089,36,46),(0x19e8e0,36,49),(37339,37,43),(9074,37,44),(0x6fd31,37,47),(63236,37,50),(22814,43,54),(1905,44,44),(66208,44,47),(35641,44,50),(49244,44,54),(0x175062,47,47),(0x1f123c,47,54),(0x115f35,49,50),(0x89083,50,50),(0x17abfc,50,53),(0x17c565,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(472,![24,36,-33,0,-30,40,11,30,6,-10,-35,0,-26]),(1139,![4,-2,-3,0,1,-18,29,-5,12,-40,5,0,-5]),(1025,![18,19,-5,0,-17,-17,-11,38,-21,-12,32,0,40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t337 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N337

namespace W113Vega13.C12.N338
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t338.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2fd39313e943a254aa0,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12e020537022c78230220021a1c131412020e160d7d13]⟩,⟨2,0x10a4c3c7eaa04327628,0x10120101100,[.raw 2 0x3ddf75f 6 0x12e02013202]⟩,⟨2,0x571124647327178cd64,0x1001100111200,[.raw 2 0x1f5f57f 15 0x1936012c0126190701320131012e06]⟩,⟨2,0x17709b110d2bb16ed98,0x1102111000,[.raw 2 0x3f5f57f 24 0x12f026935022c02212a1f02191610160f420e140d01d713]⟩,⟨2,0x11dcc93fd89a0cb50b0,0x1001102111000,[.raw 2 0x1f5f57f 12 0x12f020c0401320131012e06]⟩,⟨2,0x4d4e80ce1ea63838bac,0x1101021010011,[.raw 2 0x177ddf5 6 0x13202012e02]⟩,⟨2,0x29c72d1f52cb0df0d58,0x1110012000111,[.raw 2 0x15f7fd5 24 0x6935022c02212a1f02191610160f420e140d01d713012f02]⟩,⟨2,0x699ea72ad0a59b7cc4,0x1000110111200,[.raw 2 0x1fd757f 36 0x4b377d354b32192f01962e042c012b019624141f64181410280f0a0d02c51b0131020904]⟩,⟨2,0x192796aad53a4a78cf4,0x1101210001,[.raw 2 0x3f5ddfd 17 0x192f012b012a190701370134012e020b08]⟩,⟨2,0xced734d4ab0c47536c,0x110110201110,[.raw 2 0x35d7f57 10 0x127020b040135020904]⟩,⟨2,0x8140ebc1aafb1994a0,0x1110110201110,[.raw 2 0x15d7f57 31 0x1937032a062907263c21141f0a1e3c1a14160a14141202ae1005f319013002]⟩,⟨2,0xbf53ee8d691a217b0,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117012f02]⟩,⟨2,0x890c1d0cfb36f94bc4,0x1110010201110,[.raw 2 0x15f7f57 17 0x1370134012e020b08192f012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t338.length) := [(0x5dd3a4ae1ccb19d4fa0,11,16),(0xb1b3ef73a3759028830,11,18),(0x149d94ff8e3b3c731648,11,19),(0x3114cf0fab19bee2598,11,29),(0x329a99626ac28e4b558,11,30),(0xb705b89d9328e95e660,11,32),(0x1f85d10e1f830a2a158,11,43),(0x53634abf08504ac0a90,13,14),(0x1a395d00fe169642304,13,55),(0x264610a8a0fd0f1ba6,14,44),(0x335db4230f28afbec2c,14,52),(0x1942c99652160671668,15,29),(0xe898d32c219e5b0dbb4,15,55),(0x3c08d18e93edb15f848,16,16),(0x22698efb5f110a9dd88,16,31),(0x199a4279608e8db2e,17,44),(0x1a0dffb2fa8cf82b08,18,43),(0xe5edaa7e5eb986f08c,18,44),(0xbfbb960c697446a8114,18,47),(0x294c702ae56e9b8b240,18,53),(0x18547d06fea170c0944,19,47),(0x214d46227f819661080,20,20),(0x180d38b162dccd53874,20,46),(0x12d63b0bebd8405e8d8,22,24),(0x19044797b2f6182cfc,22,51),(0x5ab0320b9103604ae88,22,54),(0x4bfe1ef4a6da1e198,23,53),(0x1db01c487abf48f48e4,23,55),(0x6f8dc81ecf66293ccb0,24,34),(0x54b1529dc1e31a7250,24,35),(0x103c941c4a798850794,24,38),(0xcfb3ce9ccf9d998f74,24,43),(0x76a6e39e64d4e9aba00,24,49),(0x17d38d3ffc8678c88580,24,52),(0x94af3b776d8d42987e0,24,55),(0x2ad7c6d63604d93440,25,50),(0x54c9d8fa7016c77b120,25,54),(0x26b1c88d30c59378e80,25,55),(0x40fd8be08a5e21918fc,27,53),(0x119e07e833c600199d0,29,29),(0x1cc5baf833357189bb0,29,32),(0x16503fed26a479f8188,29,34),(0x50689bc094d8d475e0,29,38),(0x51224e8c080e7c4688,29,43),(0x5c99f30e99be6a46e8,29,44),(0x90231b56788d78dd2f4,29,46),(0x273c65226e4bcd4c5c8,29,47),(0x2c0fc4ef5d732695d80,31,31),(0x2f4a09d40340ac7c078,31,36),(0x29ae761765424287df8,31,49),(0x65b1d92dcefed8670c4,31,53),(0x1945ce6ad8ce67ccd48,36,43),(0x90d54410bc887eab3a,37,43),(0xa2bae9b258bd7fcaeb,37,44),(0x378ac7122cc905e6fc8,37,48),(0x918dd9e09464dae184,38,54),(0xe255ce837dfcd8d524,38,55),(0x6b059ae157ac4332e4,41,47),(0xeb3d3cf21280939546,41,55),(0x2f0921bf1b555d119e,42,48),(0x6d6f79b3aaa75fed92,42,50),(0x21c2e139c23ae29842,42,53),(0x1651115b7d48122b6b4,43,45),(0x9c5d76427f7358d1d0,43,51),(0xe895fe76cdd6590144,43,54),(0x1e4331d5059dd9020be,43,55),(0xcca61e49a5b549908,44,44),(0x1b3b07c1a3567fc2d6,44,49),(0xc08c8edac067d1f946,44,50),(0x2cc16aac582691690e,44,53),(0x907df10bbdfdfc47db,44,55),(0x3afe13e52db80a2875e,45,45),(0xbd5d0b7f1cc671c677e,46,51),(0xc82d1dc2c44689d6a64,47,47),(0x1473d808a5a5943157b6,47,54),(0x17ce16dad2b591e56046,48,50),(0x8348041f0e9c9a63a04,50,53),(0x93d4f19bfa26c811a14,50,55),(0x1055ca8fead49d9c02f8,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t338 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N338

namespace W113Vega13.C12.N340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x38f721d162106d2708,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12e02072c02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x12aa023db4d8a7c478,0x1010110200100,[.raw 2 0x1dd7fdf 30 0x1330219323730052f012c14230a22021f0a1d02120e10280b0182033219]⟩,⟨2,0x294e36bc998a99669e0,0x10120101100,[.raw 2 0x3ddf75f 6 0x12e02013202]⟩,⟨2,0x26a5a86d6fd03854da8,0x1100110101200,[.raw 2 0x17d777f 37 0x1370203a93107e82f03a92d2b2c2b2b1a263c2101e61d01e6163c1501c80e01c80d08fe19]⟩,⟨2,0xbd07a5c0a8153beac8,0x110010200110,[.raw 2 0x35f7fd7 27 0x1360222040f35192f012b0221041f02170c140c12060e140c2d15]⟩,⟨2,0xde2244f15fb7ad68c8,0x1102111000,[.raw 2 0x3f5f57f 24 0x12f026935022c02212a1f02191610160f420e140d01d713]⟩,⟨2,0x100d7b4cc831bbfd8,0x1101211000,[.raw 2 0x3f5dd7f 31 0x12f02492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117]⟩,⟨2,0x1549bd5793d34f37030,0x1001102111000,[.raw 2 0x1f5f57f 24 0x12f020c0401c836092b042a01c823501f0a1e320e03a90f]⟩,⟨2,0xca9e43bc86c4421558,0x100101210001,[.raw 2 0x37dddfd 41 0x99737193604bf3504bf30192f1c2b022a01290a2001fa1e03cc1d0a13141209e21b01340209020306]⟩,⟨2,0x463a1f6bd742ce660,0x100101211001,[.raw 2 0x37ddd7d 29 0x1e3719360f352830192f022b0a1f0c1d0e1214103c0341170134020904]⟩,⟨2,0x194414a18a96f6442e8,0x101101210001,[.raw 2 0x375ddfd 36 0x1f037193201f030022c032b012902260a1e421d321c1e1b0a18281302ed1b0134020304]⟩,⟨2,0xb05e8c121c937d0160,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1340205370530052f021f021d021c021a02120a0b0f13]⟩,⟨2,0x1ac0de3adfa59fe2f18,0x1101021010011,[.raw 2 0x177ddf5 6 0x13202012e02]⟩,⟨2,0xc3299557cb19cd2ff8,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117012f02]⟩,⟨2,0x1a18534fe50b63d1730,0x1110012000111,[.raw 2 0x15f7fd5 24 0x6935022c02212a1f02191610160f420e140d01d713012f02]⟩,⟨2,0x9587e7f3e912f9930,0x111010200110,[.raw 2 0x3577fd7 31 0x13602220209063c35192f012b3c2402210a1f02170c140c12320c3c035a17]⟩,⟨2,0x29edd805df51fe0a8,0x110012000111,[.raw 2 0x35f7fd5 24 0x1c836092b042a01c823501f0a1e320e03a90f012f020c04]⟩,⟨2,0x198460ee567d17a4808,0x110110200,[.raw 2 0x3fd75ff 33 0x4b374b3619331930322f322e032c052b03290a1d1e187d170131020c0209020308]⟩,⟨2,0xcdea804d613191c0d0,0x1101121000,[.raw 2 0x3f5d77f 28 0x12f02102c202b032a1e211e1a01a01001be0f01a00e01be0d06eb13]⟩,⟨2,0x1248e0b77c7c5bc548,0x1101001210011,[.raw 2 0x177ddf5 27 0x72c02de230420021e041a02164c134812020e4a0d02ed15012e02]⟩,⟨2,0x870164948c0b92b530,0x1110010020111,[.raw 2 0x15f7fd5 28 0x102c202b032a1e211e1a01a01001be0f01a00e01be0d06eb13012f02]⟩,⟨2,0x98909932cf14154e0,0x1001101121000,[.raw 2 0x1f5d77f 30 0x12f020c04019b36092b221d061b0c1a16181c161c100c0f018c0b01aa15]⟩,⟨2,0x27d7eec205c2511490,0x110010020111,[.raw 2 0x35f7fd5 30 0x19b36092b221d061b0c1a16181c161c100c0f018c0b01aa15012f020c04]⟩,⟨2,0xc2dd496b38d8f60728,0x1111001001211,[.raw 2 0x157df75 33 0x131020c02090203084b374b3619331930322f322e032c052b03290a1d1e187d17]⟩,⟨2,0x45487be9779a6b51e8,0x10102100100,[.raw 2 0x3ddf7df 12 0x1330131012f060132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t340.length) := [(0x17f437e912208bc8bf0,3,38),(0x8bedd58afac1346f98,3,41),(0x337d87e2c25105ba840,13,14),(0x20c467fd30a32003e10,13,21),(0x8bc566b95e19839580,13,22),(0x3ab43a882c4fc97520,13,25),(0x1ca49be0645ae013970,13,26),(0x255ae6c3846b498300,13,38),(0x5c40d64ead7b565398,13,43),(0x19e4721149e7be4814,13,44),(0xaf9aca9d4649107880,14,14),(0x24f8aa288c72731b50,14,43),(0x2052b19ea07134e804,14,44),(0x5e0ad061f1be2da0f0,15,43),(0x6355654588250884bc,15,44),(0x4b90ef0f884279f6a8,16,43),(0x2542444721adca468e,16,44),(0x479b4608984f524374,17,29),(0x51ab9277556f29e823,17,44),(0x2fe25437741d8c8cad0,18,18),(0x6a408426416957817c,18,29),(0x38f08847a8d88bd0678,18,48),(0x39994b32826123a0ed,19,44),(0x28def39f905eecb7040,20,20),(0x82701026d94463d65,20,44),(0x8f6f1461a117655a4a0,20,46),(0x1a2620b82a9da4cb310,20,51),(0x111880f5a262d98308,20,52),(0x9be857f0b05c5004f,21,44),(0x369b47e5f07a111a290,22,24),(0x215e3403ad86a2d4c0,22,43),(0x365a6bd29b1aa1714,22,44),(0x185a8ceed08fc52e7c0,22,50),(0x1142e20227ea78cb828,22,54),(0x93e66124ebbc6ba33,23,44),(0x24c9e3c9b4834a15b8,23,52),(0x39ea53f383b86877b68,23,53),(0x689014864af6297d20,24,38),(0x2f3cacfd3b94a36f4a8,24,48),(0x19574226a0c23e4ee88,24,52),(0xab515ca34e748ad72b8,24,53),(0x223c6d412e2298dd37,26,44),(0xec018d93d14edf7c88,27,48),(0x911e04c623eae4e80b8,27,49),(0x10211a2396d3225500,28,43),(0x2958f1df3d3c0ac33d0,28,55),(0x1d558e24ae270a49700,29,30),(0x52d70e810df18ea4d20,29,32),(0x53f931ac61b9ea7296,29,38),(0x1bfc5de8988d0a7cb8,29,41),(0x50109fb4e924172330,29,43),(0x32a0e09b26a7b3f4af8,29,48),(0x24195a57258f652298,30,43),(0x2f1be6b164df6db5b0,31,43),(0xe93419fb9922bc6670,31,49),(0xdc1241bc8c3e6eae8,32,43),(0xa5c0b263659fd9d8d00,32,55),(0x376149319381dcc8,33,43),(0x5ec7439a1121a0bc4,38,43),(0x38c2a638553bcfd3c4,38,47),(0x1023eda6eaccdfe842c,38,54),(0x1369472865a0c6ea70,38,55),(0x3dad34cbf02b6c20a,41,44),(0x5d0d90bd2df3dfd34,41,47),(0x4380b24a4605c95a98,42,54),(0x66a98eced5755103de0,45,45),(0xa3726fa2f95794cf2c0,48,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N340

namespace W113Vega13.C12.N341
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t341.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x11c7814ab6e6a08b,0x101101211001,[.raw 2 0x375dd7d 30 0x2d30018c2f022b5a22241f021e141c141b141a3a1202980b029d17013402]⟩,⟨2,0x613a446badf753d4,0x1020110101100,[.raw 2 0x1fd775f 8 0x12d020137020b04]⟩,⟨2,0x529ced804b653b98,0x1101210001,[.raw 2 0x3f5ddfd 15 0x192f012b012a19070134020b020306]⟩,⟨2,0x12f9e8cc2cdca7d3,0x1101211001,[.raw 2 0x3f5dd7d 8 0x128020134020b04]⟩,⟨2,0x2594ac7cabd43ae4,0x1001102111000,[.raw 2 0x1f5f57f 24 0x12f020c0401c836092b042a01c823501f0a1e320e03a90f]⟩,⟨2,0x62e768c759c88196,0x1000110121100,[.raw 2 0x1fd775f 28 0x32363235032c022b64243c181e1714101e0f640301e1150137020b04]⟩,⟨2,0x15b7b3d5b6c98dc3,0x111001020011,[.raw 2 0x357dff5 28 0x137020b0432363235032c022b64243c181e1714101e0f640301e115]⟩,⟨2,0x39fdb6a53c00e2c,0x1101001210011,[.raw 2 0x177ddf5 27 0x72c02de230420021e041a02164c134812020e4a0d02ed15012e02]⟩,⟨2,0x2e8c528b4f4b2aa7,0x1121001010011,[.raw 2 0x177ddf5 10 0x137020c020b06012e02]⟩,⟨2,0x588f7ef83997ca55,0x110012000111,[.raw 2 0x35f7fd5 24 0x1c836092b042a01c823501f0a1e320e03a90f012f020c04]⟩,⟨2,0x3ae5f41fc222f32f,0x1110012000111,[.raw 2 0x15f7fd5 24 0x6935022c02212a1f02191610160f420e140d01d713012f02]⟩,⟨2,0x467c98527f23d3e,0x1010010200110,[.raw 2 0x1df7fd7 30 0x134022d30018c2f022b5a22241f021e141c141b141a3a1202980b029d17]⟩,⟨2,0x6ba134557a9f54,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117012f02]⟩,⟨2,0x305670f883837025,0x121001010011,[.raw 2 0x377ddf5 8 0x137020b04012d02]⟩,⟨2,0x5e28075bf490fd2,0x1010110200110,[.raw 2 0x1dd7fd7 15 0x192d012c012919070130020b020306]⟩,⟨2,0x18ab65b9d043824,0x1010110201110,[.raw 2 0x1dd7f57 23 0x19370534192d012c02210c17021416103c110130020b04]⟩,⟨2,0x758a237ff9d2414,0x1000110110200,[.raw 2 0x1fd75ff 33 0x7d364b356433022c052b02290196246e1814130a10640b02931701310209020306]⟩,⟨2,0x46a668c4ccb9efb,0x11001020011,[.raw 2 0x3d7dff5 34 0x1370206b9363232242b012a0a1f141e0a1a02de1802d412141102de101e0f07b619]⟩,⟨2,0x1ab50ef64b0d5118,0x1101001211001,[.raw 2 0x177dd7d 17 0x135020b0209020308192e012c01291907]⟩,⟨2,0x3406f0916dcac90,0x1001002111001,[.raw 2 0x1f7f57d 31 0x135020902030602ac36072c0129012601962502ac24461f3c1d3c1803db13]⟩,⟨2,0x13af77dbb4fe28ea,0x110001001211,[.raw 2 0x35fdf75 21 0x131020304032c032b022a02290226192532187d0f]⟩,⟨2,0x67263ebc27aae1a,0x1001102110001,[.raw 2 0x1f5f5fd 25 0x193719351933012c012a0a1d0a180a1714124b130136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t341.length) := [(0x13729384c159369f8,3,13),(0x2801d4c3adcf658bc,3,29),(0x6064c51979f84c2,3,38),(0x1750c3a299c0fd2,3,41),(0x2fd41af7f78888c2,3,43),(0x2b08e31455211a3e6,11,15),(0x12a4040a3f622114,11,29),(0x174d4aee7a0f3ae22,11,33),(0x749f90463d5ab54,11,43),(0x35702fc0e904e2c1,11,44),(0xf9bf53a1ac7d0f4,13,14),(0x2ea40016353c8d0,13,43),(0x4125b2f717867a2c,14,14),(0xc98fe0b94d7c444,14,43),(0xa3096906c315c28,14,44),(0x145e9d6ea6dfdb812,14,50),(0x2fe1a1bf0b1e2580,15,24),(0x2112ace373626d58,16,16),(0xf409f546fdfcac,16,38),(0x7b254c860c7c466,16,44),(0x4064a98703d484dc,16,46),(0x5f03645c73bb78bc,18,18),(0x3e20b507bd71b064,18,31),(0xbfa908e8634d74e4,18,36),(0x198898f103518d6,18,43),(0x741ecfb962b0f08,18,44),(0xef1c8b3c6ddf0ca0,18,47),(0x75b8a3bf1d7c3a22,18,50),(0x4432216637f7878c,20,22),(0x406d44a09440eb84,22,24),(0xde129e72abc04dbc,22,50),(0x53168ca8bb2faa6c,23,48),(0x23caf02a3f0c6668,24,26),(0x6826beaef65bcc94,24,35),(0x3d25cb452410ca4,24,38),(0xb8f7fb1c33dbff6,24,43),(0x12d57d707e5b0506,24,44),(0x42565f677dd7f398,24,46),(0xbd261ffa19df699a,24,53),(0x1966d8aa04bc3cf14,24,54),(0x711141b67af07c,27,44),(0x55b0e5df49f91da6,27,47),(0x671d4f2a73a39afa,27,48),(0x4c0984f8dfc5821e,27,53),(0x12f492a72ff70665e,27,54),(0x8970d29246bc5750,29,29),(0xb265d14ac42c1ee,29,44),(0x12ff63918b8f4d036,29,47),(0xb34da7c3d9fba16c,29,48),(0xc01a28f7845e8d58,29,49),(0x3c60e99147b2ac0a,29,54),(0xd1e4a494b498dec,31,31),(0xf3f95d969f8d30e,31,43),(0x1b41d28accbb524,31,44),(0x144d8000cdf3e7fb0,31,46),(0x24fa59b086f6b6fc,31,47),(0xa15f86edad21106,31,49),(0x1af21104d5a9fc2,31,53),(0xe4665733ee0951fe,31,54),(0x2a0af87163e63cd0,34,37),(0x2589d802409198c0,36,44),(0x207c32a8ad2f5d8a,37,43),(0x15a71a76a3b83878,42,46),(0x1ad437bc68b4bcb,43,43),(0xb1e653913c4946c,43,50),(0x862516ae0b87af7,43,54),(0x2d4e36b116e0b126,46,46),(0x2ebcb7d44a63dde8,48,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t341 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N341

namespace W113Vega13.C12.N343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x83b66c3cb108839766,0x10120101100,[.raw 2 0x3ddf75f 6 0x12e02013202]⟩,⟨2,0xe77148461a710c9f2c,0x1010110201100,[.raw 2 0x1dd7f5f 35 0x12d0206b93304d830172c0a2b0a2a17290a2604a62304a6226e1e6e13058a0b0b9119]⟩,⟨2,0x4b2be479da41fbb62a,0x1101001012011,[.raw 2 0x177ddf5 8 0x133020c04012e02]⟩,⟨2,0xbf8f533f3d8a5e4e5e,0x1101021010011,[.raw 2 0x177ddf5 6 0x13202012e02]⟩,⟨2,0x112aca4c017f92139b0,0x1102111000,[.raw 2 0x3f5f57f 10 0x12f0201320131012d06]⟩,⟨2,0x18ead452f1184bf148,0x1001102111000,[.raw 2 0x1f5f57f 12 0x12f020c0401320131012e06]⟩,⟨2,0x96f7247f7ce622e44,0x1110110201100,[.raw 2 0x15d7f5f 32 0x12d020b046433643101c83001c82f092c042b08290a1c32192816281003a917]⟩,⟨2,0x11958a7603092e1694,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1320131012d06012f02]⟩,⟨2,0xae62211f3524bf0090,0x1001100111200,[.raw 2 0x1f5f57f 15 0x1934012c0126190701320131012e06]⟩,⟨2,0x3a977f168018c4130a,0x110012000111,[.raw 2 0x35f7fd5 12 0x1320131012e06012f020c04]⟩,⟨2,0x2f6cf3ef85856b6cc0,0x1110110201110,[.raw 2 0x15d7f57 22 0x12902260a210a1f0a1a0a160a13421001a511013002]⟩,⟨2,0x508a84fe7938c0dc3e,0x110011000211,[.raw 2 0x35f5ff5 15 0x1320131012e061934012c01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t343.length) := [(0x403d0dd3caf6d19652c,10,24),(0xbf3a7668d7a0f20bd8,10,29),(0x11d4e3d024862846de4,11,17),(0x172e0b2416a65dfadc8,11,18),(0x3675b68ea3f994ca828,11,19),(0x160007a3725aeb169a8,11,32),(0x17a7dfdb604c9a9800,11,43),(0x1f2d3f2099cb330f5d4,12,24),(0x94a889805d0c8ef840,12,38),(0x917eed1ca33aefba94,12,43),(0xca8bc72c4de85d61c,13,13),(0x20a542c29afafddb020,13,14),(0x159704582b54bc46a24,13,52),(0x3d34c79f027ba50270,14,16),(0xb97ef8a0466bf4ff0,14,43),(0x1514f65ef0fa951202,14,44),(0x71b8cc6efaa79b3608,16,16),(0x9812f94389ee78921c,16,18),(0x750e25e2a4845afb18,16,31),(0x18a04175130515eaa0,16,36),(0x7788f7426838cfcd0,16,42),(0x1640f6daf054e1bf848,16,52),(0x14c440554014c40d84,17,51),(0x1726dfcf301878f55c,18,43),(0x143b92b0b6acc13fea,18,44),(0x2798441fa229e2303a,18,47),(0x161f7291a821dc6588a,18,48),(0x33900e3a2e61dc21ea8,19,51),(0x1c6f73bed17d3a87d6,20,45),(0x1b135244259c1e3d46a,20,52),(0x294b00b76454d4c3f0,21,36),(0xa056d1b9314dc8d7f7c,24,35),(0x1d6be43d423793f340,24,38),(0x20927ab32be56d300c,24,43),(0x16f9c42933ecf88496,24,44),(0x9a52c2a8ac1ca11f3c,24,45),(0x27bc94bc1bc700f93e,24,48),(0x153e1c778e194cdf4,24,49),(0x578ca3e6071d099b78,25,50),(0x305617813ba5f997528,25,51),(0x8126435db37975d300,27,49),(0x8423357e0ddc42730,29,29),(0x69b4757b28390ac948,29,32),(0x2180f519d6615e1ada,29,38),(0xfe1ae0044cf949dce,29,43),(0xd262bd6906b4b71ee,29,44),(0x120d5909b30354065a4,29,45),(0x21439a5db67af01ec0c,29,46),(0x2f29cb3bc6f19985fa,29,49),(0x1d5cc43c715bbd45614,30,36),(0xa22db3219038433376,30,51),(0x1030ab80ba22193e14,31,43),(0x145b0bf139c0844faac,31,49),(0x2344e3644c01a0247b4,32,36),(0x34c0c7db00aba1bea1a,32,51),(0x8e003a852dcf75cc36,35,50),(0x109ed371cb48e9c2d2,36,41),(0x6612f11e3647b67b22,36,42),(0x252a958568d7e7ada6,36,43),(0xfb3656337cccf815b,37,41),(0x8b4551ba62694d686f,37,44),(0x62a35a69d80e987142d,37,48),(0x57a0977c01d0cb53,38,38),(0x2b5ffbcd4d2c62bec,38,51),(0x20f66d92cec93fa99e,41,52),(0x76dabe3d6d0c0360,42,44),(0x4b9f1d6b90b84b1a15,42,48),(0x169569b53b9af3d81,43,43),(0x2032ac419deee2539,43,44),(0x131188c6e8a9a8894a,43,51),(0x22da4514032ec5248e,43,52),(0x56c94b379db253e5e,44,44),(0x177df0eb22a4ff9e5b,44,48),(0x17f40be36db7e1352d,44,50),(0x3e689fa4a02de9429d,44,52),(0xe08a3606f5facfd03,45,45),(0x413dd12a606e5483601,46,46),(0x7af6c42017854d61f72,47,52),(0x2974e5510f6da9beb8b,48,50),(0x86b178797b5044af6b,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N343

namespace W113Vega13.C12.N345
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t345
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t345.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1ac0b7a02722ae09148,0x10120101100,[.raw 2 0x3ddf75f 6 0x12e02013202]⟩,⟨2,0x345b02dfd145f635ffa,0x1010110201100,[.raw 2 0x1dd7f5f 35 0x12d0206b93304d830172c0a2b0a2a17290a2604a62304a6226e1e6e13058a0b0b9119]⟩,⟨2,0x54b67da0714fb1f302,0x110010201110,[.raw 2 0x35f7f57 17 0x1340222020306192f012b012a320c1909]⟩,⟨2,0x4e2e12094930602e92,0x1110010201110,[.raw 2 0x15f7f57 17 0x1340222020c020308192f012b012a1907]⟩,⟨2,0xfa96c7c75ac376e3a2,0x1110010001211,[.raw 2 0x15f7f75 15 0x13502192f012c012b012a0126190b]⟩,⟨2,0x10a8d4f4996d4ec617e,0x1102111000,[.raw 2 0x3f5f57f 31 0x12f0201af35323401af31192d012b062602de2446190a12500e320c039017]⟩,⟨2,0x23b85722a4acb7babc2,0x1001102111000,[.raw 2 0x1f5f57f 25 0x12f020c04643501c8346430092b042a281f321e320e03a911]⟩,⟨2,0x14236270100487f1144,0x1110012000111,[.raw 2 0x15f7fd5 31 0x1af35323401af31192d012b062602de2446190a12500e320c039017012f02]⟩,⟨2,0xc1a9c5b7cce51a5e28,0x1001101210001,[.raw 2 0x1f5ddfd 17 0x192f012b012a320c190901340222020306]⟩,⟨2,0x130c03532234053a6bc,0x110012000111,[.raw 2 0x35f7fd5 25 0x643501c8346430092b042a281f321e320e03a911012f020c04]⟩,⟨2,0x1d058eb853e045ae1ea,0x1101021010011,[.raw 2 0x177ddf5 6 0x13202012e02]⟩,⟨2,0xaaa841db1c72d2d62a,0x1101001012011,[.raw 2 0x177ddf5 8 0x133020c04012e02]⟩,⟨2,0x53727b7142aef45904,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013102]⟩,⟨2,0xb30aa28b81903c7622,0x110112001110,[.raw 2 0x35d7f57 23 0xa34052f041f021d021802100a0c0a030f110130020c04]⟩,⟨2,0x2db1f304590fcd87de,0x1110110001112,[.raw 2 0x15d7f57 19 0xa350a24011d011b0118011401120a0f013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t345.length) := [(0xd9aceb51ec0d11b3fb4,11,16),(0x16d52240292276eeed4,11,18),(0x7da4a0ca51cf37406b0,11,32),(0x15b76fd3acad6e85ec,11,43),(0x2f7724ffa15fe0a3032,11,44),(0x521c2ebbd7cf0c0fd3c,12,24),(0x1e1a996eceba303a80,12,38),(0x32eec3f7f35ca007260,13,14),(0x5771d42e4d0c067ee48,13,24),(0x63184356153d328fcca,13,51),(0x98c7b2057fc307be75a,13,53),(0x23130115c5a485cf1c,14,43),(0x291ada253daff38470,14,44),(0x6f9270a2196226b0688,14,52),(0x179da444bd0338fa8ac,15,51),(0x108cecf01b6d538c54,16,16),(0x1a7b33011d2b3a9e9c,16,44),(0xd5a21d4ddef811be66,16,51),(0x4e1bd9589c0812fce2,17,51),(0x2cb50cbbe76ae941218,18,18),(0x91b562b412f1c78ac94,18,34),(0x7e1a515f561ba32b8,18,43),(0x176e298f5d475b6e94,18,44),(0x80d4cc09d575722984a,19,51),(0xf9072f7b64cc8eb3b8,20,20),(0x15d91f3480468bf47d8,21,29),(0x4f91bf34abdf1967fd8,22,24),(0x36a0507f6e7b8d7e5d6,22,53),(0x53f301a70bfe85b9918,24,32),(0x7fcb4b434ee72eb2cbc,24,35),(0x314c404cdac845b836,24,38),(0x5da40920d7c888e278,24,43),(0x40da474484ecbafd2a,24,44),(0x52317e1f6da58d5f70,24,45),(0x32a78581e31a63b4d10,24,49),(0x27c231e1698d7f55ba4,25,50),(0x868e13da379a75dc88,27,29),(0xfb95a7ac9d14c906c,27,43),(0x52dcd8bbcb19da7d504,27,52),(0x124a73d2b2b16d2c154,28,29),(0x56e062cacf1afbb6748,28,52),(0x903435a6d5585727a8,29,29),(0x180549c77a8189c980c,29,31),(0x23cc1354d38a43b216c,29,32),(0x34715b8127fc2a6c5e,29,38),(0x4d4305bc27e4f576c6,29,43),(0x91c4d8b34f76d825dec,29,46),(0x22b529fa3fc47a62ba4,29,48),(0x3f045d7d369e2ae5624,29,49),(0x718ee42be859cd0eb8,30,53),(0x2328a6cdefc9343dfb0,31,46),(0x61b6d6a4dabdbdc15a4,31,53),(0x618aa58fe0ff5120ff0,32,36),(0x6adb7ace5bf912212f4,32,51),(0x86cb3b8041e04feb26,34,42),(0x324b3f8ca22e220df2,36,38),(0xdfa37482b2101e9032,36,43),(0x10c9f847a6f39bc6b92,36,44),(0x7d1d25a9e5fa7f86ff,37,43),(0xaa34dfdbd279ab4d7,37,44),(0x8a60c717f00779f623,38,52),(0x8871a5245e843605f5,38,53),(0x13b150671cc70705d0e,39,53),(0x1729f7434f61b9c0b,41,42),(0x2cfb698336deb4c06a,41,50),(0x4e302a7947946a664,41,51),(0x6e19a7ca3126b1d50,42,44),(0x2db868c5c8cc43127e,42,48),(0x66eb9d5941f5a292ea,43,52),(0x13b35471deb28addf9c,43,53),(0x390151d15f4f6ab69,44,44),(0xbb0747f87ab8c951fe,44,50),(0x3a9367e66932649472,44,52),(0xf9fd6b4e799e12896f8,46,46),(0x1c4dc98b1aae483107de,48,50),(0x1bb48f9e1b91cb7acdf,51,51),(0x3e47dcfa5d63995bf5b,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t345 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N345

namespace W113Vega13.C12.N347
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t347
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t347.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x6e75d034ba9d73d7f5f78,0x10110102100,[.raw 2 0x3dd77df 8 0x12e020133020c04]⟩,⟨2,0x2bc11ac436772ac8c5ab4,0x1010110201100,[.raw 2 0x1dd7f5f 35 0x12d0206b93304d830172c0a2b0a2a17290a2604a62304a6226e1e6e13058a0b0b9119]⟩,⟨2,0x6832eb3a7890a9366ece0,0x101201010001,[.raw 2 0x377ddfd 29 0x1360219331931192f552d012c012b322404210e19181418100a0d7819]⟩,⟨2,0x378e46a4d32546e335dd0,0x101101010002,[.raw 2 0x375ddff 27 0x136024b33503101962d032b02212019021722162010020f01a015]⟩,⟨2,0x674f21b87de55e48e91c,0x1101101010002,[.raw 2 0x175ddff 23 0x136020c0414331431282e012b021e08190a1608102d11]⟩,⟨2,0x10aac190a475973fd32a4,0x201101010001,[.raw 2 0x3f5ddfd 14 0x1360201340133012d0222020c0a]⟩,⟨2,0x77953d6b801558942a48,0x210110100100,[.raw 2 0x3dd77df 14 0x1360134012d0222080133020c04]⟩,⟨2,0x160b99742869108089a48,0x1210110100100,[.raw 2 0x1dd77df 14 0x1360134012d0222020c0a013302]⟩,⟨2,0x71089be0719f1ecf0cc84,0x101201010011,[.raw 2 0x377ddf5 28 0x293360196330b2c06290a1f3c1d0a1832170a13321003c215012d02]⟩,⟨2,0xa76c97605b544cc62c8c,0x1101021010011,[.raw 2 0x177ddf5 6 0x13202012e02]⟩,⟨2,0x9a27bda276c165ca95648,0x1101001011012,[.raw 2 0x177dd77 13 0x133020c04192e012b012a1907]⟩,⟨2,0x73465bdb8eee8934afd08,0x1102110000,[.raw 2 0x3f5f5ff 31 0x135021e3437331e313c2d012b021f021a0a1702120a100a0e020d3c0c3c1b]⟩,⟨2,0xe65b836e8ef4ff5d203a4,0x1001102111000,[.raw 2 0x1f5f57f 24 0x12f020c0401c834092b042a01c823501f0a1e320e03a90f]⟩,⟨2,0xcde7ec69095413b6804c,0x1110110201100,[.raw 2 0x15d7f5f 32 0x12d020b046433643101c83001c82f092c042b08290a1c32192816281003a917]⟩,⟨2,0x6f0a522d12a7fc27d724,0x1000101210001,[.raw 2 0x1fdddfd 18 0x1300224020c0601340133012d022202090a]⟩,⟨2,0x12d931367d5bdb30e6a4,0x201001011011,[.raw 2 0x3f7dd75 14 0x1330201360134012d0222020c0a]⟩,⟨2,0x728402d6e8df1511b0e14,0x110010201110,[.raw 2 0x35f7f57 38 0x1340133012d02220801c8354b31192d012c082b042a0a1d28170a151e14321203900c02c519]⟩,⟨2,0x3f3f8e5c41ac7294b7d78,0x1010010101112,[.raw 2 0x1df7757 27 0x4b33503101962d032b02212019021722162010020f01a015013602]⟩,⟨2,0x8ce390676a0fa6610dcc,0x1010112100100,[.raw 2 0x1dd77df 34 0x1af35323401963102c52d012b012a052601fa2432190a17320e640c02c519013302]⟩,⟨2,0x2740cf9bbf61d43e7c234,0x110012001111,[.raw 2 0x35f7f55 27 0x37341e330531192d012b0c1f02170c160a12020f3c150135020c04]⟩,⟨2,0x22049d291d625f04a24c,0x1110110200,[.raw 2 0x3f575ff 41 0x3db3503f4341930022c152b0229012607e8220a1e0a1c01d21b03ae18089a1901330131012d020c08]⟩,⟨2,0xa922ea5840cf101395a0,0x1110111200,[.raw 2 0x3f5757f 37 0x4b34019133233001912e032c032b03294622101e201c1e1b021a01a41802cf1b0131020c04]⟩,⟨2,0xc4211dfb68643d5ed66c,0x10102101100,[.raw 2 0x3ddf75f 10 0x131012f012d06013202]⟩,⟨2,0x940baaf6121086874e2c,0x110111200,[.raw 2 0x3fd757f 33 0x19354b34323319304b2e012c042b322428180a170a121e107d190131020c020906]⟩,⟨2,0x2d06f1b167496a576dddc,0x1000110111200,[.raw 2 0x1fd757f 31 0x4b341933192f4b2d012c042b32240a19281814121410320c7d190131020904]⟩,⟨2,0x38aa8023e931f1b0d1ddc,0x1001001210011,[.raw 2 0x1f7ddf5 35 0x193332316430642f032c022b32231e1d321914160a131e1003c20c01fa1b012e020b04]⟩,⟨2,0x2dfddd2da3bfd5d3684f0,0x110112001110,[.raw 2 0x35d7f57 23 0x536233423330a2d01263c240a1f0c143c110130020c04]⟩,⟨2,0xef2a7ad7002ab1285490,0x1110010021111,[.raw 2 0x15f7f55 28 0x1af3301af2d032c072b0a210a1a2810280f280e280d01c815013502]⟩,⟨2,0x3e0b3bc5551a3eb89f154,0x1001001210001,[.raw 2 0x1f7ddfd 33 0x130020c0419345033322e012b1e2701a022201e0a1d161b0a1834100c0f01f019]⟩,⟨2,0xef2a7ad7002ab1285490,0x110110100200,[.raw 2 0x35d77ff 35 0x1360134012d0222087d337d2f642d062c052b01260a210a170a16320e02ac0c019617]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t347.length) := [(0xd460eb650f8ee793df8dc,3,38),(0x454331c51ac1028694a00,10,38),(0x1ca7b20528d90c03069c8,13,13),(0xf15bd11ed2133924b91b0,13,14),(0x9a60769dccacf113c63a8,13,22),(0x18f3b6c8a1817b2522200,13,26),(0xd8973d1a7fb861e50d10,13,38),(0x105f4e2b7c086a5348c8,13,43),(0x37c22a9f550e85808e850,14,20),(0xc2de8b021bed61a566320,14,22),(0xa73f8e91706f23849cc0,14,43),(0x1510cb340a6d26334876,14,44),(0x6d975a94c04ba980d5b90,15,15),(0xbdd15344e6c74d56d4908,15,16),(0xcea917796ac3161a644d0,16,16),(0xd160146d9a02edd8f3f4,16,44),(0xe33d9d758d2a98a23e9c8,18,18),(0x11b15c40cba8264bb7e86,18,43),(0x4218506a52ffdfbfaf94,18,44),(0xfb60b37f45a6e1819338,19,44),(0xc7b8f6d2ddb03e1150,20,43),(0x8502adea79c3961ad0828,20,48),(0x5942a0350a3b62346753c,20,53),(0x158be86aef414bd3347da0,21,24),(0x129029482b40c4fabd2434,21,54),(0x840d1abb6331dca74936,22,44),(0x400746d93e1ab5bc63768,24,25),(0x7335cee98315266b4b358,24,32),(0x13febfcf5f87eaba6c89e,24,43),(0x20df2fb8f2a43701467a,26,44),(0x191651b18a12f6e65018cc,26,48),(0x208f6376f9f6ff3a0d372,27,43),(0x1c9df019499f1e5b1bab04,27,49),(0x2ea919c4d925003cc9d77c,27,52),(0x7210b7c4404698f0ad8e,28,44),(0x332e881044fa70aee7bf0,29,29),(0x9d960386958ad4f331168,29,31),(0x6bb52842ae8a82c39e60,31,43),(0x12cb5ee55df3d79772a960,31,52),(0x1439e5dd4efb9e3d76956c,32,54),(0x11e55f30a15388258466a,33,43),(0x55802af86bbb58191624c,33,52),(0x50b62e74a569548f02e8,34,42),(0xfbdb2c68ecf01e241158,35,44),(0x15ed2f663c4277e935fc,38,38),(0x3660f14c73514530989e,38,43),(0x35bf61ba7f9db5295635,38,44),(0x36bba9598386639803b7e,38,46),(0x2823b5e8dceb24a3b35ae,38,47),(0x13ebf5967683ae031a874,38,51),(0xa91290ed91bfc1bd6c24,38,52),(0xa98767513f7155a09c,41,44),(0x588c3bafbe3d36181dd70,41,48),(0x87812902984bc59ea2ae,41,52),(0x291bff005ba50c831f7f0,41,54),(0x29a2b03d74530e7a4135,42,44),(0x3539837226214e2b9c0c,42,46),(0x12a889c860a44c8b959a4,42,52),(0x696e0928fc85fc03ed784,42,53),(0x5cb1f911766d2cafd64b,43,51),(0x2773475650f678cef8af9,44,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t347 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N347

namespace W113Vega13.C12.N349
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t349.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3e7890cacb454ac202,0x10120101100,[.raw 2 0x3ddf75f 6 0x12e02013202]⟩,⟨2,0x2c897cf0277567268,0x101101210001,[.raw 2 0x375ddfd 32 0x3db3532337d30152b092a022602de22461e781b01be1206d20b07b617013602]⟩,⟨2,0xb2ce7bd7928a32e69a,0x1010110201100,[.raw 2 0x1dd7f5f 35 0x12d0206b93304d830172c0a2b0a2a17290a2604a62304a6226e1e6e13058a0b0b9119]⟩,⟨2,0x7727d81724e546a3b4,0x1101021010011,[.raw 2 0x177ddf5 6 0x13202012e02]⟩,⟨2,0x7ac937540c22ebc24e,0x1102111000,[.raw 2 0x3f5f57f 25 0x12f0219341e31012b021f02190a170a10020f0c0e3c0c3c15]⟩,⟨2,0x403f532848f5e828c4,0x1001102111000,[.raw 2 0x1f5f57f 24 0x12f020c0401c834092b042a01c823501f0a1e320e03a90f]⟩,⟨2,0x11d6f137544053bb96,0x1110210001111,[.raw 2 0x15f7f55 8 0x137022404013502]⟩,⟨2,0x51a004e4fbde52e382,0x110012000111,[.raw 2 0x35f7fd5 24 0x1c834092b042a01c823501f0a1e320e03a90f012f020c04]⟩,⟨2,0x1278bc2704bd91d0ae,0x1110012000111,[.raw 2 0x15f7fd5 25 0x19341e31012b021f02190a170a10020f0c0e3c0c3c15012f02]⟩,⟨2,0x2312c434295308ccbc,0x110010201110,[.raw 2 0x35f7f57 40 0x13601340133012e0222020b020d7d354b30642d042c052b042a281d28170a15321203900c02c517]⟩,⟨2,0x35bae106e5bc104738,0x1001101210001,[.raw 2 0x1f5ddfd 40 0x7d354b30642d042c052b042a281d28170a15321203900c02c517013601340133012e0222020b020d]⟩,⟨2,0x113a940c8806369406,0x1110110201110,[.raw 2 0x15d7f57 22 0x12902260a210a1f0a1a0a160a13421001a511013002]⟩,⟨2,0x54b18afc0174ca6036,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t349.length) := [(0x29a202edfcf50a12dc8,11,15),(0x3dc51b0caad9f68890,11,16),(0xb94b7c51f61535382c,11,17),(0x832c26adf4b36ac1e8,11,44),(0x1d4b46e5468335ce98,12,23),(0x331b8e0d1a98e3b5ba,12,38),(0x33c8dc59d702ca962e,12,43),(0xf052aee85f2c9dd8a,12,44),(0x1885a48247d9eedac8,13,13),(0x4dc752997109a2c38c,13,14),(0x40644d06ef4431d428,13,24),(0x1a170a35d98c08f40,13,43),(0x10396060f67a4ccccfa,13,55),(0x49478121a7f6e3b670,14,14),(0x11f8e48a1d701b7676,14,43),(0x1fe388bd4ffeff57c,14,44),(0x270185b032ec11b361c,14,52),(0x1a8d66aa7348ffa3b0,15,51),(0x3e26878adbbc0c402c,16,16),(0x402b26af5078dd002c,16,18),(0xf2c588fc491d993c8,17,24),(0x12ebd4d4e5b7511d4b6,17,51),(0x4eea2aac555bccd31c,18,18),(0xad3a4d4cccfea2fe4,18,43),(0x35ddd067915a719bc,18,44),(0xc5c17567c73e3c0c2a,18,53),(0xfb86c6da2235e59216,19,51),(0x2343a0c381d811b85c,20,20),(0x19b6de6ae8065d3ce,20,43),(0x38288e70a8e53e5448,20,55),(0x58416c046c6bb26ab0,22,24),(0x9e2560202fe3befbc,22,36),(0x2fb8916878c2e1a5e,23,43),(0x3920a4f9d844a236238,24,35),(0x218cdb0b02dbb23140,24,38),(0x1818dbadeda97d5390,24,43),(0x1301e3345e2e153fde,24,44),(0x16489d2c8174f1235ae,24,48),(0xeb56b9b5ac455f6c2c,24,49),(0x27b3338799be9323b6e,24,54),(0xa644135a8da54d5586,26,51),(0x1648c5282846dddc30,27,52),(0x47871a2e296959799c,28,36),(0x1fa11339a32d8c98c,29,29),(0x4c83d340f8d43a3458,29,32),(0x1681893ff3d3627488,29,38),(0x144a5ffd0aa5c1df42,29,43),(0x12726c1fd89ae81146,29,44),(0xf60ddba59ca0a1a92e,29,45),(0x297e297e8c9b3642cc2,29,46),(0x64211007103411ec58,29,47),(0x271bfe923cb3aff172,29,49),(0x43e38d3d7f13d1bb52,29,52),(0x9ec75e54f77a7ffa18,30,51),(0x7e548daa02c9359c2,31,43),(0x9d10ba66e5394f377c,31,46),(0x909ec8d7cd99a7efc2,31,49),(0x28aa8604d9b8ec290e,31,55),(0x185ac54d6893a19a4fc,32,36),(0xd7756729f6c7db686a,32,51),(0x31ba80d7dd32e59508,34,42),(0x2ddb96918dd6beba8c,36,43),(0x53ac0518f1fddfef1e,36,44),(0xfa332ad90ac6589e6,37,43),(0x3c60aad2dd78fe1e5e,41,51),(0x891be607e1c76e10,42,42),(0x110d60590eb171441,42,44),(0xa78bf88ab326c4fb9,42,50),(0x2a204d29d5c60d572a,42,53),(0xf679d101be8668aa0,43,50),(0x177941072c4ca56cdd,43,55),(0x2bd0e12921049b9f,44,44),(0xa68cf1d962feee939,44,50),(0xa555529f402254fc,44,55),(0x2229b3a71bfdc5aa732,45,45),(0x371d0830b251eb140ce,46,46),(0x29a87b76ebff3afbb9b,48,50),(0x1b1760736a7dd97eb4,53,53),(0x1339b69340b2d42d7b8,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t349 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N349

namespace W113Vega13.C12.N350
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t350
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t350.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x59e12b7760d2fdf0,0x101101210001,[.raw 2 0x375ddfd 32 0x3db3532337d30152b092a022602de22461e781b01be1206d20b07b617013602]⟩,⟨2,0xc4a9e6b7dcdbc178,0x1010110201100,[.raw 2 0x1dd7f5f 35 0x12d0206b93304d830172c0a2b0a2a17290a2604a62304a6226e1e6e13058a0b0b9119]⟩,⟨2,0x243fbf6c34819228,0x1102111000,[.raw 2 0x3f5f57f 35 0x12f0202933702933601af34022c122b6e1f6e125a10140f02b60e140d02de0c05d519]⟩,⟨2,0x48225b81464f32f0,0x1001102111000,[.raw 2 0x1f5f57f 24 0x12f020c0401c834092b042a01c823501f0a1e320e03a90f]⟩,⟨2,0x1b190bc5b06b9e40,0x1101021010011,[.raw 2 0x177ddf5 6 0x13202012e02]⟩,⟨2,0xc1787c19d474668,0x110012000111,[.raw 2 0x35f7fd5 24 0x1c834092b042a01c823501f0a1e320e03a90f012f020c04]⟩,⟨2,0x7808413adf9595f8,0x1110012000111,[.raw 2 0x15f7fd5 35 0x2933702933601af34022c122b6e1f6e125a10140f02b60e140d02de0c05d519012f02]⟩,⟨2,0x2f467bed465cf588,0x1001101210001,[.raw 2 0x1f5ddfd 40 0x1fa370b2b012a0a1d0a170a15641464120a115a0e320c02ac17013601340133012e0222020b020d]⟩,⟨2,0x8ca0b9dff94ef00,0x1010010201110,[.raw 2 0x1df7f57 32 0x1360203db3532337d30152b092a022602de22461e781b01be1206d20b07b617]⟩,⟨2,0x6a262fcf87b22610,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t350.length) := [(0x1258d8119d083fc60,11,14),(0x4ac1b28aa2a2c0b0,11,15),(0x1b770442619391a0,11,17),(0x1e5b61a0931b9c390,11,18),(0x24733740805805130,11,31),(0x22da7f617b425c08,11,38),(0x347346df33528978,11,43),(0xbd46b6e501109db0,12,23),(0x290fa02c598f749d0,12,24),(0x19ee1adcf1ed28f8,12,41),(0x3a358338a62aed16,12,43),(0xeb1a1b4f0d6031f0,13,20),(0x40f25879d4d399b8,13,24),(0x1b03a335c1db2bea,13,43),(0xa527bb3b9c141378,13,46),(0x17d9aeb179b6d9a40,14,14),(0x6a0594b3fdfe0b40,14,37),(0x2dfe0ccb47f3c0,14,38),(0xcaf31c495ad0060,14,43),(0xfed07bac15d879a0,14,46),(0x18d5637d8020216f0,14,52),(0x3e4cb327fc1ad800,15,16),(0xe8a94fbaaa245c38,15,51),(0x114cba96d67e8620,16,16),(0x77da104aa134280,16,38),(0x11da76a513648ff0,16,44),(0x23661972bea06328,16,49),(0x2e46a15bba713aa0,17,29),(0xc2ef7c5a4d22e620,17,36),(0x30a6d84e635cf150,18,18),(0x6ce420a74c53dbc,18,43),(0x5e95613440d8dc8,18,44),(0x58a7415a073cd050,18,50),(0x1837b507e13a24f2c,18,55),(0x1481ca159e45b5f0,20,20),(0x15421bfa421b83714,20,51),(0x623404cdc614efcc,20,55),(0x96435ceb26ad31d8,22,24),(0x7b0b354a773d810,22,29),(0x483b569c74306084,22,51),(0x45685efd551f018,23,29),(0xb936075b0fd55870,23,51),(0xdf4268c62a5f70,24,29),(0xa675782f8a318000,24,34),(0x52000240d4d6af8f8,24,35),(0x1ce207a16c433870,24,38),(0x151d0e39db220c7c,24,43),(0x195ccba99be96b24,24,44),(0x6898c62340b85bc,24,48),(0xf80f0d1668abdfe0,24,49),(0x690bacfa9360a748,24,54),(0x20521d6cecd441c04,27,55),(0xfb16d7312d95220,28,29),(0xb3b2f74c6b1e4b80,28,51),(0x7b0b354a773d810,29,31),(0x58bd9354e5b48a28,29,32),(0xded02b50883385c,29,38),(0x3745093eefd984c,29,42),(0x8bbf0929d9a3b18,29,43),(0xfb8ea2ee20da160,29,44),(0x47fa68fedf4f3b280,29,46),(0x1098ca6c715f5252,31,43),(0x6193373a7b4c21b0,32,51),(0xcc6df305242d2f4c,33,51),(0x5a69de80f6aeb680,34,42),(0xf896089321989a8,36,38),(0x7f06492caea664a,36,43),(0x41ff72551f9ba398,36,44),(0x72a43f0b8b2d1b4a8,36,49),(0xf0ac59769661bf3,37,43),(0x11a8ad75302e1fa50,37,55),(0x7a909c94cee1f,38,43),(0x14ff32e0d40241c,38,51),(0x1c31e3033792679a,41,51),(0x30c1ad277fd28264,42,51),(0x2df63ab7cd94ba,43,43),(0x40d3b327bae502ed8,45,45),(0x7bbf53bc79f3f392c,45,46),(0x2ecc0d0da2fd40898,46,46),(0x53f9c6baf1ddb4ac,50,53),(0x2e5eb607117281b0,50,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t350 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N350

namespace W113Vega13.C12.N351
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t351.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1ccaf54bdac,0x1020110101100,[.raw 2 0x1fd775f 21 0x12d0214321430012c081d021c120d280b28032d11]⟩,⟨2,0xaf3afa6010,0x1110110201110,[.raw 2 0x15d7f57 22 0x22901260a210a1f0a1a0a160a11421001a511013002]⟩,⟨2,0x2c08092c5a0,0x1001100111200,[.raw 2 0x1f5f57f 23 0x6432042c012b28180a1428120a11280d7d110131020704]⟩,⟨2,0x4262abbce6c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f020c040131020704]⟩,⟨2,0x57208a5e18,0x1121001010011,[.raw 2 0x177ddf5 21 0x5032032c0221021602131e120211420d5511012e02]⟩,⟨2,0x35adfc486b8,0x121001010011,[.raw 2 0x377ddf5 21 0x14321430012c081d021c120d280b28032d11012d02]⟩,⟨2,0x2a66eea8e38,0x110110201110,[.raw 2 0x35d7f57 10 0x127020b040130020c04]⟩,⟨2,0x157dd8cea98,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020130020c020b06]⟩,⟨2,0x5626a4ba38,0x1101001210001,[.raw 2 0x177ddfd 10 0x130020c020b06012702]⟩,⟨2,0x1634d152078,0x110011000211,[.raw 2 0x35f5ff5 23 0x1310207046432042c012b28180a1428120a11280d7d11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t351.length) := [(0x36792c8874b8,3,12),(0x1f11c5d8a4fa,3,13),(0x156107ae0ee8,3,15),(0x20b95584f290,3,16),(0x36263eb7990,3,17),(0xbf176d59f12,3,18),(0x4350943efd,3,44),(0x3893c01f568,7,13),(0x3600d12ef74,7,14),(0xcfe824baa9a,7,27),(0x16b89c84818e,9,13),(0x1b3c7cf4a5f,9,44),(0xf403a003dac,11,14),(0x9eb94cefbd8,11,16),(0x13b3e561d300,11,17),(0x91f046594ca,11,18),(0x151ee6f33486,11,24),(0x3fc3c1d54f70,11,29),(0x167e0ffa778,11,31),(0x5ff54319b728,11,36),(0x257c60b7780,11,43),(0x173a1ae12f6,11,44),(0x125d0589613c,12,18),(0x1d9a41c0b004,12,24),(0xae4114bc30,13,13),(0x7833eaa9c54,13,24),(0x8eb45d44778,13,29),(0x17fa8c59918,13,31),(0x22a7d63810,13,43),(0x11c3daa806,13,44),(0x22b4d97e02,14,44),(0x489d42fc3c8,16,16),(0xbbe9338010,16,34),(0xd91d07ac0,16,43),(0xc1709b5d5c,16,46),(0x83cd8256a08,16,50),(0x134354cbd22,18,24),(0x5745383491,18,43),(0x4f5fc0641,18,44),(0xa62ae058e29,18,47),(0x863409a6798,18,48),(0x69394cd21ec,18,50),(0x151d70b7f64,20,34),(0x11b652dc22,20,44),(0xa8eb85bfb2,20,47),(0x6a8d7bb22be,20,48),(0x9034e1a617,20,50),(0x2467946808,23,43),(0x1bc205a6896,23,50),(0x1941516f3fa,24,24),(0x1fa85fb9dda,24,34),(0x1d56f1997900,24,35),(0xc40355c9ce,24,43),(0x9189273221,24,44),(0x12706468c743,24,47),(0x7412170bcf,24,48),(0x160a145ed362,24,50),(0x1ca77ff7d2,27,44),(0x20b833a2844,27,48),(0x6d75e9e194,29,43),(0xdd9b6eacd6,29,44),(0xb5ffdb45d9e,29,46),(0xc61b5ccc43c,29,47),(0x13d3ffffda07,29,50),(0x41706745088,31,36),(0x7f0aadf250,31,43),(0x6c4b47458a9,31,46),(0xab6d906ed08,31,47),(0x907442c424c,31,49),(0x73effd31734,31,50),(0xb476bcc118c,36,46),(0x14274034b0b8,36,49),(0x1c702ee3cd2,36,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t351 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N351

namespace W113Vega13.C12
open QuadraticCertificate FlatCases
theorem solve351 : AffineWireTree.Solves t351 goal := N351.conclusion
theorem solve350 : AffineWireTree.Solves t350 goal := N350.conclusion
theorem solve349 : AffineWireTree.Solves t349 goal := N349.conclusion
theorem solve348 : AffineWireTree.Solves t348 goal := AffineWireTree.combine t348 l348 goal solve349 solve350
theorem solve347 : AffineWireTree.Solves t347 goal := N347.conclusion
theorem solve346 : AffineWireTree.Solves t346 goal := AffineWireTree.combine t346 l346 goal solve347 solve348
theorem solve345 : AffineWireTree.Solves t345 goal := N345.conclusion
theorem solve344 : AffineWireTree.Solves t344 goal := AffineWireTree.combine t344 l344 goal solve345 solve346
theorem solve343 : AffineWireTree.Solves t343 goal := N343.conclusion
theorem solve342 : AffineWireTree.Solves t342 goal := AffineWireTree.combine t342 l342 goal solve343 solve344
theorem solve341 : AffineWireTree.Solves t341 goal := N341.conclusion
theorem solve340 : AffineWireTree.Solves t340 goal := N340.conclusion
theorem solve339 : AffineWireTree.Solves t339 goal := AffineWireTree.combine t339 l339 goal solve340 solve341
theorem solve338 : AffineWireTree.Solves t338 goal := N338.conclusion
theorem solve337 : AffineWireTree.Solves t337 goal := N337.conclusion
theorem solve336 : AffineWireTree.Solves t336 goal := AffineWireTree.combine t336 l336 goal solve337 solve338
theorem solve335 : AffineWireTree.Solves t335 goal := AffineWireTree.combine t335 l335 goal solve336 solve339
theorem solve334 : AffineWireTree.Solves t334 goal := N334.conclusion
theorem solve333 : AffineWireTree.Solves t333 goal := AffineWireTree.combine t333 l333 goal solve334 solve335
theorem solve332 : AffineWireTree.Solves t332 goal := N332.conclusion
theorem solve331 : AffineWireTree.Solves t331 goal := AffineWireTree.combine t331 l331 goal solve332 solve333
theorem solve330 : AffineWireTree.Solves t330 goal := AffineWireTree.combine t330 l330 goal solve331 solve342
theorem solve329 : AffineWireTree.Solves t329 goal := AffineWireTree.combine t329 l329 goal solve330 solve351
theorem solve328 : AffineWireTree.Solves t328 goal := N328.conclusion
theorem solve327 : AffineWireTree.Solves t327 goal := N327.conclusion
theorem solve326 : AffineWireTree.Solves t326 goal := N326.conclusion
theorem solve325 : AffineWireTree.Solves t325 goal := AffineWireTree.combine t325 l325 goal solve326 solve327
theorem solve324 : AffineWireTree.Solves t324 goal := AffineWireTree.combine t324 l324 goal solve325 solve328
theorem solve323 : AffineWireTree.Solves t323 goal := N323.conclusion
theorem solve322 : AffineWireTree.Solves t322 goal := AffineWireTree.combine t322 l322 goal solve323 solve324
theorem solve321 : AffineWireTree.Solves t321 goal := AffineWireTree.combine t321 l321 goal solve322 solve329
theorem solve320 : AffineWireTree.Solves t320 goal := N320.conclusion
theorem solve319 : AffineWireTree.Solves t319 goal := N319.conclusion
theorem solve318 : AffineWireTree.Solves t318 goal := AffineWireTree.combine t318 l318 goal solve319 solve320
theorem solve317 : AffineWireTree.Solves t317 goal := N317.conclusion
theorem solve316 : AffineWireTree.Solves t316 goal := N316.conclusion
theorem solve315 : AffineWireTree.Solves t315 goal := AffineWireTree.combine t315 l315 goal solve316 solve317
theorem solve314 : AffineWireTree.Solves t314 goal := AffineWireTree.combine t314 l314 goal solve315 solve318
theorem solve313 : AffineWireTree.Solves t313 goal := N313.conclusion
theorem solve312 : AffineWireTree.Solves t312 goal := AffineWireTree.combine t312 l312 goal solve313 solve314
theorem solve311 : AffineWireTree.Solves t311 goal := N311.conclusion
theorem solve310 : AffineWireTree.Solves t310 goal := AffineWireTree.combine t310 l310 goal solve311 solve312
theorem solve309 : AffineWireTree.Solves t309 goal := N309.conclusion
theorem solve308 : AffineWireTree.Solves t308 goal := AffineWireTree.combine t308 l308 goal solve309 solve310
theorem solve307 : AffineWireTree.Solves t307 goal := N307.conclusion
theorem solve306 : AffineWireTree.Solves t306 goal := N306.conclusion
theorem solve305 : AffineWireTree.Solves t305 goal := N305.conclusion
theorem solve304 : AffineWireTree.Solves t304 goal := N304.conclusion
theorem solve303 : AffineWireTree.Solves t303 goal := AffineWireTree.combine t303 l303 goal solve304 solve305
theorem solve302 : AffineWireTree.Solves t302 goal := AffineWireTree.combine t302 l302 goal solve303 solve306
theorem solve301 : AffineWireTree.Solves t301 goal := AffineWireTree.combine t301 l301 goal solve302 solve307
theorem solve300 : AffineWireTree.Solves t300 goal := AffineWireTree.combine t300 l300 goal solve301 solve308
theorem solve299 : AffineWireTree.Solves t299 goal := N299.conclusion
theorem solve298 : AffineWireTree.Solves t298 goal := AffineWireTree.combine t298 l298 goal solve299 solve300
theorem solve297 : AffineWireTree.Solves t297 goal := AffineWireTree.combine t297 l297 goal solve298 solve321
theorem solve296 : AffineWireTree.Solves t296 goal := N296.conclusion
theorem solve295 : AffineWireTree.Solves t295 goal := N295.conclusion
theorem solve294 : AffineWireTree.Solves t294 goal := N294.conclusion
theorem solve293 : AffineWireTree.Solves t293 goal := N293.conclusion
theorem solve292 : AffineWireTree.Solves t292 goal := AffineWireTree.combine t292 l292 goal solve293 solve294
theorem solve291 : AffineWireTree.Solves t291 goal := AffineWireTree.combine t291 l291 goal solve292 solve295
theorem solve290 : AffineWireTree.Solves t290 goal := N290.conclusion
theorem solve289 : AffineWireTree.Solves t289 goal := N289.conclusion
theorem solve288 : AffineWireTree.Solves t288 goal := AffineWireTree.combine t288 l288 goal solve289 solve290
theorem solve287 : AffineWireTree.Solves t287 goal := AffineWireTree.combine t287 l287 goal solve288 solve291
theorem solve286 : AffineWireTree.Solves t286 goal := AffineWireTree.combine t286 l286 goal solve287 solve296
theorem solve285 : AffineWireTree.Solves t285 goal := N285.conclusion
theorem solve284 : AffineWireTree.Solves t284 goal := AffineWireTree.combine t284 l284 goal solve285 solve286
theorem solve283 : AffineWireTree.Solves t283 goal := N283.conclusion
theorem solve282 : AffineWireTree.Solves t282 goal := N282.conclusion
theorem solve281 : AffineWireTree.Solves t281 goal := AffineWireTree.combine t281 l281 goal solve282 solve283
theorem solve280 : AffineWireTree.Solves t280 goal := N280.conclusion
theorem solve279 : AffineWireTree.Solves t279 goal := N279.conclusion
theorem solve278 : AffineWireTree.Solves t278 goal := AffineWireTree.combine t278 l278 goal solve279 solve280
theorem solve277 : AffineWireTree.Solves t277 goal := N277.conclusion
theorem solve276 : AffineWireTree.Solves t276 goal := N276.conclusion
theorem solve275 : AffineWireTree.Solves t275 goal := N275.conclusion
theorem solve274 : AffineWireTree.Solves t274 goal := AffineWireTree.combine t274 l274 goal solve275 solve276
theorem solve273 : AffineWireTree.Solves t273 goal := AffineWireTree.combine t273 l273 goal solve274 solve277
theorem solve272 : AffineWireTree.Solves t272 goal := AffineWireTree.combine t272 l272 goal solve273 solve278
theorem solve271 : AffineWireTree.Solves t271 goal := AffineWireTree.combine t271 l271 goal solve272 solve281
theorem solve270 : AffineWireTree.Solves t270 goal := AffineWireTree.combine t270 l270 goal solve271 solve284
theorem solve269 : AffineWireTree.Solves t269 goal := N269.conclusion
theorem solve268 : AffineWireTree.Solves t268 goal := N268.conclusion
theorem solve267 : AffineWireTree.Solves t267 goal := N267.conclusion
theorem solve266 : AffineWireTree.Solves t266 goal := AffineWireTree.combine t266 l266 goal solve267 solve268
theorem solve265 : AffineWireTree.Solves t265 goal := N265.conclusion
theorem solve264 : AffineWireTree.Solves t264 goal := N264.conclusion
theorem solve263 : AffineWireTree.Solves t263 goal := AffineWireTree.combine t263 l263 goal solve264 solve265
theorem solve262 : AffineWireTree.Solves t262 goal := AffineWireTree.combine t262 l262 goal solve263 solve266
theorem solve261 : AffineWireTree.Solves t261 goal := N261.conclusion
theorem solve260 : AffineWireTree.Solves t260 goal := N260.conclusion
theorem solve259 : AffineWireTree.Solves t259 goal := AffineWireTree.combine t259 l259 goal solve260 solve261
theorem solve258 : AffineWireTree.Solves t258 goal := AffineWireTree.combine t258 l258 goal solve259 solve262
theorem solve257 : AffineWireTree.Solves t257 goal := AffineWireTree.combine t257 l257 goal solve258 solve269
theorem solve256 : AffineWireTree.Solves t256 goal := N256.conclusion
theorem solve255 : AffineWireTree.Solves t255 goal := N255.conclusion
theorem solve254 : AffineWireTree.Solves t254 goal := AffineWireTree.combine t254 l254 goal solve255 solve256
theorem solve253 : AffineWireTree.Solves t253 goal := N253.conclusion
theorem solve252 : AffineWireTree.Solves t252 goal := N252.conclusion
theorem solve251 : AffineWireTree.Solves t251 goal := AffineWireTree.combine t251 l251 goal solve252 solve253
theorem solve250 : AffineWireTree.Solves t250 goal := AffineWireTree.combine t250 l250 goal solve251 solve254
theorem solve249 : AffineWireTree.Solves t249 goal := N249.conclusion
theorem solve248 : AffineWireTree.Solves t248 goal := N248.conclusion
theorem solve247 : AffineWireTree.Solves t247 goal := N247.conclusion
theorem solve246 : AffineWireTree.Solves t246 goal := N246.conclusion
theorem solve245 : AffineWireTree.Solves t245 goal := AffineWireTree.combine t245 l245 goal solve246 solve247
theorem solve244 : AffineWireTree.Solves t244 goal := AffineWireTree.combine t244 l244 goal solve245 solve248
theorem solve243 : AffineWireTree.Solves t243 goal := AffineWireTree.combine t243 l243 goal solve244 solve249
theorem solve242 : AffineWireTree.Solves t242 goal := N242.conclusion
theorem solve241 : AffineWireTree.Solves t241 goal := N241.conclusion
theorem solve240 : AffineWireTree.Solves t240 goal := AffineWireTree.combine t240 l240 goal solve241 solve242
theorem solve239 : AffineWireTree.Solves t239 goal := N239.conclusion
theorem solve238 : AffineWireTree.Solves t238 goal := AffineWireTree.combine t238 l238 goal solve239 solve240
theorem solve237 : AffineWireTree.Solves t237 goal := N237.conclusion
theorem solve236 : AffineWireTree.Solves t236 goal := AffineWireTree.combine t236 l236 goal solve237 solve238
theorem solve235 : AffineWireTree.Solves t235 goal := AffineWireTree.combine t235 l235 goal solve236 solve243
theorem solve234 : AffineWireTree.Solves t234 goal := AffineWireTree.combine t234 l234 goal solve235 solve250
theorem solve233 : AffineWireTree.Solves t233 goal := AffineWireTree.combine t233 l233 goal solve234 solve257
theorem solve232 : AffineWireTree.Solves t232 goal := AffineWireTree.combine t232 l232 goal solve233 solve270
theorem solve231 : AffineWireTree.Solves t231 goal := AffineWireTree.combine t231 l231 goal solve232 solve297
end W113Vega13.C12

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C12 FlatVega
theorem pair0 (w : Vertex → ℝ) : pairMass w 0 = w (p 0) + w (p 1) := by
  change (∑ z ∈ ({p 0, p 1} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 0 ∉ ({p 1} : Finset Vertex)), Finset.sum_singleton]
theorem pair1 (w : Vertex → ℝ) : pairMass w 1 = w (p 0) + w (p 4) := by
  change (∑ z ∈ ({p 4, p 0} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 4 ∉ ({p 0} : Finset Vertex)), Finset.sum_singleton]
  exact add_comm _ _
theorem pair2 (w : Vertex → ℝ) : pairMass w 2 = w (p 1) + w (p 2) := by
  change (∑ z ∈ ({p 1, p 2} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 1 ∉ ({p 2} : Finset Vertex)), Finset.sum_singleton]
theorem pair3 (w : Vertex → ℝ) : pairMass w 3 = w (p 2) + w (p 3) := by
  change (∑ z ∈ ({p 2, p 3} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 2 ∉ ({p 3} : Finset Vertex)), Finset.sum_singleton]
theorem pair4 (w : Vertex → ℝ) : pairMass w 4 = w (p 3) + w (p 4) := by
  change (∑ z ∈ ({p 3, p 4} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 3 ∉ ({p 4} : Finset Vertex)), Finset.sum_singleton]

private def number (z : Vertex) : ℕ := match z with | .inl i => i.val | .inr j => 5 + j.val
private theorem number_agrees : ∀ z : Vertex, number z = (flatten z).val := by decide +kernel
private noncomputable def signedMass (w : Vertex → ℝ) (m : ℕ) : ℝ :=
  ∑ z, if m.testBit (number z) then w z else -w z
private theorem eval_mask (w : Vertex → ℝ) (m : ℕ) (l : Linear 13)
    (hl : ∀ i, l i = if m.testBit i.val then 1 else -1) :
    evalLinear l (weights w) = signedMass w m := by
  let f : Vertex → ℝ := fun z => if m.testBit (number z) then w z else -w z
  calc
    evalLinear l (weights w) = ∑ i, f (flatten.symm i) := by
      apply Finset.sum_congr rfl
      intro i _
      change (l i : ℝ) * w (flatten.symm i) = _
      rw [hl i]
      by_cases h : m.testBit i.val = true <;> simp [f, number_agrees, h]
    _ = signedMass w m := flatten.symm.sum_comp f

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 12 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = true
      rw [pair1]
      exact decide_eq_true h1
    · change decide (11 / 50 ≤ pairMass w 2) = true
      rw [pair2]
      exact decide_eq_true h2
    · change decide (11 / 50 ≤ pairMass w 3) = false
      rw [pair3]
      exact decide_eq_false (not_le.mpr low3)
    · change decide (11 / 50 ≤ pairMass w 4) = false
      rw [pair4]
      exact decide_eq_false (not_le.mpr low4)
  have hs : SparseHalf w := by
    apply chosen_case w hw
    intro hc
    rw [fixed] at hc
    apply sparse_half_of_flat
    let x := weights w
    have v0 : Valid t0 x := CanonicalCaseTable.valid 12 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 5548 := eval_mask w 5548 l0 (by decide +kernel)
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 5548 (by decide)
    have e1 : evalLinear l1 x = signedMass w 6739 := eval_mask w 6739 l1 (by decide +kernel)
    have v231 : Valid t231 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 6739 (by decide))
    exact solve231 x (fun j => hw.nonneg _) (weights_mass w hw) v231
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
