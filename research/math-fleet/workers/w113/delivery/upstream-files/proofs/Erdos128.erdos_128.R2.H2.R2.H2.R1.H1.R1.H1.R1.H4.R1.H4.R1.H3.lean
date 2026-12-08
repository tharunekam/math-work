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
def t352 := AffineClosure.negative t0 l0
def l352 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t353 := AffineClosure.positive t352 l352
def l353 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t354 := AffineClosure.positive t353 l353
def l354 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t355 := AffineClosure.positive t354 l354
def l355 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t356 := AffineClosure.positive t355 l355
def l356 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t357 := AffineClosure.positive t356 l356
def t358 := AffineClosure.negative t356 l356
def t359 := AffineClosure.negative t355 l355
def l359 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t360 := AffineClosure.positive t359 l359
def l360 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t361 := AffineClosure.positive t360 l360
def l361 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t362 := AffineClosure.positive t361 l361
def l362 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t363 := AffineClosure.positive t362 l362
def t364 := AffineClosure.negative t362 l362
def t365 := AffineClosure.negative t361 l361
def t366 := AffineClosure.negative t360 l360
def t367 := AffineClosure.negative t359 l359
def l367 : Linear 13 := ![-1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t368 := AffineClosure.positive t367 l367
def t369 := AffineClosure.negative t367 l367
def l369 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t370 := AffineClosure.positive t369 l369
def l370 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,1]
def t371 := AffineClosure.positive t370 l370
def l371 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t372 := AffineClosure.positive t371 l371
def l372 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t373 := AffineClosure.positive t372 l372
def t374 := AffineClosure.negative t372 l372
def t375 := AffineClosure.negative t371 l371
def l375 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t376 := AffineClosure.positive t375 l375
def t377 := AffineClosure.negative t375 l375
def t378 := AffineClosure.negative t370 l370
def l378 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t379 := AffineClosure.positive t378 l378
def t380 := AffineClosure.negative t378 l378
def l380 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t381 := AffineClosure.positive t380 l380
def t382 := AffineClosure.negative t380 l380
def t383 := AffineClosure.negative t369 l369
def t384 := AffineClosure.negative t354 l354
def l384 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t385 := AffineClosure.positive t384 l384
def l385 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t386 := AffineClosure.positive t385 l385
def l386 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1,-1]
def t387 := AffineClosure.positive t386 l386
def l387 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t388 := AffineClosure.positive t387 l387
def l388 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t389 := AffineClosure.positive t388 l388
def t390 := AffineClosure.negative t388 l388
def t391 := AffineClosure.negative t387 l387
def l391 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t392 := AffineClosure.positive t391 l391
def t393 := AffineClosure.negative t391 l391
def t394 := AffineClosure.negative t386 l386
def l394 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t395 := AffineClosure.positive t394 l394
def l395 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t396 := AffineClosure.positive t395 l395
def t397 := AffineClosure.negative t395 l395
def t398 := AffineClosure.negative t394 l394
def l398 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t399 := AffineClosure.positive t398 l398
def t400 := AffineClosure.negative t398 l398
def t401 := AffineClosure.negative t385 l385
def l401 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t402 := AffineClosure.positive t401 l401
def l402 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t403 := AffineClosure.positive t402 l402
def l403 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t404 := AffineClosure.positive t403 l403
def l404 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,1,-1,1]
def t405 := AffineClosure.positive t404 l404
def l405 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t406 := AffineClosure.positive t405 l405
def t407 := AffineClosure.negative t405 l405
def t408 := AffineClosure.negative t404 l404
def l408 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t409 := AffineClosure.positive t408 l408
def t410 := AffineClosure.negative t408 l408
def t411 := AffineClosure.negative t403 l403
def t412 := AffineClosure.negative t402 l402
def l412 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t413 := AffineClosure.positive t412 l412
def t414 := AffineClosure.negative t412 l412
def l414 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t415 := AffineClosure.positive t414 l414
def t416 := AffineClosure.negative t414 l414
def t417 := AffineClosure.negative t401 l401
def l417 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t418 := AffineClosure.positive t417 l417
def l418 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,1,-1,1]
def t419 := AffineClosure.positive t418 l418
def l419 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t420 := AffineClosure.positive t419 l419
def t421 := AffineClosure.negative t419 l419
def t422 := AffineClosure.negative t418 l418
def l422 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t423 := AffineClosure.positive t422 l422
def t424 := AffineClosure.negative t422 l422
def l424 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t425 := AffineClosure.positive t424 l424
def t426 := AffineClosure.negative t424 l424
def t427 := AffineClosure.negative t417 l417
def l427 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t428 := AffineClosure.positive t427 l427
def l428 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t429 := AffineClosure.positive t428 l428
def t430 := AffineClosure.negative t428 l428
def l430 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t431 := AffineClosure.positive t430 l430
def t432 := AffineClosure.negative t430 l430
def t433 := AffineClosure.negative t427 l427
def t434 := AffineClosure.negative t384 l384
def t435 := AffineClosure.negative t353 l353
def l435 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t436 := AffineClosure.positive t435 l435
def l436 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t437 := AffineClosure.positive t436 l436
def l437 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t438 := AffineClosure.positive t437 l437
def t439 := AffineClosure.negative t437 l437
def l439 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t440 := AffineClosure.positive t439 l439
def t441 := AffineClosure.negative t439 l439
def l441 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t442 := AffineClosure.positive t441 l441
def t443 := AffineClosure.negative t441 l441
def t444 := AffineClosure.negative t436 l436
def l444 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t445 := AffineClosure.positive t444 l444
def t446 := AffineClosure.negative t444 l444
def l446 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t447 := AffineClosure.positive t446 l446
def l447 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t448 := AffineClosure.positive t447 l447
def t449 := AffineClosure.negative t447 l447
def t450 := AffineClosure.negative t446 l446
def l450 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t451 := AffineClosure.positive t450 l450
def t452 := AffineClosure.negative t450 l450
def t453 := AffineClosure.negative t435 l435
def l453 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t454 := AffineClosure.positive t453 l453
def l454 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t455 := AffineClosure.positive t454 l454
def l455 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t456 := AffineClosure.positive t455 l455
def l456 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t457 := AffineClosure.positive t456 l456
def t458 := AffineClosure.negative t456 l456
def t459 := AffineClosure.negative t455 l455
def l459 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t460 := AffineClosure.positive t459 l459
def t461 := AffineClosure.negative t459 l459
def l461 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,-1,1,-1]
def t462 := AffineClosure.positive t461 l461
def t463 := AffineClosure.negative t461 l461
def l463 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t464 := AffineClosure.positive t463 l463
def l464 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,-1,1,1]
def t465 := AffineClosure.positive t464 l464
def t466 := AffineClosure.negative t464 l464
def t467 := AffineClosure.negative t463 l463
def l467 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t468 := AffineClosure.positive t467 l467
def t469 := AffineClosure.negative t467 l467
def t470 := AffineClosure.negative t454 l454
def t471 := AffineClosure.negative t453 l453
def l471 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t472 := AffineClosure.positive t471 l471
def t473 := AffineClosure.negative t471 l471
end W113Vega13.C12

namespace W113Vega13.C12.N357
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t357.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1504e8883b5fcd7420,0x1101210000,[.raw 2 0x3f5ddff 27 0x13102032b642302200c1f021a0c160c122a10140e020d28036917]⟩,⟨2,0x170b1f06dba7c227b4,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13202032c032b022a022902261925321f7d0f]⟩,⟨2,0x5e96669bff45ab86a,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13202492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x4976c154b090d8b6e,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x132f8b9946357b1e74,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xd94b2b0c025b1b940,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xb8b87528ab75d4eec,0x1201110000,[.raw 2 0x3f7d5ff 25 0x131026e32052b0221301f0218041404123210300e020d7d15]⟩,⟨2,0x1b5e659999904ca52,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013202]⟩,⟨2,0x83662d36856f4da34,0x1110010021111,[.raw 2 0x15f7f55 25 0x32c072b0a210a1a2810280f280e280d02de0301c813013102]⟩,⟨2,0x9ad822a42e3a4df6,0x1110010020111,[.raw 2 0x15f7fd5 30 0x102c202b032a1e211e1a01a01001be0f01a00e01be0d06eb130131020304]⟩,⟨2,0x8f42e35d2665c9010,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t357.length) := [(0x1b53ef1eafd14e6ecc,3,13),(0xdf870ffe28ddd7408,3,17),(0x144ba5f35312c6c59c,3,19),(0x22b4a449ab22472858,3,21),(0x113ea5668d4f499714,3,33),(0xfed64dba6ccb3771a,3,38),(0x1f32a33596b1dfd28,6,38),(0x1c7b94ce04391a242,7,42),(0x8c7b4c3a1685774d2,10,38),(0x13f6ab0a0d855b3f7c,12,18),(0x4700142dee24e85490,12,24),(0x47aa2521771b92f00c,12,26),(0x1e639fc82791c7ff2c,13,14),(0xfef04303f682cbd68,13,18),(0xf83c9f9683671b5d4,13,31),(0x2abe9da4dd09938c4,13,43),(0x81fe7394dbee3c98,13,44),(0x11287b5d3bbe371e44,13,45),(0x4395b45ec64c566608,14,39),(0x26181ec66895964bc,14,43),(0x21acaf6e0324db282,14,44),(0x8635b159ca01d97e6,14,49),(0xa21ec9483f0efcf4c,15,31),(0xffd27326cd7db2e0,15,32),(0x567f8d733bf3fabd50,15,35),(0x35380e1ba33fd4f84,15,43),(0x57947851eb675baa,15,44),(0x2a09d11076bf9ae840,16,16),(0x408df1812e9dbb028,16,30),(0x10a2a378f23ce09d74,16,32),(0x43e790907d4226a8ac,16,35),(0x35d1c6b2784c304a4,16,43),(0x2f109f718cc438f8,17,43),(0x5333243422b8d840,17,44),(0x2f44bf5fcef8f759a4,18,35),(0x84d8e18d4138d0700,18,36),(0x11e32227ded6c0cc0,18,43),(0x144b3ad6bce186de4,18,44),(0x21fd7aed2fda4daa8,19,35),(0x1a6c18f60da02c3ba,21,38),(0x25f37336f2ef00f8ac,21,39),(0x87bb5a5350ec9974,21,50),(0x2ba2e55aa06b8bca8,22,22),(0xf113ed65f41524e20,24,35),(0x11f0e2e74ff8ca0674,24,36),(0x2ecb4f60b9356458,24,44),(0x338a98a6c1dc207682,25,45),(0x147433b8bb8ff14428,25,46),(0x3b628e78189d1e14be,25,50),(0x3a88ba1262f6dbc32c,26,35),(0x24c3a482ded9590d8,26,43),(0x8652702cf79fa746c8,27,35),(0x1e3f95e2413f19c60,27,43),(0xd4bacfcb3881aab56,27,49),(0x1a0c7d2f158932df4,28,43),(0x131c0d35da2b8a5e54,29,35),(0x235cdd5ff6763a2be8,30,31),(0x1c3f902c1b6c576de,30,43),(0x8da61928a35ce34480,31,36),(0x8ae3b1ed426cf6c4,31,38),(0x10d41c2d5b5c8bb902,31,39),(0x2c7a05d573e73458,31,41),(0x1bf29608a5299059a,31,43),(0xaea34d5927cde61c,31,44),(0x3c29eb5a0883c5420c,32,45),(0x40788793b37f50350a,32,46),(0x214f1d8470a6892a50,32,50),(0x9293ee5520e1d9a4,33,43),(0x2ecb4f60b9356458,33,44),(0x221e0cfca81b85414,35,41),(0xbc8b51196e39265d04,36,46),(0x493a516a8671f8cf,38,38),(0x233d154a74ea81aa,38,44),(0x3c713864689faac60,38,47),(0xd4a802acae6a8d96,38,49),(0x12657b578461a9f08,42,49),(0xf20435b2c1d1e421,43,45),(0x19f4f689449760a94,44,45),(0x17f020be7cc2aba6,44,46),(0x191b021e4248239112,45,48)]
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
theorem conclusion : AffineWireTree.Solves t357 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N357

namespace W113Vega13.C12.N358
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t358
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t358.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x396bf7650840b480f5d,0x1102110000,[.raw 2 0x3f5f5ff 10 0x131020132020c020306]⟩,⟨2,0x6149de6e0cbf7ae30b5,0x1102111000,[.raw 2 0x3f5f57f 10 0x1310203040132020c04]⟩,⟨2,0x48332b4e2c7794eb3a7,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x130020132020304]⟩,⟨2,0xd18db4c34487cf4d99,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020304013202]⟩,⟨2,0x72a113870967094cc34,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0xd4dd12c68d7ac9cd368,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x44fe27ca7095803299a,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x35dc48b13113db0fa6,0x1110010200111,[.raw 2 0x15f7fd5 33 0x492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea1170131020304]⟩,⟨2,0x1350d8a8af69402af74,0x1110010201111,[.raw 2 0x15f7f55 27 0x32b642302200c1f021a0c160c122a10140e020d28036917013102]⟩,⟨2,0x17bbcd6f3a3ac3cfd58,0x1110012001111,[.raw 2 0x15f7f55 10 0x132020c020306013102]⟩,⟨2,0xbe9042d00b98d2bd8c,0x1101001210001,[.raw 2 0x177ddfd 10 0x12e0223020c06012702]⟩,⟨2,0x34779b96dc73c44bfa8,0x1001101211000,[.raw 2 0x1f5dd7f 10 0x1300203040132022204]⟩,⟨2,0x2046dcc07325b2f8896,0x1110010020111,[.raw 2 0x15f7fd5 30 0x102c202b032a1e211e1a01a01001be0f01a00e01be0d06eb130131020304]⟩,⟨2,0x1d9f7b96e88c640e76a,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909012d02]⟩,⟨2,0x2b7a37630ac1cb193c,0x110012001111,[.raw 2 0x35f7f55 8 0x132020304013002]⟩,⟨2,0x149e0d3aaee4a83923e,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t358.length) := [(0x437347cc1037be764b4,3,13),(0xe0c86abad5fd6d4c760,3,26),(0xe5872dd0734d0640bc8,3,33),(0x607da270e7d816fc1f8,3,38),(0xdd069e223fb5b3d30c0,6,24),(0xb94a4f8db66650c19c8,6,29),(0x2d91909272069902b7c,6,38),(0xb2b444a5b5b29a3558,10,14),(0x4a087afd52995eebcc,10,27),(0x2bf8a09387c099954a4,10,38),(0x1a2610e0658ebcfa6e0,11,44),(0x980b83abfc366be9b8,12,19),(0x1cd25b6530d330c7adc4,12,24),(0x6ef303a61463795300,12,41),(0x230823f135797d3df56,12,44),(0x10bed0b4bedd321eca08,13,14),(0x52fbc620a1caee1bb08,13,18),(0x206a613413d10e5bb04,13,31),(0x8a263755d216a150a6,13,43),(0x1213972e19ba96aee70,13,45),(0xc7e72916dc25d3bf8,13,47),(0x1d1ea1ef4ae3c81bfd0,14,22),(0x198ed99a3ddcc7cbce8,14,43),(0x15344f64abb2627e60e,14,44),(0x34cd678067a2659d284,15,35),(0xfd5bb50277570a6e98,15,36),(0x14d62963d3bbcb0d962,15,43),(0x954c16541324b7e0f16,15,50),(0x6e85b3f275f0a8b6ec8,16,32),(0x3e08428c6fbd97ec5854,16,35),(0x55659d9a5db682a28f58,16,36),(0x7a617dc6aed618d4c84,17,36),(0x9934539682157c9ee,17,43),(0xc7e72916dc25d3bf8,17,47),(0x14b9987a68e377ed4ce4,18,35),(0x263c7fcc943a19181dc,18,36),(0xb2cc0168f85e9c3c28,18,43),(0xb4e524515bba125fe0,18,47),(0x4782b748fb274017408,19,35),(0x15f40033bbabd3fea6b4,20,50),(0x12e1dd10741755852e16,21,49),(0x5310ff87d28be2749ec,22,22),(0xa50c5268e34bbbc240,22,38),(0xfb8cb33911dfc282536,22,49),(0x3427aae73f24b63372fc,24,35),(0x11de274a44a7b188b7c,24,47),(0x11b04452528e213d776e,24,48),(0x15fb3213f46c9d34950e,25,45),(0xfb9cefa13d11257be10,25,46),(0xb6f2188a27e85b6f10,26,43),(0x9984a3d77c9f65ef54,27,43),(0xb53922bc2b00d1c894a,27,50),(0x7c30d32cf04434a2f38,28,35),(0xbc001c5f5627510e72,28,43),(0xbcfc3a85bbde01b75ec,28,49),(0x1d80b4dcae1dcb45d1e0,29,35),(0x11de274a44a7b188b7c,29,47),(0x7a01b3de17654968,30,43),(0x65a387ca1e7dc179c1c,31,31),(0x6e3b0c45e7d73430e0,31,43),(0x1eb1f42c771b209ca3f8,32,45),(0x276fa277b4402e693196,32,46),(0x51d78979c55acc01944c,36,46),(0x1664ab5e9912d6e187,38,38),(0x1410bd4d2eea3b9647,38,43),(0x12643794e24a6ec93b,38,44),(0x80b19bc25fc47575a1,38,47),(0x22ce769fba10d0a1b79,38,50),(0x4731ae13a8934ef64,43,43),(0x3e585ec0b7c4de49b09,43,45),(0x88f08e046ad0f61449,44,45),(0xeba28917f75cb9ee1,44,46),(0x32b47ba88bfd6502e,44,50),(0xf9205841b68d20da62a,46,47),(0xb8133b529efcde23d42,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t358 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N358

namespace W113Vega13.C12.N363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x18d896bc50ba347c5c8,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020130020304]⟩,⟨2,0x23d9b90ae1b676a8be0,0x201101110000,[.raw 2 0x3f5d5ff 12 0x1330130012e022308013102]⟩,⟨2,0x2a942d4713ebaade044,0x110210001111,[.raw 2 0x35f7f55 23 0x29333082b032a281f0a1b281628120a1002ac11013002]⟩,⟨2,0x3a31008be8a08e0ac44,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013002]⟩,⟨2,0x23d610bd89256b0d49e,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13002013102]⟩,⟨2,0x542b7949181aede1a34,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020304013402]⟩,⟨2,0x2904777ccef5bf30ec6,0x1101201010001,[.raw 2 0x177ddfd 10 0x1310130012e06012702]⟩,⟨2,0x8783ff15ae95fddfd2e,0x1210010001111,[.raw 2 0x1df7f55 12 0x1310201330130012e022308]⟩,⟨2,0x161427a4890da0e45fb6,0x1101001010021,[.raw 2 0x177ddfd 8 0x132020b04012702]⟩,⟨2,0x17034d8da5cc4efe32a,0x110101021001,[.raw 2 0x35ddf7d 23 0x135020d2c0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x25b847d74288334ce28,0x101001010021,[.raw 2 0x377ddfd 10 0x12d0201310130012706]⟩,⟨2,0x21f1ead397fc1287d5c,0x101001020011,[.raw 2 0x377dff5 15 0x12d0219311930012b19270126190b]⟩,⟨2,0xecfaa8037da73480e2,0x110210001110,[.raw 2 0x35f7f57 27 0x13302643502ac30042c092b082a28171e160a150a14321203a915]⟩,⟨2,0x2020ca3077b40d85e3e,0x101201010001,[.raw 2 0x377ddfd 10 0x12e0201310130012706]⟩,⟨2,0x7617216b1f786e60fd4,0x110100121100,[.raw 2 0x35df75f 13 0x1935012c012632221909012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t363.length) := [(0x5c7dba681e01d51da3c,3,38),(0x20df7c9c57e8fbfdec24,7,23),(0x2968ff765839aa985ba4,10,22),(0x30675e9a43ec2dd0564,11,43),(0x87f950d884c26f8762,11,44),(0x1323a2bc28f6441d876c,12,16),(0x5ebe3349f672785c5a,13,50),(0xca71fc98e139d5b73a,14,38),(0x28e54e201a2bc01c24f6,14,50),(0x39047556fb7a2d46c38a,14,51),(0xe0276f23cc5d0d4c2e4,16,36),(0x11a09b6e1561f2f63798,16,49),(0x3515557115fb3be21b68,17,35),(0x934856bdbeb52cc144,17,43),(0x398fd6ceda2998e77b6e,18,48),(0xe8d8a6ebc49a15a37e6,18,50),(0x3fb7777313f6e9a4f170,18,51),(0x846f0fe82feb18722bc,19,35),(0xad3fd550a3436bf63d2,20,48),(0x7a58f5f794d17db0f8c,21,22),(0xbf6aa1f932bf017cca0,21,39),(0x165d740d8e689ca4378c,21,46),(0xe4de1496f11ec400ee,22,38),(0x192db434636fb49df470,22,48),(0x3055c0178b7b77d1d4a,22,52),(0x4be5319608278e9bf9e,23,37),(0x2c858699a7c06b0488a,23,47),(0x2fefe4c2d082922c94f6,24,50),(0x1b6353b2d2c82d2cdaf6,25,46),(0x30b9217b877d01b55e0,26,35),(0x5b4b125b6e80de3ef80,27,52),(0x15291258f3d72e36d4c0,28,35),(0x1516a811f32339424886,29,46),(0xdce5c9ffe739a3a6cf6,29,48),(0x15dacff47e7d3f016310,29,53),(0x185756036d17f5b55980,30,35),(0x123ea01274446fb86188,31,51),(0xb6d1f08b4460d1fba6,32,44),(0x45245b19ee457395132c,32,46),(0x1123e384b83e77f35aa6,32,51),(0x3055c0178b7b77d1d4a,32,53),(0x2bcc4c3e176f7e885324,33,35),(0x31209013319df5fa14,34,44),(0x5a2364d11326fdcf4dc,35,43),(0x2a24e9dc9c0cb569f0a,35,44),(0x330190dbd70e2717caf2,36,51),(0xacfc035dcf01ad96dce,37,40),(0x236b9d803ff3eb67a04,37,43),(0x44d6f8ed20d98512391,37,44),(0x4a29cbd81fc730403da3,37,52),(0x3a397d94f60fe29c96,38,38),(0x1a0f85556fa270e3a1,38,43),(0x36114568eb0da94a23,38,44),(0xa05c307d86bc3a33ae,38,46),(0x2ad11f9cde9b9d5efe,38,50),(0x4312ac427d8385d33db,38,53),(0x498d0695b0523af8886a,39,46),(0x4b4b82fbbdb7f7284ac4,39,52),(0x14c10cf539c85cdf2e07,40,46),(0x68ed381b6599edee0c,42,48),(0x1c00a54de5cb904a13,43,44),(0x3ea4c031dd019bea50c,43,45),(0x6dce97a8fe5dc33f7a9,43,46),(0x13189222a083b5c1e58,43,47),(0x9bd52ec8b776f782d28,43,48),(0x11743788111adddfd605,43,49),(0x152c66cb88653f75dd7,43,52),(0x2706d4b3208024699b,44,44),(0x7dee997b3971a596f6,44,46),(0x3b1a451aefee48d70d3,44,48),(0x4c276fd096f06dba010,44,51),(0xf99bfc4b96a8abc4e5,44,53),(0x5dd7ee8675c671080234,45,50),(0x79af0f28851818e49c40,45,52),(0x2bf4934f0adb1ae78df,46,52),(0x108d0ff72a4c6d6c1df2,49,51),(0x5e213eefeeb4d0e6cc2,50,50)]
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
theorem conclusion : AffineWireTree.Solves t363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N363

namespace W113Vega13.C12.N364
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t364
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t364.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x8f9f309f0c8b2685e00,0x1001101210000,[.raw 2 0x1f5ddff 30 0x130021e3450333731192e012b02c02301dc22361f0c1c0c1a0a1601f517]⟩,⟨2,0xa6447ebb5a71d8efc30,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020304013402]⟩,⟨2,0x3cb3457d6c0512ff510,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020130020304]⟩,⟨2,0x232065c8c43e9e5f290,0x201101110000,[.raw 2 0x3f5d5ff 12 0x1330130012e022308013102]⟩,⟨2,0x31602b7cbef61e715630,0x1101001010021,[.raw 2 0x177ddfd 8 0x132020b04012702]⟩,⟨2,0x400fc861dac7bcecf30,0x110101011021,[.raw 2 0x35ddd7d 12 0x12d0224020a020308013502]⟩,⟨2,0x1d1579124acdde21700,0x110101211001,[.raw 2 0x35ddd7d 14 0x12e02240223020a02030a013502]⟩,⟨2,0xdc004d1ed32ec368fc0,0x101001010021,[.raw 2 0x377ddfd 10 0x12d0201310130012706]⟩,⟨2,0xd71a51cfd93dfcbdf20,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013002]⟩,⟨2,0xf873d8785ab2b634310,0x1210010001111,[.raw 2 0x1df7f55 12 0x1310201330130012e022308]⟩,⟨2,0xcd677fa4ad0db2b0380,0x1001201110001,[.raw 2 0x1f7d5fd 23 0x3c2300c2b072a0a21321f0a173c163c1203db11013302]⟩,⟨2,0x6f8f8bcd6822fc287a0,0x100101211001,[.raw 2 0x37ddd7d 14 0x12e022402230203080135020a04]⟩,⟨2,0x6adcb2db27016742e90,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13502012e02240223020a02030a]⟩,⟨2,0xae510e9ddcf54854300,0x1000110121100,[.raw 2 0x1fd775f 17 0x1935012b012632243203190b012d020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t364.length) := [(0x2c8d33b8518a89447810,3,38),(0x3f5efca56d1d18f68a0,6,38),(0x432a0882edf559ea6c00,10,21),(0x4d378eaaebc53014380,10,22),(0x1d6db44d06815a59f100,10,28),(0xfe61a144b4e740e321a0,10,46),(0x2d7432a3b2defe817ba0,12,51),(0x11ddd856b809d0a9adc0,13,35),(0x2736b095da9300b59de0,13,46),(0x473bda9ad62af9973fe,14,43),(0x28a60a5b17175b282f40,14,50),(0x4aae63b5aab08a555fd0,14,51),(0x9ae06db05b8229168f0,15,48),(0x33e0079aa61318cdd890,15,49),(0xb1060e68c9348633a880,16,35),(0x27e73658ae2801569cb0,16,49),(0x28239390902a272258c0,17,35),(0x5eee50361bc89d247e30,17,48),(0x3b5f2380ed1977797860,18,35),(0x7b17338a38a2adab77e,18,43),(0x1c165275e3a4707af2e0,18,48),(0x3971bf13d77abc84c010,18,50),(0x5aa3e54de3657bf2ddc0,18,51),(0x19bd5e6d481120e1750,21,38),(0x2c088728e711e591b140,21,39),(0x248c2e83fb8fac76a80,22,22),(0x7cc78086a0aa8e01fc0,22,23),(0x2f4a8d8fed3092f4cd00,22,37),(0x44b28d56ac1ace6cac30,22,50),(0x3b6c0d56e082ec1f260,23,23),(0x5b96fdf0fa3c65ca1c0,23,53),(0x4fde5d755998dc937d60,24,50),(0x29a10612bd37821b3820,28,35),(0xf0251f4a2b83b417fb0,28,37),(0x280504af36136d673f80,29,35),(0x4ecefb0128c973da6d60,29,50),(0xd7a6fbaba5e498472950,30,46),(0x8980bac9be050cc3e5c0,32,35),(0x948e215931474e4ddf0,32,37),(0x20040c096fe41b9a2790,32,45),(0x7026823876694f866070,32,46),(0x8eaae0e4f825520c7fa0,32,51),(0x3bdd8fd557ef3baecee0,33,35),(0x64867100f67a14c4a22,35,43),(0x2664309e60b832badc0,35,44),(0xe8907c26735264bbc920,35,49),(0x394a6a0fabd521cced0,36,44),(0xfcc947ae4ce6e900da0,36,46),(0x181f91f622a4a556451a0,36,51),(0x31b4ca1357ce578f8310,37,40),(0x3d85e4287540666b6c0,37,43),(0x13c6daf8201616436da0,37,46),(0x55963e6c14065e1fd8,38,38),(0xd5b9797169c6cf1974,38,43),(0x2a4aae343c62e1c9c0,38,44),(0x71c15655e2cf7c6e240,38,50),(0x5ac1307ddaa2d2867f8,38,52),(0x475b3f74b153767dc90,38,53),(0x3f86c1fddd97e3483f30,39,52),(0x3e746c34b338a680c38,42,48),(0x7fd307b81ea411f9eb,43,43),(0x9e2dde2aa448c94a6ab,43,45),(0xc968cbfceddfea9ca82,43,46),(0x1256c72893ee0afaee54,43,48),(0x15f639d7cdf599924c15,43,49),(0x2a1206ed1e73ec158d9,43,50),(0x67a14e6c5542c5af48,43,52),(0x342d6c77cf34e1c87f0,43,53),(0xbbaa3025bbe111f22a50,45,50),(0x54e169ba7077ac30ae50,45,52),(0x24dc4d4937e3c6c3c48,46,50),(0x775769b526e7c4440398,47,52),(0x579166c3dde16b4bd438,48,49),(0x22a0122b2c1beac9c098,49,50),(0xadfd27e2f987ea76c740,49,51),(0x486f8d3c1d517469a190,52,52),(0x3d6e8f56a7eb9a35f4e8,52,53),(0x54992bbdc02230f7b888,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t364 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N364

namespace W113Vega13.C12.N365
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t365.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x7da9ea2cd233289b289da0,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13402492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x81e4f284d80d5487de5e46,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13402032c032b022a022902261925321f7d0f]⟩,⟨2,0x234ec9ec959a29a327b346,0x1001201110001,[.raw 2 0x1f7d5fd 23 0x3c2300c2b072a0a21321f0a173c163c1203db11013302]⟩,⟨2,0x62d14a00bf0850648f7b22,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13002013102]⟩,⟨2,0x401c8fc83a12f5bb49f9d2,0x1210010001111,[.raw 2 0x1df7f55 12 0x1310201330130012e022308]⟩,⟨2,0x2f8b2469c1efa8a28d99c,0x110011020111,[.raw 2 0x35f5fd5 27 0x102c332b032913261e2102de1e1e1a01be0e01a00d06eb13013402]⟩,⟨2,0x3d68cb9060650f0f468724,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115013402]⟩,⟨2,0x54ead647bcb284eb2d57c,0x1001200110001,[.raw 2 0x1f7f5fd 13 0x1934012b012a19070133020604]⟩,⟨2,0x31d751b71d9e0e81e8ea38,0x201101110000,[.raw 2 0x3f5d5ff 12 0x1330130012e022308013102]⟩,⟨2,0x7e73b5567b5447c9fc84ae,0x1001000110021,[.raw 2 0x1f7f5fd 10 0x1320222040133020604]⟩,⟨2,0xd938acfca50778b0dc0cd0,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x7589225a0c043918dc4ff6,0x110100121100,[.raw 2 0x35df75f 34 0x196340196333231022c072b012a032602de220182200a1d0a1c280e02f719012f02]⟩,⟨2,0x262ba3e8fb851075455fc6,0x101001020011,[.raw 2 0x377dff5 13 0x12d02012b19270126320c1909]⟩,⟨2,0x22fa245276e92daa46020,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0xf253536f8d4650f2070ce,0x110210001110,[.raw 2 0x35f7f57 23 0x1330203c2300c2b072a0a21321f0a173c163c1203db11]⟩,⟨2,0x4be12abb08cdb924d932dc,0x110110101120,[.raw 2 0x35d775f 28 0x19633012c012901fa22461e141c0a1b141a14100a0f02de15013202]⟩,⟨2,0x11b02ed6bd5a7654e75aaa,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t365.length) := [(0x120f869482097222aa0e72,10,42),(0xb3b05f62b11b1fe2ace0a,11,44),(0x4bac741626a5eaa52d21c8,13,14),(0x20c29e3d48fb6d9a075098,13,17),(0x7e9955a6fba487ece9b0,13,23),(0x2ab17b9b7f323e17551d2,13,38),(0x93df181bde7a4e7efd238,13,43),(0x11d7d15dc693a24bdd5c416,13,50),(0x946a336d1d60757bdbacc8,14,29),(0x530667b8499514eb7d908,14,38),(0x156e55508b4a5ec26491d0,14,43),(0xd87ebb6ee48c554c647dc,14,44),(0x16d2fc4a1f11adf56f3214,14,45),(0x49461e38475c930ae9a80,15,32),(0xff2d8b8d2535cb995202a,15,43),(0xba3cce2e49e2c75804f0c,15,44),(0x1ffd121bf75cc8091b95926,15,49),(0x1d82072e5d82cdad24ebcae,15,52),(0x11ed5e349bc105981ab21a,16,43),(0x1414fd4b199d50dfdd07e,16,44),(0x4bcbf2522b94e3e02cee2c,16,52),(0x37663faa98939732df840,17,43),(0x47eb1a38059e1dc50b69c,17,44),(0x1ddfe1d3b790d1f8e1b7aa,17,50),(0xe8a2a323eca5731be00ba,18,43),(0x2230b3e9c763efe6318b740,19,35),(0x2615370c1d4f8a864aaa3d4,20,35),(0xa34458c37c5f343b95458,21,22),(0xbeda338ce999524a5adede,21,46),(0x6c7cdd51eb37a9dae6ba8a,21,51),(0x65835ff339f91a50a02088,22,22),(0x28b9d6005fd2b96b7d8920,22,38),(0x3cecdf2e35230683689fd4,23,25),(0x826e71745a1447ee05c230,23,51),(0x445cff97cebe2233c55d8,24,25),(0x33a2613f42392615178a34c,24,48),(0xdb1e13688bceef20398200,25,46),(0x2309b8297fbf823ae445684,26,35),(0x163aa0b2da0421ade1c07a,26,43),(0x302689e892ad9531ef723c,26,50),(0xc109b20a877c3bfb21760,27,43),(0x54cf744dfd66276daeefa0,28,32),(0x1151ddd4fd1b0bacd25fe2,28,43),(0x20fb3b876aa762bab4570d6,28,48),(0x7a0f3f591a69c7a48eaf0,29,32),(0x2bce436d5cbca2487aefbe,29,48),(0xd64649b7579537d7f38594,30,31),(0x17991fc83657840ca48719e,31,51),(0x4d6f2d48d6ecc5a31bcfb0,32,32),(0xe8539db4a8e7d9e08ff46,32,38),(0xa1a282582aa2232354af6,32,42),(0x99f297d8a194cf38720ac,32,44),(0x2d9068b7c68d7654f6ae95e,32,46),(0x1d3f5785585fd8db0132356,32,51),(0x42c0ede23488b43402b984,33,35),(0x846ba9982c8bebd19a414,33,43),(0x4b5b4d9ff4b6045e471df4,35,38),(0x4198f06a31116bf4c720c2,35,41),(0x3606f02a11f3782d0f9f4,35,42),(0x4372f93f2b59e7f8aea7b4,35,44),(0x71857262a82edf2c443f0,37,44),(0x1686f9dd54cf5257c180f,38,38),(0x138459ff1e71a86db94bb4,38,45),(0x1029ddf84cbe1a0e169584,38,49),(0x4ae095e65a76cd58855d5b,39,42),(0x2e9234135cc6bc2b2a967c,41,46),(0x5fe460a797736688eb622,41,52),(0x21476e0d43f58450c8c57,42,44),(0x426a50cf983ab4716e7ab,42,51),(0x128e1a505e4f515bd3c5c9,42,52),(0x29734df30900d3f07e10,44,44),(0x25e89c8ed89c09ebcd3b17,44,45),(0x45d538671d67d223bd851e,44,52),(0xa22450ce365021022026fc,45,50),(0xac311ab98e8b9f3db3752e,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 111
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
theorem conclusion : AffineWireTree.Solves t365 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N365

namespace W113Vega13.C12.N366
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t366
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t366.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xc7ed8ec58424c0c8,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xf0475b2398a6866,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x38ee8e431a9f4102,0x101001020011,[.raw 2 0x377dff5 13 0x12d02012b19270126320c1909]⟩,⟨2,0x505c733ffcd601bc,0x1110010001112,[.raw 2 0x15f7f57 10 0x131020133012e012706]⟩,⟨2,0x1ab4c51641e71544,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x133020127020b04]⟩,⟨2,0x3c46f8fa2e284a66,0x1001001020011,[.raw 2 0x1f7dff5 13 0x13202012b19270126320b1909]⟩,⟨2,0xd6e5ba8f165205e,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0x2b1f22481b685428,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0xfa815f3831126c0,0x1101110002,[.raw 2 0x3f5d5ff 10 0x133012e012706013102]⟩,⟨2,0x3254ff9c1187ba5c,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13002013102]⟩,⟨2,0x15ab32c7c0da1e4,0x110110121100,[.raw 2 0x35d775f 13 0x12b19270126320b1909013202]⟩,⟨2,0x1d8d032f7c0fde4,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t366.length) := [(0x3805f71740c18310,3,22),(0xa2a9a15189dabc18,3,31),(0x8604e08cf221fe04,3,38),(0xa2a9a15189dabc18,7,31),(0x6a927284debb7268,10,27),(0x10a6e1e4c2cd49e04,10,40),(0x2d8e21775e9a90b8,11,32),(0x1bf9976f0f83e610,13,35),(0x315763641262f6f8,13,45),(0x41efd91e1b7deb70,13,46),(0x1400fcd7307984868,13,51),(0xa87556fe52bf9c38,14,35),(0x1a4769ade3e546e0,14,38),(0x1d1223f17b8ea7e56,14,39),(0x49f0caefc05997e,14,43),(0xbaf060af9283c4f0,14,45),(0x28bc314999d8f790,16,16),(0xadc60b4ddec8fb8,16,43),(0x51b7fa941ef5a58,16,44),(0x7dfe1d47489f96a,18,43),(0x85a3bc248798684,20,38),(0x8617eb059d2b50d0,20,51),(0x418ba4853b6076ba,21,39),(0xfd2ca145c614dca0,21,46),(0x4ebed24c8d63be24,22,22),(0x1553eed875050b68,22,23),(0x466534a9727a780c,22,31),(0x3f2932fd9e80f16,22,38),(0x1c02fb8ba060c188,22,47),(0x15e961e312da7e186,22,50),(0x93aad590530f8,24,38),(0x11f2f0417e70698,24,43),(0x5f5a9c5befb53078,24,48),(0x9c6d9af3ade03ef4,24,50),(0x1208fbabdec9e5898,24,51),(0xf5f3a0078b6c0274,25,46),(0x11e7973d0f268d54c,27,50),(0x57346be98edc518,29,50),(0xc0aa6f2eca57d004,29,51),(0x1e421c052702bed98,30,35),(0x1c04e0d57e99ab0ec,30,46),(0xfeb1dedd525f0a4,31,31),(0xda6b8867820a5f6,31,38),(0x1663913208cfafa40,31,39),(0x14e1794384a509b46,31,45),(0x9046a7e24ae65fe0,31,46),(0xbbd30cca140a7830,32,35),(0xe9d03506dfbf1780,32,45),(0x13c9b49ba93e476ac,32,46),(0x25eb65127717c585c,34,36),(0x19cdef1ae49bc5c8,34,43),(0x558ca15808a5dc60c,35,35),(0xd142a6c326cb2d08,35,49),(0x282509e0e2693f970,37,39),(0x82214ddad4aefce,37,43),(0x19b2eed15e6eea5,38,38),(0x5530bd3815589a4,38,43),(0x672720a73c788e,38,44),(0x14fe813bf53cdd2,38,47),(0x287129232aa9f6f13,39,51),(0xe2a2e59f2b71c4c,41,46),(0x7be7365ecf285ec,41,51),(0x18c1c98a089d9ca3,43,45),(0x3e329ee48fa247fb,43,46),(0x54e2a63cfaad57a9,43,49),(0x11ece1cb5f221559,43,50),(0x31d2ec9ededc3633,43,51),(0x7237bb2efbc5596,44,48),(0x202a8f8adfe62d3e,44,49),(0x878baa0bebbb9a4,44,51),(0x4684af9bf7fc489cb,45,50),(0xf2252f4c65f31828,47,50),(0xb5cfbee3565def34,48,48),(0x11c6cf879550c10b0,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t366 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N366

namespace W113Vega13.C12.N368
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t368.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xd4fbbe37e340356dae,0x1101001210001,[.raw 2 0x177ddfd 10 0x12e0223020c06012702]⟩,⟨2,0xf4f59fe1c43c34a0a4,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13002013102]⟩,⟨2,0x6769520e9b994f52fc,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x130020131012e012706]⟩,⟨2,0xa02d0876509cb2bcc,0x1101201010001,[.raw 2 0x177ddfd 8 0x12e020c04012702]⟩,⟨2,0x1b95339ecde8fac2b1c,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013002]⟩,⟨2,0x57578b8d7075489894,0x1210010001111,[.raw 2 0x1df7f55 10 0x1310201320130012d06]⟩,⟨2,0x1792367ba4d25cad226,0x201101110000,[.raw 2 0x3f5d5ff 10 0x1320130012d06013102]⟩,⟨2,0xc562f6b05667d3766e,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x19e9229c071fdcb0404,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x283516dfe8f0175719a,0x110100121100,[.raw 2 0x35df75f 17 0x1433012c282208200a1c0a0f410d012f02]⟩,⟨2,0xf21785fbb3695aad86,0x110120101100,[.raw 2 0x35df75f 6 0x13202012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t368.length) := [(0x30e9949d090b65ea9c8,3,13),(0x2224e555cad62332320,3,38),(0x536a38a5d4b6fcd3e4,3,44),(0xa00eb7043e3e4f4a1b0,3,45),(0x9946ec305fd99c96712,3,47),(0x7d41aa55c856875266,6,38),(0x1ccb723cdd294bedc27a,6,45),(0x6c088998dca3c4500ec,6,47),(0x28e6cc1759e886d17c,7,31),(0x115c018bf22913b19bc,12,43),(0x38360d23bd56f4350,14,29),(0x11cbf1635111c9acd74,14,45),(0x88087c245e773c4018a,14,51),(0xf49e6eeebd4b1f35458,16,36),(0x34993988e851205e44,16,43),(0x2d56d1e8fb01e3d678,16,44),(0x3b469a58d4766a0d410,16,51),(0x6c8cbfc1f97549dce,17,44),(0x22718402cb31844d468,18,35),(0xe38221874b22650d2,18,43),(0x2edb0908ae0661ad8,18,44),(0x26f6c4877ad41cf864,18,48),(0x2a68dd75a37edf8100,19,35),(0x11d120db8518b7ca164,20,35),(0x218c7dd6a9b1842120,20,44),(0x3ddc49b1292d529a2,20,48),(0x9901adf1144f0a11d8,21,21),(0x4b78eaf3261fd88334,21,22),(0x2c697c7d189fdc62fd8,21,39),(0x2cf8bc0f2c94c0ff646,21,46),(0x852d08bf3e2745198c8,22,35),(0x10592b90d23f69dd0e0,22,48),(0xf5af28920f5375a3ba,22,50),(0x76b3b4c954212cb9e52,22,51),(0x12406c4f5453deb6d66,23,47),(0x409a0cbd44c7063cd0,23,50),(0x6d0a662ab3fcf7ce0a8,24,35),(0x3053d28d42613dfe50,24,43),(0x82da1f476b8059bb5ae,24,48),(0x2ed22e43475b5fdf63c,25,46),(0x3647c9c9664c1f4f8ca,28,46),(0x24b02cc520ed518bbc,29,46),(0x259565bfc22ef6709a,30,44),(0x23772bb344e533fc04,30,46),(0x7bdb00ee4792e11714,31,46),(0x1b67c214fef55add060,31,50),(0x57cfa59c7b0f738518,32,37),(0x3832f959e85bcf0d8,32,44),(0x94c65bac37339c50e14,32,46),(0x27ac159b5c4ce75c250,32,50),(0x8d9639e23b1131cd40c,32,51),(0x3048d97d01f1294628,34,43),(0xbd5cb229d0128b686,35,42),(0xa7a2b1cf503be9f1f4,35,44),(0x273cfd14ef1e9ab766a,35,45),(0x1f8593cd0f540d0ce92,36,37),(0xd8b0b2bc6ad74effc6,36,43),(0x1bbce8364f730eb31b,37,44),(0x2bd51ec92dd0458,38,38),(0x660a0c24e6c9bf36b3,38,39),(0x6ba4b13079eafa5e0,38,45),(0x1bd00d99ec475a0269,38,47),(0xb16c65c9282b8fa14de,39,40),(0x110603885daa89125da2,40,48),(0x460efbc3748a3e39908,40,50),(0x1d7513bb3f57fa302d,42,48),(0x101865c46541c805d4,42,51),(0x136c6878117467d1739,43,45),(0x29c0bc9674e96245df,43,46),(0x2de58944c251a4fe30,43,49),(0x6e5b4a3d75782058,44,44),(0x961b7dc2250864f8d8,44,45),(0x101cb2ab00cda1189e4,44,48),(0x85257fcbd60e116e55,44,50),(0x4e8ae7cfb49b14c2787,45,46),(0x8aa93269e7a1a69dd0,45,49),(0x1808a968cf9abda45dd,47,47),(0xad07f29b4e2ba7b4ff,48,48),(0x6fa8251191a0af90e4f,49,51),(0x4ef6550a29a1bcd228b,51,51)]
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
theorem conclusion : AffineWireTree.Solves t368 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N368

namespace W113Vega13.C12.N373
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t373
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t373.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x34b35,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13002013102]⟩,⟨2,92239,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x130020131012e012706]⟩,⟨2,0x56142,0x101001010021,[.raw 2 0x377ddfd 10 0x12d0201310130012706]⟩,⟨2,21609,0x110201011001,[.raw 2 0x35fdd7d 11 0x137021934012c012a1907]⟩,⟨2,0x21b15,0x110100121100,[.raw 2 0x35df75f 13 0x1937012c012632221909012f02]⟩,⟨2,75996,0x1210010001111,[.raw 2 0x1df7f55 10 0x1310201320130012d06]⟩,⟨2,57445,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013002]⟩,⟨2,11375,0x1001210111000,[.raw 2 0x1f7757f 11 0x134021937012c012a1907]⟩,⟨2,34893,0x110100211100,[.raw 2 0x35dfd5f 13 0x1937012c012632221909013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t373.length) := [(36824,0,0),(73554,0,1),(74453,0,2),(74623,0,3),(74900,0,4),(74108,0,5),(73999,0,6),(74348,0,7),(73484,0,8),(74557,0,9),(73870,0,10),(74352,0,11),(74174,0,12),(36907,1,1),(74841,1,2),(74663,1,3),(74780,1,4),(74092,1,5),(73865,1,6),(74338,1,7),(73408,1,8),(74137,1,9),(73732,1,10),(74396,1,11),(74134,1,12),(37049,2,2),(73734,2,3),(73183,2,4),(74303,2,5),(74222,2,6),(74139,2,7),(74641,2,8),(73660,2,9),(74447,2,10),(73759,2,11),(74095,2,12),(36848,3,3),(73295,3,4),(74261,3,5),(74344,3,6),(73997,3,7),(74819,3,8),(73938,3,9),(74513,3,10),(73793,3,11),(74131,3,12),(41733,3,43),(0x54938,3,45),(0x187a57,3,48),(0xbf305,3,53),(36288,4,4),(74598,4,5),(74477,4,6),(74154,4,7),(75406,4,8),(73817,4,9),(74896,4,10),(73586,4,11),(74408,4,12),(36959,5,5),(74042,5,6),(74018,5,7),(73815,5,8),(74245,5,9),(73892,5,10),(74290,5,11),(74032,5,12),(37110,6,6),(74127,6,7),(74008,6,8),(74384,6,9),(74131,6,10),(74221,6,11),(74019,6,12),(92782,6,29),(0x13d2a3,6,45),(0x85a69,6,48),(36982,7,7),(74168,7,8),(74109,7,9),(74092,7,10),(74028,7,11),(74018,7,12),(36642,8,8),(74625,8,9),(73686,8,10),(74710,8,11),(74012,8,12),(37085,9,9),(74451,9,10),(73857,9,11),(74093,9,12),(36957,10,10),(74330,10,11),(73904,10,12),(0xe9511,10,54),(37121,11,11),(74408,11,12),(37118,12,12),(0xb318c,13,46),(14094,13,54),(0x40dff,13,55),(0x19beb,14,39),(0x2b7a1,14,45),(785,15,55),(9744,16,43),(6060,18,43),(0x18bcf,19,50),(64851,20,48),(3545,22,38),(2013,22,43),(11654,25,50),(7963,28,44),(0x9202f,28,50),(5058,29,38),(9115,29,44),(0x1f3ec,29,55),(18382,30,44),(0x219d6,30,50),(57712,31,50),(6403,32,44),(0x20917,32,50),(0x3faa4,33,50),(0x11044d,34,35),(88827,34,43),(76982,34,44),(63435,35,44),(0x47409d,35,46),(0x24b26c,35,49),(0x28fde6,35,50),(0x20891b,35,52),(0x366453,35,53),(0xf3d5d,36,46),(12910,37,43),(11497,37,44),(0x37cc5,37,48),(1392,38,39),(52271,38,46),(23701,38,48),(858,38,53),(23104,38,54),(4443,38,55),(0x1b3489,39,46),(0xc6290,39,51),(0x17e4e3,40,48),(81328,43,45),(77530,43,46),(23701,43,49),(11275,43,50),(24922,43,51),(1168,43,55),(27499,44,45),(0x1aacf,44,46),(68843,44,48),(570,44,50),(29969,44,55),(0x113def,45,51),(0x9dbd0,45,54),(0x8fee2,45,55),(0xcb4cd,46,47),(0x2a053f,46,48),(0x4616b,46,52),(0x28dd53,46,55),(25208,48,48),(0x8a5c4,48,51),(0x99d04,50,55),(0x13f5af,51,52),(0xbbbcf,52,55),(0x6762e,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19973,![0,1,-1,-1,0,0,-2,-1,0,-3,-2,4,4]),(1039,![3,-7,10,14,-2,-4,21,5,0,28,22,-40,-36]),(49875,![0,1,-1,1,0,0,3,4,1,-2,-4,0,-1]),(1583,![21,20,-20,-21,-40,10,7,-2,31,-13,17,-15,5])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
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
theorem conclusion : AffineWireTree.Solves t373 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N373

namespace W113Vega13.C12.N374
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t374.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,42601,0x1101001210001,[.raw 2 0x177ddfd 12 0x1310130012e022308012702]⟩,⟨2,0x42755,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13002013102]⟩,⟨2,0x1c6ae,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x130020131012e012706]⟩,⟨2,64630,0x1101001010021,[.raw 2 0x177ddfd 10 0x1310130012d06012702]⟩,⟨2,0x47644,0x101001010021,[.raw 2 0x377ddfd 10 0x12d0201310130012706]⟩,⟨2,31953,0x1101201010001,[.raw 2 0x177ddfd 10 0x1310130012e06012702]⟩,⟨2,50873,0x1001010200110,[.raw 2 0x1f77fd7 16 0x13702013601350232012e022402230c]⟩,⟨2,9544,0x111001020011,[.raw 2 0x357dff5 21 0x1350132012d06193719361932012b01263224190d]⟩,⟨2,17779,0x110101211001,[.raw 2 0x35ddd7d 16 0x13601350232012e022402230c013702]⟩,⟨2,64886,0x1000110121100,[.raw 2 0x1fd775f 21 0x193719361932012b01263224190d01350132012d06]⟩,⟨2,15249,0x1210010001111,[.raw 2 0x1df7f55 10 0x1310201320130012d06]⟩,⟨2,3588,0x100101211001,[.raw 2 0x37ddd7d 18 0x1360132012e022402230a01370135013206]⟩,⟨2,17866,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t374.length) := [(26678,0,0),(53714,0,1),(53946,0,2),(54284,0,3),(53624,0,4),(54238,0,5),(54520,0,6),(54595,0,7),(54122,0,8),(54683,0,9),(54061,0,10),(54180,0,11),(54332,0,12),(26832,1,1),(53242,1,2),(54232,1,3),(54368,1,4),(54054,1,5),(55054,1,6),(53443,1,7),(54218,1,8),(54823,1,9),(53647,1,10),(54828,1,11),(53810,1,12),(27062,2,2),(54240,2,3),(54436,2,4),(54298,2,5),(53478,2,6),(53923,2,7),(54216,2,8),(54039,2,9),(54977,2,10),(53886,2,11),(54094,2,12),(27255,3,3),(54114,3,4),(53802,3,5),(53584,3,6),(54797,3,7),(53608,3,8),(54197,3,9),(53291,3,10),(53380,3,11),(54788,3,12),(56824,3,44),(26676,4,4),(54214,4,5),(53536,4,6),(54489,4,7),(54004,4,8),(53987,4,9),(54549,4,10),(53842,4,11),(54418,4,12),(26977,5,5),(53971,5,6),(54159,5,7),(54067,5,8),(53531,5,9),(53886,5,10),(53940,5,11),(53926,5,12),(27392,6,6),(52583,6,7),(54189,6,8),(54299,6,9),(54399,6,10),(54384,6,11),(52712,6,12),(0x1bc0b,6,38),(0x1c7ef9,6,39),(16022,6,44),(0x4c1932,6,45),(0x102392,6,52),(27317,7,7),(53621,7,8),(54384,7,9),(54482,7,10),(53037,7,11),(55107,7,12),(27130,8,8),(53545,8,9),(54310,8,10),(54180,8,11),(53454,8,12),(27128,9,9),(52764,9,10),(53513,9,11),(54163,9,12),(0x103b62,9,35),(26825,10,10),(53973,10,11),(53403,10,12),(0x6c326f,10,35),(0x15b67a,10,54),(27409,11,11),(53334,11,12),(0x23265,11,43),(27844,12,12),(8675,13,43),(97775,13,46),(18715,14,43),(15225,14,53),(5099,17,43),(27302,18,43),(601,21,38),(67299,21,52),(81182,21,53),(2307,22,43),(0x787f1,22,48),(9092,26,43),(1507,29,43),(3279,31,38),(49676,32,45),(0xf0f71,32,46),(5134,33,43),(0x2b49db,34,35),(75137,35,38),(90282,35,44),(0x7a3a3,35,45),(0x374110,35,46),(0x4daec5,35,49),(0x238b70,35,50),(0x317547,35,52),(0xc863d,35,55),(63052,36,44),(0x27d26f,36,46),(0x105df8,36,48),(0x4206d0,36,50),(1859,38,38),(201,38,40),(1548,38,44),(48054,38,46),(46011,38,54),(0x1a731,39,40),(0xc7da8,39,46),(0x29d8e,39,48),(0x3ec26,39,50),(69571,39,51),(0x89eb0,40,48),(19211,40,52),(509,43,43),(771,43,44),(48359,43,45),(1144,43,49),(16891,44,48),(2598,44,50),(15659,44,51),(2980,44,52),(31985,44,55),(0x38afc,45,54),(0x1e7da3,46,47),(0x9bf75,46,48),(0x887cc,46,52),(0x348e1,46,53),(0xcba4e,48,48),(0x88221,48,51),(0x2deef,48,53),(43216,48,54),(0x30deb,50,51),(93912,50,54),(0x19949,51,52),(0x3d6d2,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1491,![11,-9,11,9,-7,-1,22,14,2,21,12,-40,-29]),(265,![8,-1,-24,12,-5,11,-23,-27,-1,23,40,-1,3]),(1582,![2,23,-8,-22,-10,-3,32,-36,9,-5,2,22,-40]),(581,![15,40,-21,18,-14,-14,5,-3,-21,33,-38,-8,14])]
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
theorem conclusion : AffineWireTree.Solves t374 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N374

namespace W113Vega13.C12.N376
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t376.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x861d08ab9ede1adbebe4,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13002013102]⟩,⟨2,0xbfa0dcf93905e1066218,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x130020131012e012706]⟩,⟨2,0x8edd4a5f9075e0213ee4,0x1001101210000,[.raw 2 0x1f5ddff 32 0x1300202de324b3102de2d102b012a04a6235a1f3c1e0196160a126e1005bc17]⟩,⟨2,0x65037dda38e929445ca8,0x1001101211000,[.raw 2 0x1f5dd7f 37 0x130020304048d3632337d3102932d082c102b032a062906a0236e1f141d6e16501006a01b]⟩,⟨2,0x55275f58ec953a778fd0,0x1101001210001,[.raw 2 0x177ddfd 12 0x1310130012e022308012702]⟩,⟨2,0x1389fedfd5e4e9d0e2a68,0x101001010021,[.raw 2 0x377ddfd 10 0x12d0201310130012706]⟩,⟨2,0x374f71910e5cdb70d0b5c,0x1101001010021,[.raw 2 0x177ddfd 10 0x1310130012d06012702]⟩,⟨2,0x6393704698a646a065a8,0x110101011002,[.raw 2 0x35ddd7f 27 0x13702323619344b334b3132304b2e042c012b32230a181e167d17]⟩,⟨2,0x4cf6ec6cc45970706568,0x110201011001,[.raw 2 0x35fdd7d 11 0x137021934012c012a1907]⟩,⟨2,0x167bfd1bd8f47bb7384a4,0x1101201010001,[.raw 2 0x177ddfd 10 0x1310130012e06012702]⟩,⟨2,0x1c061917e9cf8137f23a4,0x1210010001111,[.raw 2 0x1df7f55 10 0x1310201320130012d06]⟩,⟨2,0x37112f489379e84a226a0,0x110100121100,[.raw 2 0x35df75f 13 0x1937012c012632221909012f02]⟩,⟨2,0xcc5e853d8eddfd2abcd4,0x1001010100112,[.raw 2 0x1f777d7 27 0x323619344b334b3132304b2e042c012b32230a181e167d17013702]⟩,⟨2,0x2c878e135dadcf1ec4bdc,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013002]⟩,⟨2,0xd28046ce3cf1416cb4e8,0x110210001111,[.raw 2 0x35f7f55 10 0x131012e012706013002]⟩,⟨2,0x24c0c11a8e6017988994,0x1001010120110,[.raw 2 0x1f777d7 21 0xd2c0729012602ac230a1a78183c0d02c50f013702]⟩,⟨2,0x2af23513dd4c013533fc,0x1001210100110,[.raw 2 0x1f777d7 11 0x1934012c012a1907013702]⟩,⟨2,0xa26a48092877a32d07ac,0x201001010011,[.raw 2 0x3f7ddf5 10 0x12d0201320131013006]⟩,⟨2,0x436b713d8cf9e310ec68,0x1210110101100,[.raw 2 0x1dd775f 10 0x1320131013006012d02]⟩,⟨2,0x213fa29544ac0be80730,0x110120101100,[.raw 2 0x35df75f 6 0x13202012f02]⟩,⟨2,0x4de3307c0590ef9c104,0x1001210111000,[.raw 2 0x1f7757f 11 0x134021937012c012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t376.length) := [(0x368ce14151e3d97eb1a80,3,13),(0x694ba14a1ca0ffb49774a,3,38),(0x17c5e5a491045198bf130,11,43),(0x114add6c383ad2ae20410,13,14),(0x4c9740dcbc8360ff76c90,13,46),(0x16227e6f616bab1cec7d8,13,49),(0x1ba192bff9ab74ed45710,14,35),(0x16efd0025a33697bf398,14,38),(0x495fa2f86860bbf8c3b38,14,45),(0x72e61682fc4ea5dc9a0b4,14,52),(0x35eedde686e1bd6e481e8,14,53),(0x1f3fc7a385f0b44f4cf60,15,54),(0xa61e4e96e29724758f8,16,43),(0x1447dc542cbdd775bfb8,16,44),(0x9cc1dc36b53eb4986a920,16,49),(0x2b608f07dcb60264a818,17,44),(0x295eff21fcf22b02f01d4,18,45),(0x43e258aa8ad13e93b6c04,18,48),(0x30119dcde14e85094cd2c,18,54),(0x18a7e8226f471708d78c,20,44),(0x3b1f0ff3c5e353a8b5d8,22,22),(0x2098219cf88c0edce3b20,22,35),(0x73116dace07bae476dc7c,22,53),(0x7eba306ecc4dc7603ea98,22,54),(0xc653bde7f490406e3804c,24,48),(0x85eefadfd2c293f4ca5b8,25,46),(0x4e4617faee02440eddcb8,25,51),(0xa52619719b5e76453550,27,35),(0x397afeaa9dffcd52f0f08,27,55),(0x48e243e840eea9b7beae0,28,35),(0xec0109ceb753871c3d8,28,44),(0x3da6e66f9d582b37899f8,29,55),(0x39a2ea972eba09a3c5d20,30,46),(0x5b4460a8a580ffc50264,30,55),(0x81c746c1ce1985c461e1c,31,39),(0x9a0cd5af7e9391c5d49f0,31,45),(0x838e03e5094585d5b6cd4,31,54),(0x44b3f2a26bd652f387670,32,45),(0x8f503efbafc8fdce541dc,32,46),(0x627dde2d300db361d7db4,32,54),(0x1d6614c2efc13045a3e4,34,44),(0xfb4305e7a3a82ebdb6da,35,38),(0xe99742691b69b1d40874,35,43),(0x19f1f44034b9c8c95a968,35,44),(0xc552a8d58d8ce86a4278,36,43),(0x7c9700f8324e6eec47de,37,44),(0x2be0e20272cdc55dc8c,38,38),(0x2f390dd2aadd40cb8c0f,38,39),(0x77ba3b15bc30a5c5360,38,43),(0x1a12eecb69033877032f,38,44),(0xd8d8ead0e50be82c35ed,38,47),(0x1fc0b1c87eee6cd3c6518,38,50),(0xd3e102a39d1ac48652ef,38,53),(0x69a107c73c9ebd674900,38,55),(0xf13db40b6197c238585ba,39,51),(0xb1b6c15a00c6bacb888,41,44),(0x255fd40c43cef3b3e82,42,44),(0x94ecfbfa51c3ac05d7e8,42,54),(0x1e45137523051cddde8a6,43,45),(0x16d1a1c38cef064c64c78,43,48),(0x2a2c9209f184f2f03c356,43,49),(0x1465e21cba03210aeb6ac,43,52),(0x687fb4665255816db420,43,54),(0xe1ad017ab75515fc51e,44,44),(0x7223a6441254fe7fe73a,44,45),(0x22c3e11a33048a542da6c,45,51),(0x15baa6fc2ea0ad63a696a6,46,53),(0xb5e3deac75ec2d190a348,47,51),(0x89f68be16345bc9eb01ac,49,49),(0x6ba74df8d61b4f7f1cef2,50,53),(0xdeb3dc86b3899b697c50a,51,52)]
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
theorem conclusion : AffineWireTree.Solves t376 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N376

namespace W113Vega13.C12.N377
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t377
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t377.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x50992,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13002013102]⟩,⟨2,63007,0x1101001210001,[.raw 2 0x177ddfd 12 0x1310130012e022308012702]⟩,⟨2,30522,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013002]⟩,⟨2,81888,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x130020131012e012706]⟩,⟨2,15073,0x1210010001111,[.raw 2 0x1df7f55 10 0x1310201320130012d06]⟩,⟨2,18375,0x1101001010021,[.raw 2 0x177ddfd 10 0x1310130012d06012702]⟩,⟨2,0x5da4b,0x101001010021,[.raw 2 0x377ddfd 10 0x12d0201310130012706]⟩,⟨2,4814,0x1001010100120,[.raw 2 0x1f777df 14 0x1370201350132012d022402030a]⟩,⟨2,38607,0x1001010200110,[.raw 2 0x1f77fd7 16 0x1370201350132012e0224022302030c]⟩,⟨2,17836,0x1000110121100,[.raw 2 0x1fd775f 19 0x1937012b012632243203190b01350132012d06]⟩,⟨2,7555,0x1010110121100,[.raw 2 0x1dd775f 15 0x19311930012b19270126190b012d02]⟩,⟨2,8630,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1310130012d06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t377.length) := [(36376,0,0),(71812,0,1),(71321,0,2),(72878,0,3),(72184,0,4),(72854,0,5),(72712,0,6),(72823,0,7),(72846,0,8),(72733,0,9),(72720,0,10),(72746,0,11),(72740,0,12),(36279,1,1),(72259,1,2),(73744,1,3),(71416,1,4),(72625,1,5),(72344,1,6),(72949,1,7),(72765,1,8),(72717,1,9),(72990,1,10),(72762,1,11),(73004,1,12),(36570,2,2),(72819,2,3),(72113,2,4),(72578,2,5),(72448,2,6),(72648,2,7),(72682,2,8),(72534,2,9),(72727,2,10),(72709,2,11),(72587,2,12),(35472,3,3),(72264,3,4),(72115,3,5),(72787,3,6),(71687,3,7),(72045,3,8),(72205,3,9),(72000,3,10),(72342,3,11),(71738,3,12),(0x1ae789,3,39),(0x28984,3,43),(0x1038bb,3,54),(36559,4,4),(72579,4,5),(73131,4,6),(72395,4,7),(72565,4,8),(72767,4,9),(72628,4,10),(72894,4,11),(72454,4,12),(36260,5,5),(71943,5,6),(72484,5,7),(72463,5,8),(72157,5,9),(72106,5,10),(72022,5,11),(72325,5,12),(36332,6,6),(72187,6,7),(71957,6,8),(72599,6,9),(72575,6,10),(72479,6,11),(72546,6,12),(0xc2d45,6,32),(77542,6,39),(10188,6,44),(0x33c3e3,6,45),(0x27856f,6,52),(0xf2ea2,6,53),(0x8b872,6,54),(36150,7,7),(72426,7,8),(72132,7,9),(72057,7,10),(72109,7,11),(72093,7,12),(36208,8,8),(72097,8,9),(72078,8,10),(71984,8,11),(72253,8,12),(36214,9,9),(72343,9,10),(72397,9,11),(72301,9,12),(0x6712aa,9,35),(36151,10,10),(72368,10,11),(72158,10,12),(36167,11,11),(72332,11,12),(0x1e085,11,43),(36048,12,12),(39697,12,43),(0x5553f,12,54),(66725,13,46),(0x2bc98,14,52),(5883,14,53),(95861,15,35),(17461,16,35),(904,21,44),(12035,21,53),(54922,22,48),(1044,23,44),(3097,25,44),(0x2372d,29,35),(4328,31,32),(23678,32,39),(1463,32,43),(0x420c1,32,45),(0xe271e,32,46),(0x200de,32,51),(64993,32,54),(0x73b1e,34,35),(0x216fe,34,43),(69028,35,43),(51398,35,44),(0xc704a,35,45),(0xeb03c,35,46),(0x5496a8,35,49),(0x20494,35,50),(0x2d3638,35,52),(0x364624,35,54),(0x230a19,36,46),(0x31faad,36,54),(947,38,38),(3551,38,43),(831,38,44),(19411,38,46),(7158,38,48),(21544,38,53),(10993,39,44),(0x107a22,39,46),(6148,40,44),(0x1cee8a,40,48),(6232,40,53),(739,43,44),(66583,43,45),(93641,43,46),(71790,43,49),(64564,43,53),(21656,44,48),(16281,44,51),(7306,44,54),(30496,45,47),(0x50ea9,45,54),(0x306009,46,47),(0x25bf4,46,53),(0x4079d,46,54),(0x4d140,48,48),(0x74c9a,48,50),(41695,48,54),(0x9489e,51,52),(0xcddad,51,53),(0xdb0e7,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2aba2,![1,-1,1,0,0,0,2,2,0,2,2,-4,-3]),(68262,![1,0,-3,0,-1,2,-1,-3,2,0,4,0,-1]),(20815,![2,0,-3,3,-1,1,2,1,1,0,-4,2,-3]),(1691,![5,-4,3,-12,-17,27,-40,23,26,-20,-18,-24,-2]),(992,![4,30,4,-40,-16,-1,12,-15,-2,-4,-10,2,-17])]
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
theorem conclusion : AffineWireTree.Solves t377 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N377

namespace W113Vega13.C12.N379
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t379.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4f18240640dcdd1e3e8,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13602013102]⟩,⟨2,0xa29d4764c4027988f14,0x201101110000,[.raw 2 0x3f5d5ff 10 0x1320130012d06013102]⟩,⟨2,0x14d5a6655e8739ac8a04,0x1001101210000,[.raw 2 0x1f5ddff 33 0x130020196354b3201c831642d0b2b012a02de23641e321d0a1c6416141003db19]⟩,⟨2,0x12b64be7a52f909bf9f4,0x1101001010021,[.raw 2 0x177ddfd 10 0x1310130012d06012702]⟩,⟨2,0x15170ea14dda415f2040,0x101001010021,[.raw 2 0x377ddfd 10 0x12d0201310130012706]⟩,⟨2,0xd24dfa0ae76f77100d8,0x101201010001,[.raw 2 0x377ddfd 10 0x12e0201310130012706]⟩,⟨2,0x6d1b82918fe90043a38,0x1101201010001,[.raw 2 0x177ddfd 10 0x1310130012e06012702]⟩,⟨2,0x651f445b70d3a54f78c,0x1110010020111,[.raw 2 0x15f7fd5 28 0x102c202b03291e211e1a01a01001be0f01be0e01a00d06eb13013602]⟩,⟨2,0x170168f73e5a535a832c,0x1101121000,[.raw 2 0x3f5d77f 28 0x13602102c202b03291e211e1a01a01001be0f01be0e01a00d06eb13]⟩,⟨2,0x9cc92f96de4a11899c,0x1101001210001,[.raw 2 0x177ddfd 12 0x1310130012e022308012702]⟩,⟨2,0x1773627b2085085dde8,0x201001010011,[.raw 2 0x3f7ddf5 10 0x12d0201320131013006]⟩,⟨2,0x2362167dac369ba8f10,0x1010110101120,[.raw 2 0x1dd775f 10 0x1310130012706012d02]⟩,⟨2,0x6716a26f6f38dd8928c,0x1210110101100,[.raw 2 0x1dd775f 10 0x1320131013006012d02]⟩,⟨2,0x27f5f64ac6467e15998,0x100120101100,[.raw 2 0x37df75f 8 0x13502012f020a04]⟩,⟨2,0x10ab60e1d9bc0e5a9964,0x110120101100,[.raw 2 0x35df75f 6 0x13202012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t379.length) := [(0xfbb96dcbe5bcb6a1200,6,24),(0x1672afbaa41ff8dd589c,6,38),(0x54c1f965b13c4d58b35c,10,14),(0x1f0f94be0410dd54ec0,10,38),(0x2e8517cd130d75779218,13,14),(0x4088fcdb895df3368ae,13,43),(0x188a5ab4339e4df0c0,13,44),(0x145443ebd156ee4a2afa,13,54),(0x7182a34b7f58e92a1f8,14,14),(0x838af9800711d6611bc,14,21),(0x8cca587d395f44e9228,14,22),(0x43bd53b7ce6939f1c02,14,38),(0x38c67449318776cefae,14,43),(0x54399d4b792854a458a,14,44),(0x5171deb720a5de240db2,14,54),(0x70a24d3bd5d5197e44,15,43),(0x47c5c03b17b5afc11800,15,49),(0x252f443163fda57c182c,16,32),(0x52f464f07210f1335fac,16,36),(0x4164ab78b5d362747e7a,16,49),(0x484a1cb87f62e9786454,16,53),(0x24f132d62b16a5d3e95,17,43),(0x18f135a84c4bc09cd20,18,36),(0x49aea05b541a78deef6,18,43),(0x174424a30333c0a5d9c,18,44),(0x8d07735f37b9b26e7c0,18,49),(0x27bcc39d01503b96d2b0,19,35),(0x1e5859df5a687d62c1,19,43),(0xd6c91feae61c2fd70a0,20,21),(0x82f89680c6ab6773b88,20,35),(0x1ce0f8de43d6c389a780,20,48),(0x902f15d8d8eda0892dc,20,51),(0x35585c491d2882c65c,21,44),(0x1913a9b913454aca8c58,21,53),(0x7553359c2f62bd7c260,21,54),(0xae3eeed95a7de7c678,22,22),(0x36c275e64989192bcaa0,22,35),(0xeb76b6f891e9e0d70,23,44),(0x1321e0b6d82f1a3a3368,23,48),(0x97c076b230f95ca1d030,24,35),(0xba925f9911783c7adbc,24,48),(0x13c201672cafec88ebc,25,44),(0x12f42e38428c52f4f022,25,54),(0x2c7e1168e134eb7a140,26,43),(0x2b62fe60fe994d9dd23,27,43),(0x5126d910e1f1b4b126c,27,51),(0x111967c6c8e1f629ca3,28,43),(0x90d5647b052bbedff68,29,31),(0x29f4110678e3a9c038f8,29,32),(0x3d90f2fd4fc2e0362840,29,35),(0x8554b793d68ef4008,29,44),(0x1f6f45196580a3bdc470,29,51),(0x1c0f4a005264dc1746d,30,43),(0x10aa938dd4b2eaf49680,31,31),(0x876fec57d73f6d0c1c4,31,46),(0x8373d1eecdc8e38767c,31,47),(0xac7af4f86d0304818b0,31,48),(0x160d1d69e8a66d6650c,32,44),(0x6d7c8aedf0aba955df68,32,46),(0x238042c953f3a071df6c,32,52),(0x3170e58100a5236ae178,32,53),(0x97ed2dbd0937c5c1ef,33,43),(0x16e17d094f298b9c02c,33,44),(0x333c92feeb5d0cd4c,35,41),(0x4539aca2a68dd86a218,36,42),(0x1b926fe19d5dfd1aca,38,38),(0x77c35d236c52b161a2,38,43),(0x240c6153848fb0719e,38,44),(0x96f91a0efabb8807c81,38,54),(0x3707de2bdc7fa73be42,42,53),(0x2bb0c3193be26afcf6,43,43),(0x1109f119ae6847c9ed6,44,48),(0x1b174831496f6494813,44,54),(0x562efad507e114d75bc,45,45),(0x4ddf845556daffcaa28c,46,51),(0x14b50cfec59859a08070,51,53),(0x8069a121818447068d4,53,53)]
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
theorem conclusion : AffineWireTree.Solves t379 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N379

namespace W113Vega13.C12.N381
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t381
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t381.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x7ad0bfd45cfce5119cf132,0x2001100111000,[.raw 2 0x3f5f57f 8 0x137020136020604]⟩,⟨2,0xccc594c997b0e8ab5df548,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13702492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x4b842478b996ba75378574,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13002013102]⟩,⟨2,0x10b09711dcb28168fe32a3c,0x100100121100,[.raw 2 0x37df75f 31 0x5f371e36018235412d042c042b26200e1c0e110e100e0f01e617012f020a04]⟩,⟨2,0x676f59aca6b0ead0ead77a,0x110100121100,[.raw 2 0x35df75f 26 0x1c837643601c8320b2c042b5020461c1e0f280d02f713012f02]⟩,⟨2,0x7276f52e57b95c5d3022c6,0x1101000210001,[.raw 2 0x177fdfd 14 0x1370136012e0223080127020604]⟩,⟨2,0x12e433bcc9f1f2fc6f2506,0x2110010000111,[.raw 2 0x35f7fd5 8 0x136020130020304]⟩,⟨2,0x836bba8c43717f3ff99bde,0x1210010000111,[.raw 2 0x1df7fd5 12 0x1360201320130012d020308]⟩,⟨2,0x1e92d84c34c633532b2666,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13602012c192801261907]⟩,⟨2,0x7097d6d78311dfadb9004,0x201100111000,[.raw 2 0x3f5f57f 12 0x1370132012d060136020604]⟩,⟨2,0x5bcbd4e33d84e4dad47c2,0x101001010021,[.raw 2 0x377ddfd 10 0x12d0201310130012706]⟩,⟨2,0xa0fc0b675316181b13ccfa,0x1101001010021,[.raw 2 0x177ddfd 10 0x1310130012d06012702]⟩,⟨2,0xa4580142e0dbb33e50b15a,0x1101000010021,[.raw 2 0x177fdfd 12 0x1370136012d060127020604]⟩,⟨2,0x28bed03de92f011b580ef6,0x1101201010001,[.raw 2 0x177ddfd 10 0x1310130012e06012702]⟩,⟨2,0x1c382d8d2202bd41959728,0x100100211100,[.raw 2 0x37dfd5f 31 0x5f371e36018235412d042c042b26200e1c0e110e100e0f01e6170133020a04]⟩,⟨2,0x4430d35936740be7232b54,0x1201000010011,[.raw 2 0x1f7fdf5 12 0x1370136012d060132020604]⟩,⟨2,0x54a0b266401b1744c4448c,0x201001011011,[.raw 2 0x3f7dd75 12 0x12d02030401360132013006]⟩,⟨2,0x607467659f8cf959c4d58,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013702]⟩,⟨2,0x294920594ed7afca641a40,0x200110101100,[.raw 2 0x3fd775f 12 0x1350201310130012d020a08]⟩,⟨2,0x6773f04113f3f30e7e5cb4,0x110210001111,[.raw 2 0x35f7f55 28 0x5f356431042b2a1f281d021c021b021a02182614041001cd17013002]⟩,⟨2,0x298eb17aa4363b46a4dc2,0x1011011200011,[.raw 2 0x1d75ff5 31 0x133020a045f371e36018235412d042c042b26200e1c0e110e100e0f01e617]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t381.length) := [(0x949763975e5c791afeb6d4,13,14),(0x2883a33478891a72f2fa5a,13,43),(0x87275d8f549d3c0cd21cc2,13,45),(0x1320cd0739814095d68718,14,38),(0x1234f4815b88309e91b2c4,14,44),(0x31205805ba9c8ffdff86892,14,45),(0x6d58c64d04976084ca706,15,43),(0xed2704395fa542fe8921bc,15,49),(0x18b7491b4b96d5f743290a,15,53),(0x18b7491b4b96d5f743290a,15,55),(0xf13f94527ecb4975c263e,16,43),(0x128bdd13e79112d7f88297a,16,49),(0x86847cdcc9e6aff75a77f8,17,32),(0x44eaba5468bf957cc61966,18,43),(0x1412026c36c4aaf6dd97fe,18,44),(0xc1d23ea8b53074448f149c,19,55),(0xdf5b2352b8d568e7d3f2b8,20,21),(0x4334f8538f2991be8c1ca8,21,22),(0x19690917ca77a3872e580,21,27),(0x49ce7e420f9402a1a2b668,22,25),(0x1534482a8ac5a682d42a8,22,38),(0x1b5ed9332873fdd1d33aaa,22,43),(0x2472eb0a6a7ada2b746ef0,23,25),(0x5f13b3b41cdd79cff93684,23,48),(0x98c9487aa65f20583104ae,23,51),(0x19a8c663973e30ea9f7e8c,24,32),(0x7b6d6ea433a009d91d7a6,24,43),(0x7e7d59e14d4816910a0432,25,55),(0x56c9ac2852fd26ff913078,27,32),(0x273c4ca0c766cfea330c438,27,35),(0xd72f8862aabe67cc42e908,28,32),(0x94f457c9c0a10c5e7a86,28,44),(0x70460f704c074dad8c1390,29,29),(0x1b77df791d800fe9e53c60,29,43),(0xbc2bf4dda87a23d9d58fec,30,31),(0x175f97d2b235a3180b750a,31,41),(0xf48304b304fc7e5b870b44,31,50),(0x1679c5d71accb2308286e88,31,53),(0xc9f12050c0fe17e9acda4,32,38),(0x1d72980310efc487efbfd8,32,44),(0x7e0ee94f683db9c7060c10,32,46),(0xe91b05d267e3bc1652bc6e,32,53),(0x17a9b969cdc84f2033e98,33,35),(0x29b337baebd64c0bed6014,33,53),(0x25867dcd604933dfa9e8e6,35,38),(0x38e11b04713edbb432f888,35,44),(0x3601c389ae7194aa5cf5,38,38),(0x37e1e315cc80f0c15ecfa,38,43),(0x18de176ac2810bfee8887c,38,53),(0x9169246768521d1c01b2e,38,54),(0x4a388dea59545d53f0dd05,38,55),(0x19ea69e24f1f1d9cbac7f5,39,42),(0x197c5f6200974a5a0e9424,40,41),(0x4e203640a43ddf40aa14,41,43),(0x116deadbc27554a408067b,41,51),(0x3f684ac148c7d67714412,41,55),(0x1576a26ac8181a74254b6,42,44),(0xafe3c7f60ea9af5f99bd8,42,48),(0xec72bb2ba3ffdc8574a8f,42,50),(0x982cff1ca7e97bb347a2b,42,53),(0xce51a4103095da0503988,42,55),(0x3283ae1538f8851c59b9aa,43,45),(0x585bddbeedb4efa136c534,43,53),(0x5cc0c7bba891c6d7cfa304,43,54),(0xd18df8540c1f828839b38,43,55),(0x1725a4263a5cd5db86837,44,44),(0x29876781bb7ed3a030c61b,44,46),(0x48093c9e64e46e2eadbc0b,44,53),(0x1a5f026b0628e6243f0172,44,54),(0x4d76b4ea59a75a12de050f,44,55),(0x2f01ffb8651cd9183274714,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 111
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
theorem conclusion : AffineWireTree.Solves t381 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N381

namespace W113Vega13.C12.N382
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t382.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x55dd87719b32fe37e8,0x1101201010001,[.raw 2 0x177ddfd 10 0x1310130012e06012702]⟩,⟨2,0x720efb7e09d0bba4e8,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13002013102]⟩,⟨2,0xe0abd5c3f96187bbe0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x130020137020304]⟩,⟨2,0x207e0f31fadf5a3c14,0x1001101210000,[.raw 2 0x1f5ddff 29 0x13002053605350f320531142d012b1e23041f061e021c0a1606102d19]⟩,⟨2,0x210c254e6f28a25c488,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13602012802]⟩,⟨2,0x33daf51522861c44088,0x101001010021,[.raw 2 0x377ddfd 10 0x12d0201310130012706]⟩,⟨2,0x9c189ffd3f9299bde8,0x1101001010021,[.raw 2 0x177ddfd 10 0x1310130012d06012702]⟩,⟨2,0x19f9060dbe794256f4,0x101201010001,[.raw 2 0x377ddfd 10 0x12e0201310130012706]⟩,⟨2,0x10bb73d465271c132b0,0x1010210100110,[.raw 2 0x1df77d7 12 0x1360130012706012e020304]⟩,⟨2,0x1bc08975365b2ffe88,0x1010210101110,[.raw 2 0x1df7757 10 0x1310130012706012e02]⟩,⟨2,0x1d25a90c1a4f7d8ec54,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13402013702]⟩,⟨2,0x4d31efdb92a6652fec,0x1010110121100,[.raw 2 0x1dd775f 15 0x19311930012b19270126190b012d02]⟩,⟨2,0x2582441a7299c8636c,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1310130012d06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t382.length) := [(0x896eefe4a652989fa20,3,13),(0x7e6b14011904da20200,3,15),(0x11d37ca5f86866f5478,3,16),(0x3841d806a63eed6d620,3,18),(0x139f84b32f489c04f70,3,19),(0x26717ea4ac2163dbec0,3,33),(0x4289a9ec90c566d650,3,43),(0x2c26b49ed77dca7a790,10,21),(0x4d1720a77a25afb2ea0,10,27),(0x3efa31af87526922d00,10,31),(0x1550d5177f68f942c0,10,38),(0x3d11a6535938412e78c,10,39),(0x1b0a892f46db3a6f880,10,43),(0xd8c227347f378b9ff40,10,50),(0x9ab5a77bfe85f0703a8,10,53),(0x1702d2bcac12c8c6a7c,12,44),(0x1baeba339c4219ee1b0,13,35),(0x677092f68b2054a547c,13,48),(0x8aefe89fa3c853fa0a6,14,35),(0x180a69326d1f2d8710,14,38),(0x1488a524d9ee5b898c,14,44),(0x3c57719597eb6fa71b0,14,47),(0x3d040e2a75a15df90d6,16,35),(0x2a7709770753e92588,16,36),(0x7f9eb7223eab7d8ce24,16,48),(0x9cd5260decc908aa028,18,35),(0x53339af2d960c72f1f0,18,36),(0x5dc141c110f60a13f78,18,48),(0x29ff3969b94dc5bff98,22,35),(0x1dfb8631450f60037c,22,38),(0x42d764d992218657c,22,43),(0xf3be7df02ec3e38b0,22,44),(0x3ed714a5a77ae058db8,22,47),(0x7f60fbb744397bc19f8,24,35),(0x5971884079a8037a34c,24,48),(0x109e436b35c34403f8,26,35),(0x11c1d2f10a68062b38,29,32),(0x2b091da06ca9fa00390,29,35),(0xe120656be166480b78,29,55),(0x9d068700dfb1fb162fc,32,45),(0x16ae77d94cdf695d3f8,32,46),(0x15a3a7a0b41a02f30e4,32,53),(0x9b093a14d5a6836534,34,43),(0x188d3b05a147495b8c,35,42),(0x6728f8fd4ffa9bf0a7,35,43),(0xf6827de26d13e5ace8c,35,53),(0xf9828a0a439a2fc4bfd,35,54),(0x22e0984c5185b0ac2c1c,36,53),(0x6d8b41678c33cb5fa,38,38),(0xaf13ab370046a4fd4,38,43),(0x4bfdd13deec37e942,38,44),(0x1713dbbd77e15f4890,38,47),(0x16d906c7c373643436,38,55),(0x6858d8d4b7c00261614,39,40),(0x14ab48150717aaf01b4,39,46),(0x2585f1a3db35140235e,39,55),(0x6af23af5b69c0a26,43,43),(0x12523c60dbc4c86202e,43,45),(0xff22506b30f0ec7396,43,46),(0x18c2bddf89dbe90c3b0,43,48),(0x1b443d676e83ad50700,43,49),(0xb4881672f7bc373e9c,43,52),(0xb93188d5f145ecb6,44,44),(0x32d07a8e1d5538f828,44,45),(0x2f75c0ae717695cee0,44,48),(0x61c6a36d46c52e7936,44,52),(0x1f6bf8d5067c4fdd2e,44,53),(0xdc9b37bf5c71f4512c,44,54),(0x489bea4656f34485554,45,45),(0x206277b02c8958438c4,45,47),(0x3523e915fc06e3eabb2,46,47),(0xaac2612fe27263e392,47,47),(0x3aa96cdadc007c23f6c,47,51),(0x84d17076d8c586ee8f6,49,49),(0x8ab9dce7a4b95eb483c,49,53),(0x372ead7bbf4bbaccaf2,51,52),(0x3248a160054c445b286,53,54),(0x2a617882c3637e978f2,54,54)]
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
theorem conclusion : AffineWireTree.Solves t382 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N382

namespace W113Vega13.C12.N383
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t383.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x210a9229e5bf302aa3de,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x527670eae93b6a48e0,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xdf235019ac990a6ea52,0x101001020011,[.raw 2 0x377dff5 13 0x12d02012b19270126320c1909]⟩,⟨2,0xd12132be762cf17cee8,0x201001010011,[.raw 2 0x3f7ddf5 8 0x12d020132020c04]⟩,⟨2,0xbe04659140b7d29babc,0x110120101100,[.raw 2 0x35df75f 6 0x13202012f02]⟩,⟨2,0x91f394e3b8f7a8832a,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x51a5055b48f2296fa70,0x1101201010001,[.raw 2 0x177ddfd 8 0x12e020c04012702]⟩,⟨2,0x32e276d84ea186d9000,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013402]⟩,⟨2,0xcd5eeeea32bae5d9278,0x1210010001111,[.raw 2 0x1df7f55 10 0x1310201320130012d06]⟩,⟨2,0x5ef88ab67b7c7b58618,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13002030401340132012f06]⟩,⟨2,0x85ebafc386f42d41d6,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04012d02]⟩,⟨2,0xeda0c344b249283f6be,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013002]⟩,⟨2,0x165f9fe1c43c5c02d06,0x110010200111,[.raw 2 0x35f7fd5 39 0x1e13401e13305ee326431642d112c112b042a0a2902ac2301fa222816460d05ee1b0130020304]⟩,⟨2,0x26e9c6471a4f0d2da2a,0x110001000211,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t383.length) := [(0x498c8f61b369ac1ca94,3,28),(0x1a1960211f06bd28ccb4,3,32),(0x1b36557b15a7b84f6036,3,38),(0x8f353ed700e558e2a68,3,41),(0x2f1e065e8bce6ece66,3,42),(0x41e623d333153427daa8,10,22),(0x3fefeb24deb2e7a7a7e8,10,27),(0x7a4e5b4d3735134a560,10,38),(0x189ddf1f3ce3edb4aec,13,43),(0x1b6c7eb375870e74b03e,13,46),(0x2b07ea08cc1928f5757a,13,52),(0xa6b8a199d2a236d8aea,14,39),(0x6812d4eaa719ed4ad6,14,43),(0xed2109b03cd01cf9514,16,16),(0x17bf855d31c7cc8fa2e4,16,36),(0x192a94648df7df4cb458,16,49),(0x1268f040df4fd8ca809c,16,50),(0x13cb15cccabf496b9d94,16,52),(0x6114c6f6dc86e81915c,17,45),(0x1b8f17e7c2c4c9ae7090,18,35),(0xfdd32bf1f539fb94b00,18,36),(0xd0b8636f30bdf9729e,18,43),(0x216f43e0538218552f56,18,48),(0x6ede474710d563dfa78,20,22),(0x1b7ca2d34c67eea82a68,20,48),(0x102c11f9af2d6671aa4,22,29),(0x12dd536ebf8d87858b4,22,38),(0x1a866b861b2e901837bc,22,39),(0x9ca9b0b2360220fb34,22,44),(0x4db4f6bbbabcb2ea1864,22,47),(0x4ce4050387cb69c545e,22,48),(0x177dbf10ae4b254a0a1e,23,45),(0x8440942bae0e6527b4,24,43),(0x43acf95b9a26bdc1e026,24,48),(0x3c8581dd4ff39a1275f6,24,52),(0x410fa780542ababedc26,25,46),(0x290ad5760b153ffd93b2,25,51),(0x610a43f4ad3b5df930,26,52),(0xa437beb11ffcee6a430,29,40),(0x2d44b6a8639c1c410a22,29,46),(0x9d9a22290df4601f30c,29,47),(0x31b41ece354f25aa088,29,48),(0x167cce4adcfceaf977a0,29,51),(0x23fe4541416f2c36f8dc,29,52),(0x47a3a417facaac178fcc,30,52),(0x15c1f92539e07b295352,31,50),(0x375d1627344e4552f014,32,35),(0x10efa3556b8970817d8e,32,45),(0x4c72522fb034faa0553a,32,46),(0x35784041524367013840,32,50),(0x3c3cc7bc5d5617b788c,33,46),(0x458a18f96a70e4433f4,34,43),(0xa7acc619eceb1fbef1a0,36,50),(0x4e89404657bb669b37f,37,43),(0x4ac743c1b4327395ef,38,38),(0x4fd0c7da93a1aa053af,38,39),(0x66b6e50e4c53341084,38,43),(0x3bccab015f1ecbaa61,38,44),(0xc559a55d930807ad47a,38,47),(0x9f16c3153be7ec75f0,38,52),(0xcf29cc8598d758b5a57c,39,46),(0xb80171300fbe0eb6882a,39,51),(0x6e53f278390b2cdc2ba,40,40),(0x3f9c1b325530639c97a,41,52),(0x768a07b2fe2531eda2,42,48),(0x2aee7ab3fe7c3a0eb8,43,43),(0x5de2b4e3eb2cd2b7fa2,43,45),(0xe944d3e755660fd417,43,46),(0xe10e13dd74a89b77314,43,48),(0x1376d9b6209042d5c516,43,49),(0x4a50d721ef8b988b351,44,45),(0x526924eb0092a47fa14,44,48),(0x703e8387733e1ca6f4,44,49),(0x28de05f7b3a8e19d854,44,52),(0x5d5e3c6b5b012a460eb2,45,52),(0x595f8695d55e1b62de4,46,47),(0x2881b49a7eed818a412a,47,47)]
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
theorem conclusion : AffineWireTree.Solves t383 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N383

namespace W113Vega13.C12.N389
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t389.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x787f27120a4e26ef725c,0x100101011002,[.raw 2 0x37ddd7f 19 0x13502032c032b022a02290226192532167d0f]⟩,⟨2,0x4eaa0a2c5260a31063c,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x732826841ef79cb55f24,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x14c114d34b3c2efbe0564,0x100101021001,[.raw 2 0x37ddf7d 28 0x135021932102c0f2b0929112602de230a1a0a16019614460d039015]⟩,⟨2,0x96896be48bf5a4779d68,0x100100121100,[.raw 2 0x37df75f 15 0x1935012c012632221909012f020a04]⟩,⟨2,0x52174af9c6246c638508,0x1100001020011,[.raw 2 0x17fdff5 15 0x133020c04012b1927012632091909]⟩,⟨2,0x9fd0e3e8710db8aa6d8c,0x100001010021,[.raw 2 0x37fddfd 29 0x13302012a0429042628210a1f0a1e281a0a1601d01414120a0e03ef17]⟩,⟨2,0x72460634b617cec5a398,0x100001020011,[.raw 2 0x37fdff5 29 0x133023f2b052a0f295326019621321f01961a321605a81432120da415]⟩,⟨2,0x8116079188629ca9d398,0x201101010001,[.raw 2 0x3f5ddfd 10 0x12e0201310223020c06]⟩,⟨2,0x35db7bfe9ea67ccbe04c,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04012d02]⟩,⟨2,0xb6feac27b70ab700390,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0xaf2dc7ab1e77c5ebb94,0x10210101110,[.raw 2 0x3df7757 8 0x12702012e020c04]⟩,⟨2,0x386f4c6b1a6109ccacd4,0x201001110001,[.raw 2 0x3f7d5fd 10 0x12e0223040131020c04]⟩,⟨2,0x2fd4f55c9d5855806000,0x1011210100110,[.raw 2 0x1d777d7 19 0x32c032b022a02290226192532147d0f013502]⟩,⟨2,0x940bf7b22201bcbced8,0x100100121001,[.raw 2 0x37df77d 15 0x135022204192f012c0126320a1909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t389.length) := [(0x72cf6f2d928afb406440,13,14),(0x27726bd39418550a78ac,13,45),(0x4221b714b1a660a3b438,14,15),(0xc6116302dafaf048d510,14,26),(0x10e651fcf6bc829f15c,14,41),(0x68e1beb27275da0fafe,14,43),(0x2276391cb28adbab87584,15,53),(0x1252e7cc8a312d36bdc08,16,16),(0x5e46bdee1bca7722f84,16,44),(0x68179edc8263e98fbbd0,17,24),(0xc0901faefc3243f82a0,17,43),(0xb41d3cfe02461a79968,18,24),(0x61cd71c8115ff7b6608,18,38),(0x8cd8b34355888f01df0,18,44),(0x29613f6f37fcae213c18,21,24),(0x2beeabf255993af3fc398,21,34),(0x1a9735caa028c4d22d5c,21,41),(0x28c7e9500169724786bc,21,42),(0x3883844c08eee33647c,21,44),(0x456584e921159d43915c,21,49),(0x5f2618ab25f2a672c88,22,30),(0x132dfc582a7015f783e4,22,42),(0xd51b301539df4ec142e,22,43),(0xb1dbd9cc435e66946c4,22,44),(0x44789588e7c5e41fd188,22,48),(0x27032a6f3939f375465d8,23,34),(0x409c339cebfd8b20093c,23,37),(0x725439c9285b06cb1a8,23,38),(0xae482153a16a621cca8,23,44),(0x3e1017c6730861b530d4,23,46),(0x1153f7accd7cc918bda8,24,25),(0x3a4fd8e3a5b80020ce58,24,32),(0x26943689f2a203b746440,26,35),(0x187d463aa83c209be02c,26,38),(0x1ccb536e3c69a4060ce8c,26,51),(0x2d3b57e5bde019557050,27,35),(0x14eeff2d99186f38fc88,28,28),(0xf6f554499cc7a0a195c,28,38),(0x29e50a7eea181cacee1c,28,46),(0x140ce2093f22c7cf1428,29,29),(0x4ae0d19f69353c76e360,29,46),(0x190c195bd07e0c9a3dd8,30,38),(0x1d4e6d074f205ed3cef0,31,34),(0x5971bbb31fd7cec5c420,31,35),(0x5a19b52f3c32e1a1e5c,31,38),(0x36be4e6579856dd9a9e4,31,48),(0xf2c82dd6bf07ab0ae10,32,42),(0x2b5462fba222451da28,32,43),(0x77af4b62ddc54826dfc,32,44),(0x1df023e1cc4ca3923a04,32,48),(0x1fdcb67ce2dff2b99ee0,33,38),(0x9a8418effd365646d64,33,46),(0x876425d1efd34e070888,33,48),(0x36b2aca4a5d1e05a08934,33,51),(0x9ea6073bb3858d738fc2,35,43),(0x193e152b2515fa741f68,35,44),(0x1f7f7c22b354280801a,38,38),(0xa7201bf1df64148936,38,41),(0x6ce62c20054dfd48696,38,42),(0x53687068e3adeb9f4f6,38,43),(0x9595956c4560a7fedba,39,42),(0x2656bc492a6d064ac548,41,47),(0x38fda2e8716fe192f070,41,51),(0x507d691e0129bd6340b0,41,53),(0x9c8fe28c0d406e09f8,42,43),(0x44970c9d0fdb599e1b2,42,44),(0xe31d2d51b4d7561a5ba,42,50),(0x4f3a0f8ee1bdcb7206a4,42,51),(0x28c163f32cfab0bd5e16,42,53),(0x1b5904c13274dbe5447,43,43),(0x4f3e7f11ebbdfa8808,43,44),(0x262d71f303353e1982a8,43,48),(0xf629f4b86edcf38ed07,43,53),(0x18f5a7a232c48155ab4,44,44),(0x6ff1d4ae5a95193c8f64,44,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t389 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N389

namespace W113Vega13.C12.N390
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t390
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t390.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2c211b6f708239f59c,0x102101010001,[.raw 2 0x37dddfd 8 0x12e020135020304]⟩,⟨2,0x17a22ebb3a81e7d0d8,0x100101210001,[.raw 2 0x37dddfd 12 0x12e02240223060135020304]⟩,⟨2,0x316135f208608015b0,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x2dd9c49ca2449f7fa0,0x120101011001,[.raw 2 0x37ddd7d 6 0x13402013502]⟩,⟨2,0xbcb21dd3088ca50ec,0x110101021001,[.raw 2 0x35ddf7d 26 0x1340201963501962d072c012901260a1a3c193c183c0f02c513]⟩,⟨2,0x4b344a444172d6724,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2c323e9fa9a646f00,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x35eb2df8696888d60,0x1201001110001,[.raw 2 0x1f7d5fd 10 0x12e0223020c06013102]⟩,⟨2,0x623c3ee1649870c7c,0x210110001110,[.raw 2 0x3dd7f57 10 0x13102012e0223020c06]⟩,⟨2,0x9a9ac7504b51f03b8,0x201001110001,[.raw 2 0x3f7d5fd 10 0x12e0223040131020c04]⟩,⟨2,0x30f8a961dee100074,0x110010020110,[.raw 2 0x35f7fd7 17 0x193519331931012b0126190b0128020c04]⟩,⟨2,0x1744866ef58c085d4,0x1110010020110,[.raw 2 0x15f7fd7 17 0x193519331931012b0126320c190d012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t390.length) := [(0x20709d5d926fe203c8,3,13),(0x2abe82ca5c5b6f0c,3,41),(0x141b4fe0bcb69a5ec,3,43),(0x1cd5b0931e7b6960fc,6,41),(0x57793a52096395c58,12,16),(0x113ce9827a5983238,12,26),(0x10cf67c781cd77b8f8,13,24),(0x7141009adcc1b66840,13,52),(0x135358ea096a3e0770,14,14),(0x4119dbfd1f12d60,14,18),(0x6457a00eb04ab6728,14,21),(0x728227a46c5498ce8,14,22),(0x389c7a59b3057aba0,14,42),(0x720e1b8af4e537e28,14,43),(0xb022d6c07f34f1caac,15,51),(0x1d0c89b099c0916c8,16,24),(0x1b229881fc6c48702c0,16,36),(0x70b70e82dcf8f227c,16,38),(0x4dd2a86f0c7552c60,17,18),(0x61f08cbf7567ad4,17,43),(0xa0133d53d06df4b50,17,46),(0x206fcf8dc3502fcf0,17,51),(0x8dbffc930a00afd88,18,18),(0xe9f2c1a18913b1d28,18,35),(0x75f83baf85bfda11c,18,38),(0x7f59730e2daaadeda,18,43),(0x4b908eb54bfd9eaf48,18,51),(0xa0b3ffabd968fbd0,19,38),(0xb87135da13a42634e0,19,51),(0x769fa78ba982ed9c0,20,47),(0x76a5d553bcbb8ec98,21,21),(0xb58fa5a1d099a6d28,21,35),(0x89cdd9a373ef658,21,44),(0xd3684013e5c0f8f148,22,35),(0xcec673b80816a6268,23,29),(0x5138912b35d9b51e4,23,38),(0xf4642c176bf02dac,23,41),(0x467c6df71a6c9099e,23,43),(0x50b1d7d9444707e9c,23,44),(0x59fafb2e3a27f2ade8,23,46),(0x1289e955157d4e4f7c,23,49),(0x436cc186c589449728,23,53),(0x22bc30ab39d58f790,24,31),(0x6e8c4df577fe937b0,24,33),(0x56d76665a968bfe80,24,38),(0x4df5ffdeb129019ddc,24,47),(0x649dad65307efc42c,24,51),(0x5acc38c694626afbb8,26,51),(0x4643d0e0c6efe0a668,27,51),(0x14b520f6ef323d218,28,38),(0x3d7833c658877853e0,28,46),(0x331c2fa6b34a3b038,29,44),(0x1e9697b65d8642f7fc,29,52),(0x38157084e13afe570,30,38),(0x61b53a5ff7d41bf58,31,38),(0x1c8b1d2a52842d9acc,31,48),(0xe150a7bc65ee847b24,31,51),(0x441d139307ac819be,32,43),(0x206cbef94640a12324,32,46),(0x90fb7c35dd5028e6c,33,38),(0x2c795637f8cff32ae,33,44),(0xca3a951c1ce82cf18,33,51),(0xd1f6cdb95f832c1cc,35,42),(0xcd447edf0f60d7dc2,35,43),(0x4065388cff344d17c,36,42),(0xc7b214d3bea34064,38,42),(0x9c43a9db6b1895ce,38,43),(0x2a6e855eb8f0fa6c,38,44),(0x53cb4acf8cf1f30ea,41,52),(0x26690af9d6fe537c,42,44),(0xebbe56542d5c81edc,42,46),(0xaa0dda3c10d079ee6,42,51),(0xcf4b7220baa5e4c,43,43),(0xa934e4f1d9b606ec4,43,46),(0xfef34c44e3dd82187,43,48),(0xabd86f482f5014da5,43,51),(0x218397cc878ce96d,44,44),(0x4cf18358cbe1e9d55,44,52),(0x22d229e2250a277506,46,46)]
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
theorem conclusion : AffineWireTree.Solves t390 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N390

namespace W113Vega13.C12.N392
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t392.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xf96a0727a812d3ac,0x102101010001,[.raw 2 0x37dddfd 10 0x12e020134020a020306]⟩,⟨2,0x7264cbfd090a789c,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x118af99f7d2511bf2,0x100101210001,[.raw 2 0x37dddfd 14 0x12e02240223060134020a020306]⟩,⟨2,0x262204a27ab181e,0x112101010001,[.raw 2 0x35dddfd 10 0x12e020a040134020304]⟩,⟨2,0x3b953ef1c0c6e154,0x110101010021,[.raw 2 0x35dddfd 17 0x1e3201293c240a210c1d550b0134020304]⟩,⟨2,0xd2208c0503694074,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xf0f76aa234c8c4a2,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x3080fef6cb9f1b64,0x210110001110,[.raw 2 0x3dd7f57 10 0x13102012e0223020c06]⟩,⟨2,0x49b4bbec200c23aa,0x100101110200,[.raw 2 0x37dd5ff 32 0x1af343233642e022b022601c824322346200a1f0a120a0e01af170135020304]⟩,⟨2,0x952a065f1b29e1fa,0x100101111200,[.raw 2 0x37dd57f 17 0x53405330420021f021802120a0d013502]⟩,⟨2,0x9bf93dc9e57b7e6,0x100101110002,[.raw 2 0x37dd5ff 12 0x12e02240223060135020304]⟩,⟨2,0x23a725de2f50f70,0x1110121100,[.raw 2 0x3f5775f 17 0x19341931012b19280126190b0132020c04]⟩,⟨2,0x90fb03265029030a,0x1110010020110,[.raw 2 0x15f7fd7 17 0x193419321931012b0126320c190d012802]⟩,⟨2,0x1b9919393ebb0680,0x1110001020011,[.raw 2 0x15fdff5 17 0x132020c0419341931012b19280126190b]⟩,⟨2,0x12122ff9cd7d12852,0x1011010000112,[.raw 2 0x1d77fd7 12 0x13502012e02240223020308]⟩,⟨2,0x2244910f2e05cd0c,0x1011010000121,[.raw 2 0x1d77fdd 21 0x1350214330527052502200218041402120a030a11]⟩,⟨2,0x1abc74068fa9fcd2,0x1100001020011,[.raw 2 0x17fdff5 15 0x133020c04012b1927012632091909]⟩,⟨2,0x20743599c7ea9f18,0x1100001021011,[.raw 2 0x17fdf75 21 0x133020c0203061934192e012b19270126320a190d]⟩,⟨2,0x79d57b0cad44c8,0x1100010020110,[.raw 2 0x17f7fd7 19 0x193419331931012b0126320c190d0128020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t392.length) := [(0x9ee57d1bc93590d0,3,18),(0x2ab3c2f8b07f4be0,3,42),(0x6aaacf24258f8fe4,6,41),(0x2001213b074c023c,12,13),(0xc9ac9d7ed7193a7a4,12,24),(0x134c60b1ee4d45800,12,26),(0x222c9dbfff1f8c01c,12,31),(0x1b3081d59fe352b4,12,43),(0x18e0ed2f411a81314,13,51),(0x1cac070bd4e068c0,14,31),(0x1ce1372f37c2dab2,14,43),(0xa20a4db8eb4765aa,14,48),(0xe10742986c974f70,14,49),(0x20bd52b194109660,14,53),(0x1b38c4538d7528e88,15,36),(0x2b66c07c189688d4c,15,50),(0x1fe05e8609a1427c2,15,51),(0x65b487a542585544c,16,36),(0x47edadb0e301dfa5c,17,36),(0x37a5e8ff03d604944,17,51),(0x50173c32f8ec1390,18,23),(0x33ed8865b587e675c,18,36),(0x23fbcde23ff82924,18,43),(0x1aef7c4aed9410498,18,46),(0x37b2a7570201dc50,19,38),(0x53129d0fe4d52603a,19,51),(0xc1f22f72146197a6,21,37),(0x39ca7a1dcbe56714,23,24),(0x42b4439557b9a4d4,23,29),(0x23ae035514d77a6,23,38),(0xaa60e1dc94ba654,23,43),(0x2eaf8fb684868f4ec,23,45),(0x9b018dea53da0af8,23,46),(0x164877aadd929a60,23,52),(0x16cd0c06432c3592,24,38),(0x9d24f0a0d886ad4,26,36),(0x1132a991e10f2d0e,26,51),(0x18fb6ac0903b48840,26,53),(0x7d541faaea6edcc40,27,36),(0x27193c8001ae2894,27,38),(0x26d4ef794adeb540e,27,51),(0x2001213b074c023c,28,36),(0xa36d86cdae2a3e2e,28,50),(0x22f2f2a1f85e550e0,29,46),(0xe9378b38b4c1266,30,38),(0x23dae50a1861e80,30,50),(0x1cabfa1eeec0fbafa,31,37),(0x43f1bd2e12c7240e,31,38),(0x20f0e24a761e13632,31,48),(0x3e18e5708e2b1516,31,50),(0x43de65eed44c95230,31,51),(0x3ddefffaeb347fc60,33,51),(0x427d6dc83b93b062,35,43),(0x347356d54ed703c6,36,42),(0x4d88a116a89ca36b,37,43),(0x72b3ccdad7e1ce6,38,38),(0x7d13fd74c3fbb2,38,41),(0xa482ba94424fe7e,38,43),(0x535f7fe938b5da8,38,44),(0x1d8131bd14c71ac7,38,45),(0x77293afbb31439f,38,46),(0x1a01b71d24829795,41,51),(0x24ee002305288517,42,50),(0x1c07eea1e06b6b71,42,51),(0x3f774754def64ace,42,53),(0x31781d687a14b28,43,43),(0x71164f2c2df31b8e,43,48),(0x8be4c09bbd24d918,43,51),(0x433029be483906c2,44,51),(0x922b27de2c45faac,44,53),(0x69fe279a0255f236,48,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t392 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N392

namespace W113Vega13.C12.N393
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t393.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x52b20cfbcc12381f9e,0x102101010001,[.raw 2 0x37dddfd 10 0x12e020134020a020306]⟩,⟨2,0x1a273b31b073869d00,0x100101211001,[.raw 2 0x37ddd7d 23 0x2ac35092b042a281f0a1e2816321202c50f0134020a04]⟩,⟨2,0x3238777bfea849d87e,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x93ee3c532dbff2acc,0x112101010001,[.raw 2 0x35dddfd 10 0x12e020a040134020304]⟩,⟨2,0x1b0eb17c535d3626fa,0x110101011021,[.raw 2 0x35ddd7d 19 0x53205240121021d011701100f030a0f013402]⟩,⟨2,0x1e90bcdef61738a1aa,0x100101210001,[.raw 2 0x37dddfd 15 0x1935012b012a19070134020a020306]⟩,⟨2,0x15f6b036c3b68215a,0x110101210001,[.raw 2 0x35dddfd 15 0x1935012b012a320a19090134020304]⟩,⟨2,0x4ccd8a64041a82caea,0x210010001111,[.raw 2 0x3df7f55 14 0x1300201350134012e020c020a0a]⟩,⟨2,0x131840ef4ef42b2516,0x1210010001111,[.raw 2 0x1df7f55 14 0x130020c0401350134012e020a08]⟩,⟨2,0x13658b2a4df4bb26e4,0x100101211000,[.raw 2 0x37ddd7f 24 0x1350219341932042c062b062a0429052664160a14029313]⟩,⟨2,0x274d2569058516d9c8,0x200101111000,[.raw 2 0x3fdd57f 14 0x1350201340130012e020c020a0a]⟩,⟨2,0x1356d35c84417e4f78,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1a9a2cb506c6d21d2a,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x293dbe19f864778706,0x1200101111000,[.raw 2 0x1fdd57f 14 0x135020c0401340130012e020a08]⟩,⟨2,0x325d2495af94f88350,0x1211010000111,[.raw 2 0x1d77fd5 14 0x1340130012e020c020a0a013502]⟩,⟨2,0x52cf4ec753e1c18a,0x1201101110000,[.raw 2 0x1f5d5ff 14 0x1350134012e020c020a0a013002]⟩,⟨2,0x4c8b8d0df65783e9e,0x1001010200111,[.raw 2 0x1f77fd5 28 0x3c234019630062c0c2b0d2a0a1a3c173c163c1204f1130135020a04]⟩,⟨2,0x16b4402ac3d7bd8c58,0x110001020011,[.raw 2 0x35fdff5 24 0x13202012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x18e65fd99a31cfbe4,0x1110001020011,[.raw 2 0x15fdff5 17 0x132020c0419341931012b19280126190b]⟩,⟨2,0xba44cdfa0b42cd090,0x1000110121100,[.raw 2 0x1fd775f 17 0x1934012b012632243203190b012d020a04]⟩,⟨2,0x125aab400bb29c2942,0x111001010021,[.raw 2 0x357ddfd 12 0x12d020a0401340224020306]⟩,⟨2,0xd0c1721d878be6da4,0x110001010021,[.raw 2 0x35fddfd 30 0x1320273347331052c021e021b021a02183017321432120210020d01f519]⟩,⟨2,0x42205bc5d6720811a6,0x100001020011,[.raw 2 0x37fdff5 29 0x133023f2b052a0f295326019621321f01961a321605a81432120da415]⟩,⟨2,0x105d01b4a44261d654,0x1110010020110,[.raw 2 0x15f7fd7 17 0x193419321931012b0126320c190d012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t393.length) := [(0x664fa4e254a577abc8,6,24),(0x2e2cf68ece0aba0dfc,6,27),(0x44b4e048681deb0968,6,41),(0x3be814fb380392fae4,6,44),(0x25c561d99e878b4bfdc,12,15),(0x10e92eedb41a41d85c4,12,18),(0x10ad986fa34565e024,13,31),(0x43dd8e06a5aa6b17e,13,43),(0x1694fdc11da07fa5d46,14,47),(0xdb7e7b27e571cb50e4,15,36),(0x3dc2be0df17cfeddc,15,38),(0x175a493b2ab2ddeca8,16,36),(0x36376dadb9c4dffd70,16,50),(0x16555a5833d5192c87c,16,51),(0x2d167ae3814cd65aa0,17,36),(0x618e4db577fb274aa,17,38),(0xe6f6472fa86f0ab95c,17,46),(0x82c05ca9eb5fd47530,17,51),(0x649051929f153324c,18,43),(0x3150a9ad3c9edd9362,18,46),(0x5043e5bc16284da5e8,18,51),(0xaf6882ddbdf079422c,18,53),(0xb954229dd4e9ec00cc,19,36),(0x6b52c24fdda0d88f9e,19,51),(0x802f0408046d9c018,20,21),(0x99872dfa6205125c4,22,38),(0xf24d4c2f547e7b4c4,23,37),(0x7e56b8ed606d71888,23,43),(0x2db3c5c0b6f383ba46,23,46),(0x16ac3b424f8049324c,23,47),(0x16ac3b424f8049324c,23,49),(0x63652f431fa545be6,24,38),(0x843c1b8dded242246,25,43),(0x500afb7183fc8274b6,27,51),(0xde710ae7bd6555da24,28,36),(0x6c8fdcdfeb0cfc0502,28,37),(0x609a626bfda196e02,28,43),(0xd1ee0dd0c2dfe0066e,28,50),(0xf069650fc0689a8560,29,46),(0x11701b285b25d9da6,30,43),(0xab8e0ae874c2188a8,31,31),(0x13fa57b9aacd6c613ec,31,37),(0x139e8f549b0e866b10,31,38),(0xba53f303f4124bf94,31,43),(0x65f8396f573bb4ecec,31,48),(0x147c6946e88d234dbf0,31,49),(0x98f0b10457076a28c,31,50),(0x9cf019d57e906a94de,31,51),(0x6e9e196f800cbf6e32,32,37),(0xb67cda943a3f2a2da0,32,53),(0xce22957cc225755a4,33,38),(0x13a9fff672b63a3ce4e,33,51),(0x195372ae0ff51a62dc,36,42),(0x2ee24ab04dfb18c5cc,36,44),(0x8470085708db7520,38,38),(0x3cdcb6de71a1d099,38,42),(0x2b057ef34bd63dbbb,38,43),(0xdeb6cb09de855b3b,38,44),(0xa4fc58c29ed6559f,41,43),(0xcb484bed9755e764b,42,50),(0xc8a938b183066275b,42,51),(0x31c4e08504f1b2f14,42,53),(0xa959a2fe934452f8b,43,45),(0x3089b00523e317ed2f,43,48),(0x2aa1a6bb4257bb538d,43,51),(0x4a8c535e71f02fa5,44,44),(0xfde7780c8ae8688fc,44,50)]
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
theorem conclusion : AffineWireTree.Solves t393 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N393

namespace W113Vega13.C12.N396
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t396.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x7b85edd160339a75a20d0,0x100201011001,[.raw 2 0x37fdd7d 19 0x13502032c032b022a02290226192532147d0f]⟩,⟨2,0x5ae6ff091600e83568d78c,0x100101011002,[.raw 2 0x37ddd7f 19 0x13502032c032b022a02290226192532167d0f]⟩,⟨2,0x2e2238170397171e905f50,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x50a0d8c695df2dc2a0d6a6,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x6f7885675a7156779ed5cc,0x110100121100,[.raw 2 0x35df75f 17 0x193519331932012c01263222190d012f02]⟩,⟨2,0xb18799f8e903281e33a55a,0x100100121100,[.raw 2 0x37df75f 17 0x1935012c01263222190901330132012f06]⟩,⟨2,0x7152586277604f7ac45f52,0x1101001020011,[.raw 2 0x177dff5 13 0x12d020c04012b192701261907]⟩,⟨2,0x5c44352c5ed26e36f4e016,0x110001020011,[.raw 2 0x35fdff5 24 0x13202012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1188fb6cf2f362112892138,0x1110010000211,[.raw 2 0x15f7ff5 13 0x134020c04012c192801261907]⟩,⟨2,0x309958173b869d7f724bb6,0x110010000211,[.raw 2 0x35f7ff5 13 0x13402012c19280126320c1909]⟩,⟨2,0x1981f6079e3592474e78ac,0x102001010011,[.raw 2 0x37fddf5 6 0x12d02013302]⟩,⟨2,0x1085a9bd51cad2c5216377c,0x120001010011,[.raw 2 0x37fddf5 6 0x13202013302]⟩,⟨2,0x17e6aea0fec340d61399b08,0x100101021001,[.raw 2 0x37ddf7d 28 0x135021932102c0f2b0929112602de230a1a0a16019614460d039015]⟩,⟨2,0x263e9396952d95829af7ea,0x210010101110,[.raw 2 0x3df7757 10 0x131022304012e020c04]⟩,⟨2,0x4154b238e202ae0470087e,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0x1e33d5573a9bc391b0bf54,0x10210101110,[.raw 2 0x3df7757 8 0x12702012e020c04]⟩,⟨2,0x2d07be047c814ba1bc1c72,0x1101111002,[.raw 2 0x3f5d57f 8 0x128020134020c04]⟩,⟨2,0x2d7144b31724f929d01d68,0x1201001110001,[.raw 2 0x1f7d5fd 10 0x12e0223020c06013102]⟩,⟨2,0x463a1cbb5d78493d899fb8,0x1012110101100,[.raw 2 0x1dd775f 6 0x13302012d02]⟩,⟨2,0x144afa900c7ef1e76722,0x1011010100112,[.raw 2 0x1d777d7 19 0x32c032b022a02290226192532167d0f013502]⟩,⟨2,0xacfd0b1420647ad78aa8e,0x1011210100110,[.raw 2 0x1d777d7 19 0x32c032b022a02290226192532147d0f013502]⟩,⟨2,0x88dcd6590a8cda51554b2,0x1001010120011,[.raw 2 0x1f777f5 17 0x12f022204193519331932012c0126190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t396.length) := [(0x645d23f230d38dd4390e70,6,41),(0xb5d00d77f96bbaf3cc26c,12,42),(0xc2e584008e30f11a7e8932,12,43),(0x553bc1df9fdfb5d74d9d8,13,13),(0x201bb29d1bfeeef28838148,13,45),(0x76e586dae255f4c969cdf0,14,14),(0x10e0d122287cbb0692b3dc,14,16),(0x13441481ad4ef339fcc0e0,14,43),(0x123fc814d1c5f6d3696a,15,44),(0xd74cc10b05d81d4cf93598,15,53),(0x4f6f723f8c56c733c9178,16,16),(0x633cb0e4192054edc35c84,16,17),(0x1819b2f4efb86b874bc4a8,16,22),(0xacd184a1a51fb1420a4df0,16,31),(0x32296e96a60034c7b608c,16,44),(0x5139107cf1d451468ab39c,17,17),(0x55977ba2f5a5eea2d85c74,17,18),(0x1c64afad19797c2e68992e,17,44),(0xadde94eb7ad20c67c06c,18,44),(0x18a799660fe177204d20b8,20,20),(0xe1a4d3d900c319a5655c14,21,24),(0x253a2842c0638f3741288c0,21,37),(0x1a591c82b8e8fb9d0cd1ac,21,41),(0x77ecd4195e5e66eaa38b2,21,42),(0x1aaf2c9ce079f7a4fecd61c,21,52),(0x3ffec72572374c583064d8,22,30),(0x196023ef192e73f6ec92cc2,22,52),(0x39d218e77b6849cb74e4d8,23,24),(0xb832e2193d234add3be4c,24,25),(0x1a5ca385e266355e10391c,24,38),(0x69fdbbb7929d37690784,24,43),(0xa5d08cc80a472adfeef760,25,25),(0x1b31e14e4add40a70dd928,25,44),(0x2039647cdf2ae2717afc450,26,35),(0x821aca60e42515d4a69454,27,32),(0x5c26a5799531f588719364,27,35),(0x11589aebb60a77f2461985a,27,50),(0x121dda9ac36ff82bb50e40,28,28),(0x4994d3bd8bff5c5446f16c,28,30),(0x14534734d53d7517def904,28,32),(0xbaec36b4e5c9542196f5c,28,38),(0xcc8435b678bb2b0eda532c,28,50),(0x452f9e6f4af8c99e2f1ee8,29,29),(0x3cf6cf21e6626492d4993c,30,30),(0x1af0d7f273f15fdd3939ec,30,38),(0xaddf7c14adc76548ee516,31,38),(0x1dd9c5f32efd5d93fa2bac,32,38),(0x1c5e2df81d4d56f8dab588,32,44),(0x899862dc16bc47a7e0c4a0,33,35),(0x370168894f9db40d1b0c28,33,37),(0x6c2a24717b29d6e8aef76e,33,45),(0x27ca3e2677e889683a57ab6,33,52),(0x4d9b634889582fe8fe1238,35,42),(0x122bed350326392531c4a2c,35,43),(0x187e1c5055fe1549254698,35,44),(0x55ceb76d414978fcf223,37,42),(0x140fb7e03d129acd53b420,37,43),(0x285558d156c64578c4b23d,38,40),(0x79f617f41a3eff887407,38,42),(0x41f347d12fcac9f2b0dcc,38,43),(0x100f0f9b6ee03ff1ff649c,38,46),(0x2e79e57ef67d48586a8b8e,38,53),(0x4c8db1aa15f823f7e5e39,40,41),(0x11454d3e99e9b8ca0eeed8,41,47),(0x902c08d592714d75b1dacb,41,53),(0x4073f05acd03f479c6b70,42,44),(0x17ab7eeb7a92c947918c41,43,46),(0x558fbb95b3fece818bd3da,43,52),(0x8788eaaf2cff193ccd54b1,43,53),(0x7eb0b191e34f28a1791651,44,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 111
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
theorem conclusion : AffineWireTree.Solves t396 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N396

namespace W113Vega13.C12.N397
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t397.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1738670633158dbeaf4,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0x3eac5c5ce41ab70466e,0x1110010000112,[.raw 2 0x15f7fd7 8 0x134020c04012802]⟩,⟨2,0x36c3559495141cff11e,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x89166b2b2de4add0d4,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x1af37af8329c300b614,0x1101201010001,[.raw 2 0x177ddfd 8 0x12e020c04012702]⟩,⟨2,0x7f4d2ec5d31c6499b0,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04013402]⟩,⟨2,0xb4f66a295bc3bd7b40,0x100101211001,[.raw 2 0x37ddd7d 12 0x12e02240223020308013502]⟩,⟨2,0x1958f55bab112e4a08,0x1011010100120,[.raw 2 0x1d777df 10 0x13502012d0224020306]⟩,⟨2,0x5026f35a62f8dbbc42,0x1011010101120,[.raw 2 0x1d7775f 10 0x135020304012d022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t397.length) := [(0x29de029fbb105ec7f50,3,16),(0x10198af86657c2cb908,3,18),(0x56a90fcc7c9f608b6c,3,20),(0x56f86e5270929cd8a04,3,28),(0x13bce256684318983600,3,40),(0xe35f812f09b581724,3,41),(0x12b5195497ecd1718a,3,43),(0x3caa06f34e66d156448,6,24),(0xf609a93bd4d82230de0,6,25),(0x1d3a51b528afef2a0a0,6,37),(0xa2cbbedb12541211c2,6,38),(0xfd38c16b51fa385f702,6,45),(0x39e8ab795df5318cccc6,6,49),(0x195021e6fa33c33ca1a,10,38),(0x31b32919f72f7812be4,12,18),(0xe48cee4071b22d55644,12,24),(0x4c23caf1fc7aa2f2a80,12,35),(0x4fbef03f6eb408df49e,12,43),(0x44f14bca28991d42f06,12,44),(0x133ece68418d4f342e9c,12,45),(0x1c1f103e1f3d728e0a,13,43),(0x480e89abeb3b20e196,14,38),(0x33f87af13759d5a9c,14,43),(0x19986e31e98914dd06c,14,50),(0x15b02a1473d78363998,14,52),(0xcc65dcd380d11acbd0,18,18),(0x51c51c8d435dc26b840,18,50),(0x21c7796bbde1a84fb8,21,37),(0x10e8bdf43c4af04380,21,45),(0x1015a28e359ae36ec12,21,47),(0x2cbc217333a5a856154,21,52),(0xa40329bd4c7cf79624,21,53),(0x258efffd434afe5ea4,23,46),(0x3191b10b00e3a9667e4,23,50),(0x16b21824cf9030dcdc6,25,40),(0x1092c6655fe8b4c1586,25,50),(0x143ac8fa3362f5d05e6,26,50),(0x5fb71ee5ed5a83c2948,27,50),(0x2c681ecfa19e2b14f12,28,50),(0x12a407de63e3a0dbd42,30,50),(0xc1f9c897393ea77e8c,31,46),(0x1e5f80233878bb917c,31,50),(0x2d2bb90a672baca3998,31,52),(0x33ee15e90f64a27058,32,32),(0x11535fe56b23477628b4,32,35),(0x5c3692a66dd873ccbd4,32,36),(0x3c2b1c6436b8486f8,32,38),(0x3ed8871574b4722aeb4,32,46),(0x7eadec8ffbfa56006c2,32,49),(0x46e5609fe2ad5ba0dee,32,52),(0xa52aa8ba88372b136a,35,43),(0x58c940be5d827c7152,35,44),(0xfd8caba1761152f7d8,35,46),(0x27c10f1f80cd72cbdf4,35,51),(0xa954caac75ce70a4af4,36,36),(0x3bf8c97fd9e010625a0,36,48),(0x15ea017d3654c7f7902e,37,40),(0x587d08c01f8a5e3687,37,44),(0x19b4b784ce7f4eab9,38,38),(0xb10dc1cd807226b5b,38,43),(0xd9b746b69ec05e6aa,38,44),(0x85c30741811825a7da,38,46),(0x2ef661a9f0855da2a9,38,50),(0xdabac450aad185436eb,40,45),(0x5f80de14c56d7a286e2,40,47),(0x5b83dd49e36d618f6e3,40,49),(0x2c59b7eb0d1a13e98a,42,46),(0x1c1c012db717a5414,43,43),(0x13fa59f3ae933bc09a3,43,45),(0x9aaaac9024e02587b7,43,46),(0x4c81243f46e41616a9,43,47),(0x8c6201e51820ee9b21,43,48),(0x1fe01002b5bdb7ed1,44,44),(0x1283686f9750deec647,44,45),(0x1c7612d5a08985cab5,44,47),(0x81f4991972d7880fbd,44,49),(0x1233a1b8339918094c8,44,52),(0x107af967d7426a15579b,45,50),(0x54a0d374546796c4475,47,47),(0x19e1a1c5e6e07b5e2eb9,47,51),(0xe4082f377224193928,51,52),(0x268c97d646d76c6bc32,51,53),(0x51fe74e16366246634d,52,52)]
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
theorem conclusion : AffineWireTree.Solves t397 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N397

namespace W113Vega13.C12.N399
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t399
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t399.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2d1c4793ba350742160,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x2a89c0dc16648146170,0x100101211000,[.raw 2 0x37ddd7f 19 0x13502032c032b022a02290226192532167d0f]⟩,⟨2,0x37a79a9ebb094ebce14,0x1001101211000,[.raw 2 0x1f5dd7f 30 0x13402193501c830082c0b2b042a192701c82501c823019622141e029315]⟩,⟨2,0x2359482407e626e9320,0x110010002111,[.raw 2 0x35f7fd5 6 0x13002013402]⟩,⟨2,0x351bdd347f91d68baac,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x40cfeed557c2ad07584,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2a2eb674a2810ce3cc,0x110210001110,[.raw 2 0x35f7f57 11 0x131021934012b012a1907]⟩,⟨2,0x4d3fe3d073d5e5dfbb8,0x100101121000,[.raw 2 0x37dd77f 27 0x13502102c332b032913261e211e1a02de1401be0e01a00d06eb13]⟩,⟨2,0xf6a14317d6be174624,0x110001020011,[.raw 2 0x35fdff5 24 0x13202012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x33d8ee7c54560e1c2c,0x10110121100,[.raw 2 0x3dd775f 13 0x12b192701261907012d020c04]⟩,⟨2,0x44648712807ca300f4,0x201001110001,[.raw 2 0x3f7d5fd 10 0x12e0223040131020c04]⟩,⟨2,0x21154ae5f9c5b730ba0,0x102001010011,[.raw 2 0x37fddf5 6 0x12d02013302]⟩,⟨2,0x9842d0b8ca4da03184,0x1012110101100,[.raw 2 0x1dd775f 6 0x13302012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t399.length) := [(0x1cf26262bf998369a18,6,38),(0x53af98d41780306d0a0,7,31),(0x1ceb412dfd1da0fb0568,12,16),(0x33faf5dc9abcfcd8928,13,14),(0x8aa34dd4ca2587e778,13,43),(0x506f5ada6611aa1b9d8,13,48),(0x56409a0ce07cbf24e50,13,53),(0x192af40855ef9700e98,14,25),(0x182d43bbc866a4622d8,14,29),(0xcbe255d3282e360cbc,14,38),(0x16536264da34c6083d0,14,39),(0x11fd848034b283dfcea,14,43),(0x9960ba98c45d1bee68,14,44),(0x7f6a197112c842dd4dc,14,45),(0x3990c2f9a2a82a91d4c,14,50),(0x3fd35e82feac60a0fa,15,43),(0x603599301a63ef970,15,44),(0x3101be2d1f0a5ff7bf6,15,53),(0x136481faae423bc5d508,16,48),(0x7f4146bec19c2857106,16,53),(0x914e8e78fdded4ef18,17,43),(0x18e30a0c6a8989fd90,17,44),(0x784525d21361ba0926,18,43),(0xcae9a37355f8c0110,18,44),(0x942c54965f892a5a820,18,49),(0x55868dd71d43ef54d80,18,50),(0x21c75a5f4b8711c9e88,20,21),(0x1afac74e3ffc5473698,21,29),(0x1d1e2f2575dbc598868,21,37),(0x80c842fdd521c484d24,21,39),(0x303e97ba6c8eda9128,21,44),(0x2568217f7f7ee4ad8d4,21,46),(0x1043b20352852de4fe4,21,47),(0x2c2bf5a8dd05daac5a4,21,49),(0x5f386b3bf3bb465263c,21,51),(0x12ed1e2a883ad0a880,22,24),(0xaad8f7e264366e27ee0,22,51),(0x1caca2bd39a86e81a,23,38),(0x5b06fed87ceceda1a0,23,46),(0xc06f815c1262e5970dc,25,46),(0xb75a6e4f4ee260c4f2,26,43),(0x1afe0510ceb63d3fc,27,43),(0x4229067dff7c7235dd0,27,47),(0xbadefb365c3e1ddc5e,28,43),(0x262fa5440ca47fa9ba4,29,50),(0x4dbac9f2f79f1c61ee,30,43),(0x8e17d5aecc6de396d8c,31,37),(0x6c699a9f71da934f2,31,43),(0x3ee42dcec80d7726a4,31,44),(0x7f9ccdd552983dfab8,31,45),(0xe6ff2d2dca1e24424fc,31,46),(0x3e023e7940503d4810,31,48),(0x83d6c7d00ce746bf798,31,49),(0x3cf623f5c9af74a8a18,32,37),(0xe20e401872e6ec048,32,44),(0xfe8344c8a786341d7f8,32,46),(0xbd39652fcc924ca8138,32,49),(0x26e2bfb36676e79c310,32,50),(0x2ace1ab05ad2a106fe4,33,48),(0x714cd2432543506f22,36,38),(0xacffecfded23e77bd,38,38),(0x878599e5ec6f645e5,38,43),(0x6dd607506323cb320,38,44),(0x5d9cc4efafd7f27a93,38,46),(0x594920e2af4dd8ca55,38,47),(0x2b5d39700d6e08ba42c,38,52),(0x3aff87f617d4b46884,39,42),(0x26eef0a545a7a676658,40,46),(0x22b6d028504cba436,42,44),(0x255708f3786d6b95fa,42,50),(0xfb84b700bf0105a282,42,52),(0x1ba741541bd3e17c7,43,43),(0x2ad5711bce96eec329,43,48),(0x4fc4774b0baa6d98fe,44,48),(0x11312ba843355e7a304,44,53),(0x4708ddacc23760d0848,45,47),(0x1901b39885a2a6108170,45,52),(0xa40994d3e234ebde3a,47,48)]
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
theorem conclusion : AffineWireTree.Solves t399 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N399

namespace W113Vega13.C12.N400
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t400.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xde03b3de3cca1ee08,0x110010002111,[.raw 2 0x35f7fd5 6 0x13002013402]⟩,⟨2,0x299b4cc8dab9d8ec8,0x112010000111,[.raw 2 0x35f7fd5 12 0x1350131012e022308013402]⟩,⟨2,0x7cc842df9174c9eb0,0x110010001211,[.raw 2 0x35f7f75 15 0x130021934012c012b012a0126190b]⟩,⟨2,0x1bab3463b140e3dfc8,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x13fc8c471c4dcd9658,0x100101111200,[.raw 2 0x37dd57f 17 0x192e012c0126322432233203190d013502]⟩,⟨2,0x95fa7207c40350dbc,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x4eee0d0cd7b9bed10,0x1101001210001,[.raw 2 0x177ddfd 10 0x12e0223020c06012702]⟩,⟨2,0xa64bf5c68f6a212c0,0x101001020011,[.raw 2 0x377dff5 13 0x12d02012b19270126320c1909]⟩,⟨2,0x62fec1ae303d3b080,0x110210001110,[.raw 2 0x35f7f57 11 0x131021934012b012a1907]⟩,⟨2,0x79bc569f0c63611c,0x100101210001,[.raw 2 0x37dddfd 16 0x12e0224022306013501340131022308]⟩,⟨2,0x3572524209a65a118,0x100101111002,[.raw 2 0x37dd57f 12 0x12e02240223020308013502]⟩,⟨2,0x20b8ed7869c7244d0,0x1012010000111,[.raw 2 0x1df7fd5 12 0x1350201340131012e022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t400.length) := [(0x3909ebe9503a33656,3,38),(0x34d7022695186b62c8,6,25),(0xe0804af51f4088242,6,38),(0x90f7f35c6ca4ec1140,6,45),(0x1a01562ebfbf80c18,7,31),(0x5870b0feff33d7e78,11,43),(0x3befc7ba2af59fd8,11,44),(0x827110231ac1b3eef0,12,16),(0x3494aa74bcbaae0b0,12,32),(0xd58a3582f36df2714,12,43),(0x611026c7a1066ce2e0,12,46),(0x20ef9b451c4d40392c,14,46),(0x38d9742a8bacf8ee34,14,49),(0x32ef7b3bc429956e8,14,50),(0x21eb9d8002956f528,15,36),(0x2bfb273e0fc2edbf6c,15,50),(0x967c9931e3b225638,16,32),(0x7ce20df3edf653184,17,50),(0xd1e58a4516e543750,18,34),(0x4b815914e07f5f8d0,18,43),(0x41a5273d1874a5d0fc,18,49),(0x20508262ac28e374a0,18,50),(0x1616941368448fe03c,18,52),(0x110bc942b80468df0,20,35),(0x887c4dfb2fdf263c4,21,37),(0x62a3a0ff3b84db70c,21,39),(0x208e1b72ec9cae3060,21,46),(0x2aee2fb9a5186e32b8,22,53),(0x1180addda81aa2274c,23,39),(0x17197183eb07438b50,23,46),(0x41b1f81850dd4a100,25,31),(0xf5381c9ce731fcf30,25,40),(0xa66bfbba39810478,25,47),(0x9170891294ccca324,25,48),(0x40a68fcd65605f168,25,50),(0x4b8121f92bb7d295e0,31,35),(0x1292f625ebe2ba65f0,31,37),(0x31c82c230a19f50b60,31,46),(0x61600048aaf3b76224,31,49),(0x2989c3856382cb3b58,31,50),(0xc48d1d2209a8db6f8,32,46),(0x1756c332a97a672b18,32,48),(0x6d9076f8e4e16c280,32,49),(0x3c72cd61cc874bbec8,33,35),(0x19180e4366d7da2314,33,46),(0x56afb5048416326e,35,38),(0xe7aaf5835aea390c,35,43),(0x169a5ac5a31aa31cc,35,44),(0x882f61af2285990c8,36,38),(0x3d5ddb454946d97d8,36,43),(0xcd4a088078be8b6f0,36,44),(0x209c1a6cebfc3fa2b0,36,49),(0x332e7bb1d0b6e323e2,37,40),(0x2b5df808fe3447a92,37,43),(0x6770e6156f009824,37,44),(0x54bf141f22163426,38,38),(0x8cb4b4523b8a1315,38,43),(0x5c2a5077af3a3da1,38,44),(0x39529d094c84a9350,38,45),(0x8e71884b6648edcb,38,47),(0x18c2e0cd0369cd0eb,38,50),(0xb2e48c6fc75923c08,38,52),(0x737b684206214dbd2,39,53),(0x12f40fc688557837e,41,50),(0x3b4091c2715f28b40,42,50),(0x52794b3b71def70a6,43,45),(0x3b717d00b0b03c5f6,43,46),(0x3587e8df8af132274,43,47),(0x96f82c4eeb9bc167e,43,48),(0x35f8d68c673fdd4fe,43,50),(0xa0f73ebba7269777e,44,45),(0xfa079ec6bb19c382,44,49),(0x90d551843796926832,45,50),(0x29cf914e8480ccd9e4,45,52),(0x1ea109cc0894e0eb38,46,50),(0xb4dc109aafb0e26a70,46,52),(0x879f882c6474c5058,47,47),(0x3b3ca4390434338c58,48,52),(0x2c9aab961063548202,53,53)]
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
theorem conclusion : AffineWireTree.Solves t400 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N400

namespace W113Vega13.C12.N406
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t406
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t406.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x135900c60d431ae4a902e,0x1100101211000,[.raw 2 0x17ddd7f 32 0x1350201af3702ac34642e192d082b022a012602ac230a1b018216321502c517]⟩,⟨2,0x2a93ca2259318c9d124b2,0x1101121000,[.raw 2 0x3f5d77f 28 0x13702102c202b032a1e211e1a01a01001be0f01a00e01be0d06eb13]⟩,⟨2,0xce9dbd67982a89a1a26,0x1110010002111,[.raw 2 0x15f7fd5 8 0x130020c04013702]⟩,⟨2,0x75470d91e45b4d9f2ef8,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117013702]⟩,⟨2,0x603f48856791cecec87e,0x1101110002,[.raw 2 0x3f5d5ff 13 0x1937012b012a19070130020c04]⟩,⟨2,0x1c5b252eb4cc6fa45aa4,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1350f9c8f28d48def989e,0x1110010020111,[.raw 2 0x15f7fd5 28 0x102c202b032a1e211e1a01a01001be0f01a00e01be0d06eb13013702]⟩,⟨2,0xd19129e9f306ed7d4142,0x1101201010001,[.raw 2 0x177ddfd 8 0x12e020c04012702]⟩,⟨2,0x353279db3fec3f02417ce,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xe54a41ab695249aefd72,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x1229877b2218da0b8a40e,0x10110121100,[.raw 2 0x3dd775f 13 0x12b192701261907012d020c04]⟩,⟨2,0x5147c983d175f52da0fa,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04012d02]⟩,⟨2,0x2178fc77bb266037a924,0x1002110101100,[.raw 2 0x1fd775f 10 0x1320201360134012d06]⟩,⟨2,0x250a2bea19fd6bb864d4,0x110210001110,[.raw 2 0x35f7f57 11 0x131021933012b012a1907]⟩,⟨2,0x27a9d3d1043225a848074,0x1100101121000,[.raw 2 0x17dd77f 26 0x1350201c83701c834072c0f2b07261e1b6e160a0e460d029313]⟩,⟨2,0x3781bd7dce03345bfc58,0x201001110001,[.raw 2 0x3f7d5fd 10 0x12e0223040131020c04]⟩,⟨2,0xb6d4e16e022da68eaba,0x1001001111021,[.raw 2 0x1f7d57d 34 0x4b374b3601c83519334b2f01962d042c012b64240a1f0a1d0a196e1602931b013402]⟩,⟨2,0xc1ead592314d67a1f18,0x1011001211001,[.raw 2 0x1d7dd7d 14 0x1360201340132012d022402230a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t406.length) := [(0x1bf37e928400eea9c4d0,6,27),(0x109dec659b3ac6d17bb24,6,38),(0x682fe6584bb1db5e4be2,10,42),(0x3198a0d13f07b1b46c1e0,13,14),(0x2d235b8cbfffc6aa40ec,13,31),(0x46e5ad399f4339f6b5b0,13,32),(0x30b8402ec623fa8b83b9,13,43),(0x1271b7c95e301efb1632,13,44),(0x294ca9ed51f8d9691e056,13,45),(0x404c8c144a540accd0028,13,46),(0x3591a00ace2e5218acd2c,14,21),(0x724a17105d92b3fb770,14,25),(0x4c9b151e1b9380ec094c,14,31),(0x496926a4a4f93de65e3e,14,43),(0x824eca5d91234c35d7e22,15,48),(0x1ee1c29144f8c57df1fe8,16,16),(0x13bdf6ae18dcb1b3326b0,16,48),(0x2a1fdd804144bb37510fc,17,35),(0x207d538e2f270eaa1f48,17,44),(0x409cd3e0055f4277208,18,43),(0xa91bd70d54c031230a6,18,44),(0x1a57dfddb78b7208fc3f4,19,35),(0x56ad858b62017a4b6593,19,43),(0x7b063f2a7498548a06,19,44),(0x22b96a18395eff6f56760,20,21),(0x28763f699e5ee4c95b70,20,22),(0x7d68066517c244344fa44,20,35),(0x1d5dd16ebe03d2875501,20,43),(0x2b801468deb79de84232,21,38),(0x43e55abf78775dca29d0,21,43),(0x1b518263074212f4c525e,21,50),(0x995aca896dd058a1a8658,21,52),(0x1546ea7caffbcf7316ac4,22,22),(0x2d02f214ffa072c1a2eb2,22,39),(0x12b2a6c2d3e77ce42436,23,43),(0x21769283f64a87ba567ee,23,52),(0x7b2be52410f5569ef9fa,24,54),(0x6f4a40bdaa369e32a1e,25,44),(0x1676734828728c433c03e,25,46),(0x62081b3860bf5e4ee125,26,43),(0x6026948aaa67fb840de2,28,43),(0x183d5ab24629acf43e30,29,31),(0x49821cc0b3589c670894,29,32),(0x38333c060ab10fabe172,29,45),(0x84825915431b8add2fbc,29,55),(0x4a7a56b1eaa9ac2db3cf,30,43),(0x65c63af5d8c19113efab0,30,52),(0xee3b318d0a47809a5a28,31,31),(0x31ae49f312470e8800e44,31,45),(0x1ce0b5860c30e0ee696a0,31,52),(0x7d332a114bc007d3dbc54,32,46),(0x21e9fe44ededfb995e41a,32,48),(0x2734bd54e79ad32ea755c,32,49),(0xfde09858757050f60cb,33,43),(0x1a4bd1c10432a1ed9e2e6,33,48),(0x49a71bc863f6b2d602b8a,33,52),(0x5bd6029134de2e999146,35,41),(0xd22e91066485a91bed52,36,42),(0x6f6452b5eec589cb429,38,38),(0x49b73813ee786cceaabb,38,39),(0xdb0f8c024afdfdd00ff,38,43),(0x59e1b4393e30fd0c239,38,44),(0x2f9d10f1dfe6c1ddc86b,38,47),(0x74ad95610df9169e346a,38,52),(0x29e786b49cb725f41ed1,38,54),(0xa571bc6a71a11ba0745b,38,55),(0x9dabb9bcb9afd1282c,41,43),(0x5cbf4d5d422a3a949072,41,48),(0x6a649fde35dca5ab9dcf,41,55),(0x2aff16ed525bfc1dcd1,42,44),(0x1760c0fc3ab1229077f0,42,52),(0x118fc50b11e98f71eac23,42,55),(0x68dddb6484dcb60d2863,44,45),(0x1d02423197d0c0283da7,44,53)]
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
theorem conclusion : AffineWireTree.Solves t406 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N406

namespace W113Vega13.C12.N407
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t407.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x37e57e1b3abdf74d2668,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13302013702]⟩,⟨2,0x17ea20c99721cb08530c,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13302013002]⟩,⟨2,0x12e7fd8093bc9155c3b4,0x201101111000,[.raw 2 0x3f5d57f 12 0x1330131012e022308013702]⟩,⟨2,0x56346f7003e21c370e6c,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x7c9e36140cf1925892b0,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,0x7bdfefef2ea3c699f81c,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x2001303252571d558f44,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909012d02]⟩,⟨2,0x1c4d5e64569c3cd05d80,0x110010002111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x17cfb6f63905cbebbd94,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x9173d5a15b4a739d43c,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04012d02]⟩,⟨2,0x16a1000421c217eacf48,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012e02]⟩,⟨2,0x2b2323141412c2b5b008,0x1001201111001,[.raw 2 0x1f7d57d 27 0x1936029333012c082b042a281f0a171e160a14321202c515013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t407.length) := [(0x126ac6b36c8c1d6442e48,6,29),(0xafd7a03417e461e04868,6,31),(0x1364bf3d618dc28161c4,6,38),(0x4d225f308477ffb79170,6,40),(0x405da3403232d1412ec18,6,45),(0x25d41cb1aac2a440d2428,6,47),(0x31366b5719f269eb379c,6,48),(0x2bca793cd3204d3866b50,10,31),(0x5199ace1190a8acd9c8fc,10,46),(0x118386482eceb16a86c0,13,43),(0x1d1a306f8775ac65ec0,13,44),(0x3ebcdf210cdaee2b648,14,38),(0x5d22dc58dcde57f1028,14,43),(0x149f5a38f16539fe264,14,44),(0x157457be8431b001abd90,15,35),(0x4bfadd2e6a9e5b3930f8,16,35),(0xbbcba632a3295feeab88,17,35),(0xc10cfa3fe8710eb412,17,43),(0x5bf4eed44dd04561a158,18,36),(0x119141283ced9d0ce4d6,18,43),(0x1ae7050bac70ffc99a8,21,38),(0x83d16f5547f98221f394,21,47),(0x56b5d86a4d1394ec67e4,21,49),(0xc64aa295ddf35a288870,21,52),(0x1896b52a49e2d5ccb5470,22,35),(0xbb0cba10fd8de9a9e220,22,54),(0x8c112ddc1119e36e3ec,24,44),(0xcc580320a08e2815de58,24,54),(0xe7c50d1d89d5a0c5ee,25,44),(0xc39e58da25c22ba994b4,25,46),(0x79d0d73c2dce7767918,26,35),(0x4111dbcd274f551b3808,27,35),(0x3fe4b5a1ef3afec2a0e8,27,54),(0x40df55c12e875ff9050,28,35),(0xc7982deb1a47df22e290,28,36),(0x1550dbb0f708a13cb6218,29,35),(0x42c7bec1f8de15e7dc0,29,43),(0xbc8c3b962565e8933da0,29,45),(0x293bc1d3ce27b5cff0a8,29,51),(0x401e208f925615646cb4,31,39),(0x10a06e66c06bb03e12250,31,52),(0xa2fc5c2b95caf20f8a8c,32,45),(0xc7a51915940e1dfbfd78,32,46),(0x5393c12b05433a81154,32,48),(0xf7345545e40115292af4,32,52),(0x2e986206547bbc1652cc,34,53),(0x2125378cb08b50bb5648,35,42),(0x18b1532a9bc38f9ad6594,35,48),(0x28c2471fe79ea6550e5a0,36,48),(0x61b7b8f228ea4327dbe38,36,50),(0x20d0f6713a050e98917,37,44),(0x17f5bbd90d0f6520f9c,38,38),(0x1bda575a6e2d0af77c5,38,43),(0x1866d955143fc037da8,38,44),(0xa15b76fdb57272da12c,38,47),(0x12469be7e29ad90b6b42,38,54),(0x237c12bd8cbefe56b7ec,40,54),(0x18c8fe2efdbbad016c5e,42,51),(0x3afc93a6b569b2a862,43,43),(0x1c19e7fc94c9db12583c,43,45),(0x6bf89869588eb56868e,43,46),(0x102a5c0fc685a2f111fe,43,48),(0x10a6feb329a8d7f2244e,43,53),(0x2177205ef51ab61ab21e,43,55),(0x1aebed4b9522f4e82f88,44,45),(0x367a9f15c28ff7d75f5,44,46),(0x525ab51616012b8d265,44,50),(0x14117cb5c5a22d4adb6f,44,51),(0x105ea83a63138dd6f3ad,44,53),(0x51a70ce19dd26dcf5f0c,44,55),(0x174530454afe53419141a,46,51),(0xf151cf689e59c983533c,46,52),(0xdd8a69f849f237fcd7ba,47,47),(0x239334defce5b3c7bf72a,47,50),(0x117e1b01686ea10422308,47,54),(0x2c7a60538815f3d59e8e2,48,53),(0x20561cef538fb0cd5b232,48,55),(0x16ff8d3bd88fbffdf5672,50,55),(0x2493c705353b27cf1ae00,53,53),(0x9b8041bd5204d33c22c,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t407 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N407

namespace W113Vega13.C12.N409
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t409.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xa724b2bf2a529605ff4,0x100101111002,[.raw 2 0x37dd57f 17 0x1350130012e012802240223020d013702]⟩,⟨2,0x5d2b2fb0fe7c1d08d788,0x100101111200,[.raw 2 0x37dd57f 35 0x1af364b354b30192e322d082c022b01fa2301aa20141f64171412461104a61b013702]⟩,⟨2,0x1972fb721fab7fa6024,0x102101111000,[.raw 2 0x37dd57f 12 0x1330131012e022308013702]⟩,⟨2,0x82d51c4a55de3ddd4c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x24cd031239c8cfd8b304,0x110210000111,[.raw 2 0x35f7fd5 11 0x1931012b012a1907013302]⟩,⟨2,0xefb03104a8dc76c86c8,0x112010000111,[.raw 2 0x35f7fd5 17 0x13701340130012e02230209020d013302]⟩,⟨2,0xafa0e11317c021ee708,0x1002101111000,[.raw 2 0x1fdd57f 17 0x13302013701340130012e02230209020d]⟩,⟨2,0x394843a28d72ea4598c,0x1001201111000,[.raw 2 0x1f7d57f 11 0x133021931012b012a1907]⟩,⟨2,0x16bafaa65a43b40dc7fc,0x1001101211000,[.raw 2 0x1f5dd7f 30 0x1330202ac3404a630052c1c2b1c2a0529052608fe2304a6226e1e08e515]⟩,⟨2,0x13a988d3ef3581be4848,0x102101010001,[.raw 2 0x37dddfd 12 0x12e02013701330131022308]⟩,⟨2,0x90943fc7e69f8131040,0x101201010001,[.raw 2 0x377ddfd 10 0x12e0201370135012706]⟩,⟨2,0x1faff4816c746bfa2ad0,0x1101001010021,[.raw 2 0x177ddfd 10 0x1370135012d06012702]⟩,⟨2,0x44ea39a0c82a2c4bb720,0x101001010021,[.raw 2 0x377ddfd 10 0x12d0201370135012706]⟩,⟨2,0x8b6d068fa7636fa3d64,0x110101011021,[.raw 2 0x35ddd7d 20 0x1330130012d0224020a0a013701360133022308]⟩,⟨2,0xe2e18011d92a1a5944c,0x1001010100210,[.raw 2 0x1f777f7 35 0x137013601330223080293377d357d337d307d2e062b01260a216e203c1f0a1202ac17]⟩,⟨2,0x62b0c411a375f30b068,0x1001010200110,[.raw 2 0x1f77fd7 36 0x13701360133022308019635062b012901fa2401fa230a203c1f6e1c0a1601fa0a03a915]⟩,⟨2,0x28b5bc8431698a5dec80,0x1011010200110,[.raw 2 0x1d77fd7 23 0x1370134013302230801350130012e012802240223020d]⟩,⟨2,0x1d8fab44e02b8e820424,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x1933012b012a1907013102]⟩,⟨2,0xca4420d388b0ab6d80c,0x1010110121100,[.raw 2 0x1dd775f 15 0x19371935012b19270126190b012d02]⟩,⟨2,0xb14ba2ab586e60af7b8,0x110210001110,[.raw 2 0x35f7f57 11 0x131021933012b012a1907]⟩,⟨2,0x151e2889a3b677120cd0,0x1000110121100,[.raw 2 0x1fd775f 23 0x1937193632331930012b0126322432231911012d020a04]⟩,⟨2,0x22b1e1792a5fcdb133d0,0x102001010011,[.raw 2 0x37fddf5 8 0x12d020132020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t409.length) := [(0x948d447ba1b75ec731b8,6,29),(0x4c32c117924a39f59750,6,31),(0x73f2a9d074a9a0c46dc4,6,38),(0xb58468811ee327febe4,10,42),(0x179769a484c3f3df0c48,13,14),(0x2b2d34c9f79a11e4c60,13,32),(0x766415f6c33971e8b2,13,43),(0x7533d7903429e3f49118,13,45),(0x5f68f97e49414748dbd8,13,48),(0x7fe9ca1b83d5596a3cc0,13,53),(0x9a06988aa3e01dbdeba,14,43),(0x114cdcb6f791acb6f04,14,44),(0x2348d92aabc8dabfae,15,43),(0x88d8316cb72216e7c6f8,15,48),(0x865b97d1cc25bc99288,15,54),(0xb157636973a2f280b02c,16,48),(0x12fa5136ca8edc0af3a,17,43),(0x146543888cfe0b812f7a8,17,53),(0x162e9f75fcb5989ed1a4,18,43),(0x11f98104346276bfc7f80,20,35),(0x79286bae3f2be8b6e6bc,21,54),(0x67e7401b0071683bce8,22,22),(0xfcffc22c0bd71b0b52b8,22,55),(0x32d3938cd6ad3c1e6388,23,35),(0x723e7c719ab49812bd7c,23,39),(0x139dfe535ef425e3580c,23,54),(0x33826371cafee3f1bb74,24,51),(0x2b2d34c9f79a11e4c60,25,25),(0x7bdd95de9155d2f3f1b0,28,51),(0x9c5fbbccc74c975cfa0,29,29),(0x42ac4cd49138c7589ed0,29,32),(0x32a3de77331ede0b85b8,30,31),(0x1220303022a76fdd20d6,30,43),(0xfa2e0e04aa22624fe38,31,31),(0x197ce7c181f07f72f110,31,32),(0x244306364f65f450788,31,37),(0x6cc55704c5f0583cb508,31,45),(0x468b491659945dbc123c,31,54),(0xf33bda2a23d835dd08,32,38),(0x74e447c72cb8505dc8,32,43),(0x1ade5a4df84961e903ec,32,45),(0x3cd950dc8f5a3dfaa84c,32,49),(0x5e672522fcecadb93f8,32,54),(0x69fd86fbf577047d570c,33,54),(0x1c5335efbc46a6c31f48,35,38),(0x19a20d9ce63a3ae06346,35,43),(0x183d97e5254437fb8790,35,44),(0xb7ab815b8a75e6cc408,36,38),(0xad62b9e1470faf9d920,36,42),(0x8d034abfce7204872c,38,38),(0xbca0aed8098d9f0fa62,38,39),(0x2881cc0f26e1d2cf809,38,43),(0x25f58a9a34ade76d58,38,44),(0xb25118d9cabfcad6d3a,38,51),(0xfee46d6b03ceb03ac3e,38,54),(0x23f26a382049ac72bb30,39,50),(0x5892ab4e434b63d472,42,52),(0x1efee0acdc1ad882c29,43,43),(0x918bc4b16c7528530aa,43,45),(0x115a87f2d7c9d85a4df7,43,48),(0xaad16335d5de5cff66f,43,53),(0x24c3b8982e79e03649a,44,45),(0x505d865f55bd678f90e,44,46),(0x5377eab64e05ae15d7e,44,53),(0x81d95559ebe092b9280,44,54),(0x33de6c782e52b1cdf978,45,45),(0x60426352fa332bf96864,45,47),(0x19e653cfcc553cc5d2f22,46,47),(0x109431487c67797105d88,48,53),(0x805bcc3b531cdba70a88,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t409 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N409

namespace W113Vega13.C12.N410
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t410
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t410.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1bafa2ae4e9e362a3eb5c,0x100101211000,[.raw 2 0x37ddd7f 19 0x13702032c032b022a02290226192532167d0f]⟩,⟨2,0xc7f82bc91c5cd227ae38,0x110101211000,[.raw 2 0x35ddd7f 39 0x137020a0401af3602de327d2d092c0e2b0d2a02ac2364225a19018c1614121e0e01fa0c05ee1b]⟩,⟨2,0x71107d6d3e245c10388c,0x201101110000,[.raw 2 0x3f5d5ff 14 0x1340133012e0223080130020c04]⟩,⟨2,0x16baea71cc236a9ec229c,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x57d9853ae7e01c2d8dd8,0x1101201010001,[.raw 2 0x177ddfd 8 0x12e020c04012702]⟩,⟨2,0x1dea009122a77746d9f14,0x1001101211000,[.raw 2 0x1f5dd7f 30 0x1330202ac3404a630052c1c2b1c2a0529052608fe2304a6226e1e08e515]⟩,⟨2,0x1b432a9a952f102475488,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1a2f7e0e6f714f8c18640,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x17899faec204608e6244,0x100010200111,[.raw 2 0x37f7fd5 37 0x2c53704f13601963203db30062c192b1a2a09e2230a1a3c193c163c1207b6190133020a04]⟩,⟨2,0xe4284f0c964c04faeb24,0x110010200111,[.raw 2 0x35f7fd5 30 0x2ac3404a630052c1c2b1c2a0529052608fe2304a6226e1e08e515013302]⟩,⟨2,0x1015599ae01d57b78feb4,0x110210000111,[.raw 2 0x35f7fd5 11 0x1931012b012a1907013302]⟩,⟨2,0x277a79abfeb59c6a9d904,0x100101121000,[.raw 2 0x37dd77f 27 0x13702102c332b032a13261e211e1a02de1401a00e01be0d06eb13]⟩,⟨2,0xcb99c1fcede843122a94,0x1002110101100,[.raw 2 0x1fd775f 8 0x13202012d020a04]⟩,⟨2,0x926836b8eabcb22c9ab8,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909012d02]⟩,⟨2,0x2930715986e029dc4da8,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x1933012b012a1907013102]⟩,⟨2,0x1b4020484bcc1e2265768,0x102001010011,[.raw 2 0x37fddf5 8 0x12d020132020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t410.length) := [(0x599abed5d94f65af0fc,3,41),(0x4372993267bd441ea38f0,6,27),(0x1c5afc660db94842bf09c,6,38),(0x10b03c474775a76ad58f0,10,42),(0x1017a178817ce8dc0faf0,12,44),(0x38d01f8c669c0a7729f70,13,14),(0x470b893cb4f08f620758,13,31),(0x2a541c9486502146c58c4,13,45),(0x191d812bfb426496ce240,14,32),(0x8dd7d46a729ee1119508,14,43),(0x2f3ce4a03d1403156e64,14,44),(0x3e9732a4c19e094a936d8,14,45),(0x26a817c69496ee3bbee4,14,55),(0x7a20bcf76cf5e72c2446c,15,48),(0x2ae0dce3cad57c435f38,16,43),(0x905012b6d55cef4e69ec8,16,48),(0x885501c16ee3a9af78338,16,53),(0x1cdda77838239b7b85a5c,16,54),(0x10799ca8a2cbc7813fa8,17,43),(0x55f5a83bccd82586d0e0,18,43),(0x19c65c60b7125a5cf7054,18,55),(0x14809735bcd56ef27f148,20,21),(0x35adeed98fefb864a8f78,20,22),(0x66f240e26d6d5955f6a8,20,39),(0xcf75729d7870e2f9580,20,43),(0x7ec453749b3cbba2c6e8,21,27),(0x4f02936194e3e6fa9ec,21,38),(0x64955148584f8720d5f38,21,39),(0x16d81dd16b40cef9f0c38,21,47),(0x3039995b910fe9292058c,21,50),(0x428d9ca368851b3425eac,21,52),(0x166739047f7e8e77ca5bc,22,52),(0x175f5ae44453b19eb4cb0,23,54),(0x5bbf4383de435bd5998b0,25,46),(0x8ff4204be4391f73a94c,26,43),(0x1b2900f8e27a53e32e,27,43),(0x3e0f0a43eb5e73a5d27a,28,43),(0xe0ae9a017354a39dba20,28,47),(0x13e3048b21f5c1ab9f28,29,29),(0x11ffb3c8299c0f1ec57d0,29,31),(0x2e95a88a6b3ae24b4c0e8,29,32),(0x492a61e399e6f89919cf0,29,55),(0x1e284eeacde2794e2826,30,43),(0x4a48019f5b46f12ae2518,30,54),(0xa73ec6dc3d2b2ff645c0,31,31),(0x14c347d0dee553a8dee8,31,38),(0x404ba7dbee89c073cbd20,31,46),(0x19f1525c069b936428a20,31,52),(0x1e5f3ee3a3231e4ab6c50,32,54),(0x1f44ae1a5a3b22a84f7e,33,43),(0x300789ae1354aef7a1680,33,48),(0x240942c17a7fe36ccaf50,33,54),(0x1f0bd5f01ca3a218eb42c,33,55),(0xb9ac410c436abb5f78b0,35,44),(0xe4d1b2fc846a2e733114,36,38),(0xbe822b97613164f2f18,38,38),(0xef7c290a14e1ba033eb,38,43),(0x5670c5140e3aeac717e,38,44),(0x9064e0ec136693190bc,38,47),(0x1aea9cc427cc401113b36,38,51),(0x3eddd0379417fa9dd6c3c,39,50),(0x74b6f06ccc9dbf9f56b,41,43),(0x2f79d9068b7bb35bc28,41,51),(0x2487c2746b1edcd85be,42,43),(0x3b53795379f5a120feec,42,49),(0xae5abf9bd01ad6f8933e,42,51),(0x21ac700e4be4551bd47a,42,52),(0x900aadcaa914a4e7da4,44,45),(0x8c0cfa1f323f65045766,44,46),(0x676080d02f5180879c1c,44,50),(0x98cfa52356846bc5afb8,44,51),(0x4776d99f2ebb076b7254,44,53),(0x5d6fb4f00d5399aa6880,44,54),(0x25e5515076701fc304b20,48,53),(0x17dc2261e1c9f4cf708ae,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t410 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N410

namespace W113Vega13.C12.N411
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t411
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t411.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xe7a662fb14bcc194,0x1002101111000,[.raw 2 0x1fdd57f 8 0x133020135020b04]⟩,⟨2,0x223520831ceba01be6,0x1001101211000,[.raw 2 0x1f5dd7f 30 0x1330202ac3404a630052c1c2b1c2a0529052608fe2304a6226e1e08e515]⟩,⟨2,0x2fdfeb47122e20222c,0x100101111200,[.raw 2 0x37dd57f 19 0x192e012c0126322432233203190d0135020c04]⟩,⟨2,0x2232d5f91acd2c7336,0x102101111000,[.raw 2 0x37dd57f 14 0x1330131012e0223080135020c04]⟩,⟨2,0x59c3938665bf7b9ce,0x201101110000,[.raw 2 0x3f5d5ff 14 0x1340133012e0223080130020c04]⟩,⟨2,0x3a3671dd6fcbda9a1c,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xe5f68422e57b606aa,0x1110010001112,[.raw 2 0x15f7f57 16 0x130020c0401350133012e022402230a]⟩,⟨2,0x12a3db8e831d324fe,0x110210000111,[.raw 2 0x35f7fd5 11 0x1931012b012a1907013302]⟩,⟨2,0x3b6ebb95fc84d68a4,0x112010000111,[.raw 2 0x35f7fd5 8 0x135020b04013302]⟩,⟨2,0x18e659c06879bcf1b0,0x110010002111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0xb30d0b47083c8b00e,0x1101001210001,[.raw 2 0x177ddfd 10 0x12e0223020c06012702]⟩,⟨2,0x4e71d737d50059b10,0x1110010001211,[.raw 2 0x15f7f75 21 0x130020c0419351933192e012c012632243223190f]⟩,⟨2,0x66e1671a3e123c9f14,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x4d2b2b1daab6bcd6e,0x101201011001,[.raw 2 0x377dd7d 18 0x12e02030401350134013302240223020c0c]⟩,⟨2,0x1584b15f0e9328a6f8,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909012d02]⟩,⟨2,0xbc1ee779fb56422f0,0x110210001110,[.raw 2 0x35f7f57 11 0x131021933012b012a1907]⟩,⟨2,0x132e4ff55bacb4efc2,0x1201111001,[.raw 2 0x3f7d57d 8 0x128020134020c04]⟩,⟨2,0x19c80fe048fc0b01f0,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x1933012b012a1907013102]⟩,⟨2,0x456a1cb2343027b04,0x1001201111001,[.raw 2 0x1f7d57d 23 0x3a9330b2b062a0a21321f0a173c163c1203c211013402]⟩,⟨2,0x273c65ce9e44ab93a,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04012d02]⟩,⟨2,0xe9585ab078d6e1504,0x1011010200110,[.raw 2 0x1d77fd7 20 0x135013401330223020c0a012e02240223020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t411.length) := [(0x3a98b20769df744bb0,6,13),(0x47ae04c7f7995a4d28,6,38),(0x1a2a6f3ab9fbaa231a6,6,45),(0x9bfa499021a2cd1480,12,15),(0x22144d8727fb6e8ba,12,38),(0x300676848fcaba155e,12,44),(0xb387270ccb7ef739c,13,14),(0x4c504a1a4e30c9052,13,43),(0xd11b9f505f9eca8232,13,46),(0x427c0bb65721f3fcc,13,48),(0x8a55dbd025cdcbdde,14,43),(0x17a3237289914fbe2e8,15,35),(0xc480e5423780f08b72,15,48),(0x99dc6e8700f21a02c,16,48),(0x14e476069f720db2e,17,43),(0x282aaf537bf6922738,18,36),(0x124cd06dfa53b3f584,18,43),(0x25a15a85aa7b46dc24,19,35),(0x1443841d40013d2e730,20,35),(0xdca627f1ce399ab650,21,53),(0xcc525b5d69c3f366a,23,53),(0x2eb5e0adb4efa7604,24,35),(0x15420c3639053b1730,24,36),(0x8848567278c0cdfc44,24,51),(0x1eaf10d2d597712a,25,43),(0x65abe532b3bd66770a,25,46),(0x10826efc380c6e94ec,25,52),(0x43d35e879c85481e2,26,43),(0x17908043f09c4b1e610,27,36),(0x55fed03142276cfd3a,27,51),(0x311badba240126e4c,28,43),(0x92e85ca8863379b352,28,51),(0xc3ac97238fdc4ec748,29,35),(0xefc2458134c427d54,30,31),(0x3b693abb823d88d1a0,30,36),(0x1d89ea71e7157cc04,30,43),(0x6ba4f7cc891c5f01de,31,45),(0x2241f9aba19a1aad2,31,47),(0x3117d65b7b643710cc,31,48),(0x2001a3c696e08a437a,31,49),(0x5d55456c5fe3409cbc,31,52),(0x804a572c98027db3e,32,38),(0x1343d54ea9a43b11e,32,43),(0xd3abe7972357fcd6f8,32,45),(0x13e4a8112ad18291412,32,46),(0x2809287be973ba01ee,32,48),(0x778c4200e6b6de03d0,32,49),(0x7d929d4197cee33db6,32,52),(0x1c0ad509fb170c54e6,35,44),(0x22b4199b34ee50308,36,38),(0xe4f9561f5b78a78852,37,53),(0x2097a23798ebb86e,38,38),(0x138dbfed7bf86ceee,38,43),(0x3daf7830f493565d,38,44),(0x13dec4ed126a82a1c4,38,47),(0x12ec6fdd8d14dae7bd,38,51),(0xb378a62aea7a3e3683,39,46),(0x11a4fae942dff631,42,43),(0x1402cc6a497612bb70,42,51),(0x8b5c4e135edc1994,43,43),(0xdd9aba1362b7f8fd8,43,45),(0x60622bcc7e2636f15,44,45),(0xd05181a65a2945b50,44,46),(0x39c0aae0de0a0c06c,44,52),(0xbd68761a79d7fee28e,45,45),(0x20ccc999a72f8fedeed,45,47),(0xe9ce03fd53dd494685,51,53),(0x1c9161fab4f1d90f2cd,53,53)]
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
theorem conclusion : AffineWireTree.Solves t411 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N411

namespace W113Vega13.C12.N413
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t413
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t413.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x12637050b615ddaf2,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xa1f31f04e29705e,0x1101001020011,[.raw 2 0x177dff5 13 0x12d020c04012b192701261907]⟩,⟨2,0x30c78d413e6e33d6,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x76a8160944009d1c,0x101001020011,[.raw 2 0x377dff5 13 0x12d02012b19270126320c1909]⟩,⟨2,0x16c609b46ed7a9c0,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909012d02]⟩,⟨2,0x80887abbef3238f2,0x110010002111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x65794dad3402554,0x1101001210001,[.raw 2 0x177ddfd 10 0x12e0223020c06012702]⟩,⟨2,0x74a04f2c68926ece,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13302013002]⟩,⟨2,0x353d549c64b7563e,0x1001201111000,[.raw 2 0x1f7d57f 11 0x133021931012b012a1907]⟩,⟨2,0x4d01413b9062e6ce,0x110201011001,[.raw 2 0x35fdd7d 11 0x135021932012c01291907]⟩,⟨2,0x4d874d721d4e1f40,0x110100121100,[.raw 2 0x35df75f 13 0x1935012c012632221909012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t413.length) := [(0x481bc1cd0afa43c68,6,7),(0x202a1a29a0330120,10,14),(0x52cd1da99b9ed338,10,22),(0x815fd16b06c3d1294,10,50),(0x39f66704f016ceb6a,10,52),(0x349c84fb877d4f62c,10,53),(0x1864895f7456cb478,11,12),(0x34c0dc91636b3ce9c,12,16),(0x20c703b0acee4c45a,12,43),(0x1ae1e9468548ec,12,44),(0x1b6790767abb39caa,12,49),(0x1b37186d1a9db6d48,13,35),(0x792336c55545cc0,13,46),(0xc1b9ef0682a373a4,14,29),(0x4271a9b23cfa10d0,14,35),(0x81a4e78b37eb016,14,38),(0xd90fddf60bffd78c,14,39),(0x10b18de9cc13686,14,43),(0x6dd31fbdf1e69b4,14,44),(0x26375139745f845a6,14,49),(0x84285fe81278288,15,44),(0x7361adaadcbca92d8,16,35),(0x3f52ff69fd33998,16,44),(0x23f34ef1dfdb5f6,18,44),(0xcaaacd2e74393b00,20,52),(0x511ae66166d433d8,21,21),(0x1158a53bb18a73b8c,21,39),(0x88d9d98fe50edf4c,21,46),(0xfa5d92f21c874110,25,35),(0x241ece02dcbb2a0fc,25,46),(0x11e8b0c4ab9dee26,25,48),(0x448dbd0efe57b88,29,44),(0x67aed46581d5d6e0,29,52),(0xc935298da1ba5444,29,53),(0x1da463c9afeee0730,30,35),(0xdc70b96ed332ad4a,30,46),(0x5585e64af1bebfac4,31,35),(0xcc64e9c5e0e30cd0,31,39),(0x40a64144586c4066,32,37),(0x8db6080d1147396,32,44),(0x494219cbe0d363306,32,46),(0x4a9b45acf9ff1fc8,32,48),(0x64c2153db13a9640,32,53),(0x1236408c4a31e084,34,44),(0x1f7ca6a347624ef40,34,53),(0x9113e9a1f86ba11c8,35,36),(0x2658dfa1bc2c0bc,35,42),(0x1152356959eb55162,35,43),(0x269ed9136bc4a028,35,44),(0xeb444f876db400130,36,46),(0x7e950a7fed8b0f390,36,48),(0x192bdd5a88748233ee,36,49),(0x11aafb6bd1d204a7,37,43),(0x496598d9a60930a27,37,53),(0x3245ddee2cc1006,38,38),(0x1b509b7ab78da32,38,43),(0x207e0e043aae744,38,44),(0xa22c0b802ed5bdc,38,45),(0x6a26cb7b079068,38,46),(0x501ac0371bffc62a,38,52),(0x59140b941b5475487,39,46),(0x1594e264572bfc3cd,39,50),(0x2cc6bf03b70c2494,39,52),(0x827f5064ab504c38,43,46),(0x703704d5883c72d8,43,48),(0x214f01adb3914e66,43,52),(0x2b5cf596334d6876,43,53),(0x22fc32955353c66a,44,45),(0x1fd1b2383c86ce51,44,53),(0x33b1140dfa93f3e55,45,45),(0x24a41fe86c5a059fa,45,48),(0x2872481be92eb59a8,45,52),(0x73416fdb5047210f1,46,47),(0x8c39b7b9b5df1b0e,46,53),(0x2412bdbca3fe0ef80,47,47),(0xfb1fb2c7d93f5b0a,47,50),(0x460847dc00c9bef96,48,49),(0xab16f8330581ce08,48,51),(0x2a8c703f5d584297a,48,53),(0x212e7e9a1417818a6,49,52),(0x2125c727f881d7703,49,53)]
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
theorem conclusion : AffineWireTree.Solves t413 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N413

namespace W113Vega13.C12.N415
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t415.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4f8ab7561cb96c1bfaa92,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x8c2b924c0e751d279c3c,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1abaceafff0425a0ffd1c,0x1002101111000,[.raw 2 0x1fdd57f 12 0x1330201350130012e020a08]⟩,⟨2,0x2552f0624d4c250d857be,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x1933012b012a1907013102]⟩,⟨2,0x304b87e3381e72e808cbc,0x110010002111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x24fd114935236ab67760,0x1101001210001,[.raw 2 0x177ddfd 10 0x12e0223020c06012702]⟩,⟨2,0x12ff87b7c2c1e3c76551e,0x1000110121100,[.raw 2 0x1fd775f 19 0x193519341931012b01263224190d012d020a04]⟩,⟨2,0x1c34f87b3ae33e16d0cbe,0x1001010100210,[.raw 2 0x1f777f7 33 0x135027d36323419323230642e032c092b02265020641f0a11280e01c80c02ac1b]⟩,⟨2,0x285cf1849eb97a68d1660,0x110100121100,[.raw 2 0x35df75f 21 0x14361430142e012c28221020021c0a0f4111012f02]⟩,⟨2,0x3e6f161059a4335dc8a2,0x100101211001,[.raw 2 0x37ddd7d 16 0x1340131012e022402230a0135020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t415.length) := [(0xc3aeb9a4d12b8cbd6fe6,11,43),(0x1185ca1f0de501509e3bc,11,44),(0xcc63110246e9c7e8e1158,12,15),(0x244c0b68677ff8790dd30,12,16),(0x223522e3d1814459731d58,12,34),(0x380ba837def42876e453a,12,43),(0x197ea099775f4ef763080,12,44),(0x11ae78a5e7cbd2217077c4,12,45),(0x9bd58f1590cc2120424dc,12,48),(0x2b1d68098af10a89bfcf2e,12,54),(0xd64d5d737b5fd30ea210,13,45),(0x4c33bcb889f8affb579cc,13,46),(0x762b3934d6438989d36d0,13,48),(0x3747ce6b0833ec3c6a0,14,32),(0x8599e63bf2736dbc7eed8,14,35),(0x5650af7ac2a19cf22b06,14,43),(0x557d7da14934fcadb2704,14,48),(0x8788e9fb03be697c468a0,14,54),(0x4fd8b1521eba10f6a3974,15,35),(0x7bfd84240f5921ea636,15,43),(0x17ba7297c47c2fcbaa4c,16,43),(0x1ff8b99f9d176e3ab4ca2,16,48),(0x899510dbf02288b410da,18,43),(0x133b4334c2e0fdb3a7038,21,21),(0x1187aa55a9994e4813304,21,37),(0x3d6dc2d429eca771025be,21,46),(0x8f9a27707e13cf317536,21,48),(0x2769c6a6b640a4e63820e,21,50),(0x14af02b92494d545f1934,23,35),(0x6ab60f4d4bba84506f1b4,24,52),(0x3c6dbb1b7d690db0dd534,25,46),(0x6b32f6069139f15e924e,25,47),(0x3cd019c0e0750e1102ea2,25,48),(0x1360ac4ec49e47f175a7a,25,50),(0x14a68155aa068a4dfb35a,25,52),(0x17f285a04208e454141b4,29,46),(0x1ab3e56baa41dea1789d4,31,31),(0x11f1e2bb673b217323284,31,35),(0xefd333e16f873fe7a072,31,37),(0x1190ae7c39c0e8c7cdba0,31,39),(0x16c19bfb1232a5dc28790,32,32),(0x207431ba772061049fa6,32,44),(0x12c2dd6757de67bc822d7c,32,46),(0x9d7e2befb044695571530,32,48),(0x4691169801dae0f9f3e98,32,49),(0x33ebf5af1e85cec1f08ae,32,54),(0x4d3b5e260f084ac178d2c,33,35),(0x94e1b39b87ddda262c7a,35,38),(0xa6d722d298ca4105e278,35,43),(0x1b62de5b37e073e3e962a,36,38),(0x1b68ad8cd8177b48232514,36,46),(0x25308654365b8fd3871bc4,36,48),(0x16e4151dae6837076b6318,36,49),(0x2793165bb2b63576bf504,36,53),(0xf785388d714b3641c851,37,44),(0x3c31598db578e6e88cb57,37,50),(0xabe9559b810e0d1ff66,38,38),(0x9394843f591db2c510e,38,44),(0x5e3e1b47015f16ba0683,38,47),(0x5e2856d82c90a337c9b6,38,51),(0x524e29c66dea24953c12,38,52),(0x8e7f1d2d9e498318aa475,39,50),(0x56c0df10e194a6992eaf,42,54),(0x5657fff936f575b3d23,43,43),(0x487fa161de8304cbfe7,43,44),(0x31a475b60619ef1c0d1b,43,48),(0x509a10d33a04e5dd526e,43,53),(0x3a45df1f1177efd22494,43,54),(0xb5485e6a18fde2f7833,44,44),(0x198e8e51312750a7bf7c,44,46),(0xb5ccb4db1ddd705ee993,44,48),(0x11a6432cb6d1dd58c905,44,49),(0x648b54014ca3d38281b38,45,47),(0x674f0bf27e66b7fedec65,45,52),(0x15cad8add391fa9d7feff9,46,47),(0xa2f45d43204c1275e7c08,47,47),(0x1260782a4d0a6988ed716,48,52),(0xee9bfc6d08e41a120b66d,49,52),(0x3e0c2da5497e99647d32e,50,50),(0x44bd4476ca1635f17fa70,50,53),(0x86ae28c47628b529e7d8e,52,54),(0x6f0c81c69e5d647784116,54,54)]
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
theorem conclusion : AffineWireTree.Solves t415 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N415

namespace W113Vega13.C12.N416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x519832707827820aa7a52c,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x8583656dead74e59c211b8,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1d17f558ed61125622065c,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x1933012b012a1907013102]⟩,⟨2,0xcb4a6992889077c823fb2,0x1001010200110,[.raw 2 0x1f77fd7 19 0x13502053405301e240a230220061c020d140f]⟩,⟨2,0x1f99ae1bffd0c52e5ee59c,0x1001010100120,[.raw 2 0x1f777df 14 0x1350201340131012d0224020a0a]⟩,⟨2,0x9e2772e6f422cf95e092,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13302013002]⟩,⟨2,0x364f05e66b2a5a86cad5ea,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020136020a04]⟩,⟨2,0x18c8bbe0ffa7b088188798,0x110010002111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x16d7e943c90b000a216a16,0x112010000111,[.raw 2 0x35f7fd5 12 0x1350130012e020a08013302]⟩,⟨2,0x85c0cdfe48e9bb95c83c0,0x110101211001,[.raw 2 0x35ddd7d 19 0x53405301e240a230220061c020d140f013502]⟩,⟨2,0x43a327a86ef837ed039218,0x1000110121100,[.raw 2 0x1fd775f 19 0x193519341931012b01263224190d012d020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t416.length) := [(0x1ec9eff14aff8dc46747130,10,27),(0x1405e9a2e56207c9811981c,10,40),(0xcac5a1739ca8b548537404,12,15),(0x182547fc0373255c31acb5c,12,16),(0xaad31c91c24bbfae17f388,12,35),(0x6fd87998967e3f73c2a070,12,43),(0x124b7b49a966ff9872041e,12,44),(0xaa45558f114453c757a7f2,13,45),(0x909ef20302c17e574bd0c,13,46),(0x47fe91d35256291dad8d98,13,48),(0x2969249a83f439170d3cba,13,52),(0x7796876efde536f12b81fc,14,35),(0x1a413f0711ad413e8f23b8,14,39),(0x5db2fc0bbee37f218f0d8,14,43),(0x4b4aa130da44375db81ef4,14,47),(0x1e2e36ae33ee4090abc916,14,53),(0x9dbd2e05541d7284dba64,15,35),(0x3553f5fb5cb4d56cfae63c,16,32),(0x2177e019b5101cbd4ee44b4,16,35),(0x152816e0bcb6d4b326f360,18,32),(0x298b6115911429b05b7d4,18,36),(0xa8ef8741db3ff94dbcb56,18,52),(0x3672e20ddf0395f3f7d686,20,52),(0xbd5505d204030d681a95c,21,21),(0x10e40adc8eb32bbca3d968,21,37),(0x4373ed8d266914becca9e0,21,39),(0x2e1c63e52144214d1609b0,21,50),(0x57b90aa89f5b3428504de2,23,52),(0x3a1d875ad99e670a08ce4c,24,36),(0x342f1781728c6930484560,24,52),(0x83d5b5e1fb6681762566b0,24,54),(0x121564181ce55f6e0c75808,25,46),(0xf494db065dbe85c1311680,26,52),(0x7ac4efdca80a935a77a90,26,54),(0x332397395fe5f3be622d06,27,54),(0xbb8131d04a2c7bbbc0098,29,29),(0x8799aa4df00dca6a7dfce8,29,52),(0xc710a077a0161e0e0f6e0a,30,54),(0x295bdc2ef09001b2a3cd6,31,39),(0x1ee30f61d9a07594da4160,31,48),(0xb22cc0113466886e4c97c,32,32),(0x3b51150f1de56de4b0376c,32,36),(0x998e3ede310bca2817831e,32,45),(0xf42adf6a010e63f01db3d0,32,46),(0x38c4c3b96c73c78d04dc24,32,49),(0x37c68a8484924ee23de1ef0,34,36),(0x3fdf677f62ae412847f416,35,43),(0x3ab3cedc51170b7cdaf50,36,38),(0xb2dc058bf41a559624dfb8,36,45),(0x5a0623c60577c06b11cc624,36,46),(0x71d789bd222add96d9e20ec,36,48),(0x1f43593d456ad3b4de0ae0a,36,50),(0x62be03eecd132a0ee6f079,37,39),(0x2c8b30044d19a21b9325f,37,44),(0x125950d4212ca4294d18b,38,38),(0x234c7b4569ba319e7769d,38,43),(0x16d4f779eec13e7be59eeb,38,52),(0x4b7db6eff00a4a5f53d59,38,53),(0x13b3dc8cbb2436b1397667,38,54),(0xcfef5d708b1a21b46cfbca,39,46),(0x20e641184270cd6d8522a4b,39,50),(0x22a7aab65e7dc3653d0f65,39,54),(0x634c52e7624e44adf9a7e,41,52),(0x4d853fbcacb2d5170c0b,43,43),(0x2059fc60a89339c37bb5,43,44),(0x192fb19a4d0478e5d3fd30,43,45),(0x29c4a8bf6a9e54848b1969,43,46),(0x1cd4adc142fc05c1eff365,43,48),(0xf42a590ba1fa8c5ab268b,43,53),(0x8a5994d0cc792a4297f3a,43,54),(0x336c005d9f4f2ab6a853a,44,45),(0xc963e2497696ab1e975d8,44,46),(0x29e135333efec50867b2d,44,49),(0x997f4a682f0b6d1cd7b24,44,54),(0x87675068b21a9f1737f020,46,47),(0x64a3ee355891bfe6e52ff6,47,50),(0x4293c5c09500a73601b993,48,54),(0xcdb5dae81f709483053ced,49,54),(0x2cb8cd5a2dd1e8bdb0f2b8,50,50),(0x6f624df11a2ef871f13b96,50,53),(0xc99a087bef4f5c3b3c90ab,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 111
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
theorem conclusion : AffineWireTree.Solves t416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N416

namespace W113Vega13.C12.N420
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t420
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t420.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xe1712465e395f8ce3d22,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1c0a02336b015a985656c,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x2db6b5cb3c473e4f82b06,0x110100121100,[.raw 2 0x35df75f 13 0x1936012c012632221909012f02]⟩,⟨2,0x1ac27fd91b48390a49084,0x102001010011,[.raw 2 0x37fddf5 10 0x12d0201350133013206]⟩,⟨2,0x181a9e7de59c9b3ea0b7c,0x110101021001,[.raw 2 0x35ddf7d 23 0x136020d2c0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x37143301537f162a9d34,0x1110010000211,[.raw 2 0x15f7ff5 13 0x133020c04012c192801261907]⟩,⟨2,0x2822a4108a95e44964b34,0x1110010000112,[.raw 2 0x15f7fd7 8 0x133020c04012802]⟩,⟨2,0xa10c9e52119fc773eed6,0x110010000211,[.raw 2 0x35f7ff5 26 0x1330232367d354b32092c032b0226281714154611320602ac15]⟩,⟨2,0x2054df8c4c943b8efdd0,0x110010000112,[.raw 2 0x35f7fd7 8 0x133020128020c04]⟩,⟨2,0x24426846fa7259a5172ba,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020904]⟩,⟨2,0xe20839fc7dd1af0b51d8,0x1001210100110,[.raw 2 0x1f777d7 11 0x1932012c01291907013602]⟩,⟨2,0x17e062675b47b3ab0032a,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x492fbb2ee2ebd4ab047c,0x1200101111000,[.raw 2 0x1fdd57f 8 0x134020133020904]⟩,⟨2,0x4f0ae206aeeeb41d0a4e,0x1001101111200,[.raw 2 0x1f5d57f 26 0x32367d354b32092c032b0226281714154611320602ac15013302]⟩,⟨2,0x8dc31c88a2f7645adde6,0x1002110101100,[.raw 2 0x1fd775f 10 0x1320201350133012d06]⟩,⟨2,0xffc9834f7f6338916e2,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0x568b91839247673de16c,0x1101111002,[.raw 2 0x3f5d57f 8 0x128020133020c04]⟩,⟨2,0x8d967ceb62a8343e8ca,0x1201001110001,[.raw 2 0x1f7d5fd 10 0x12e0223020c06013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t420.length) := [(0x268818d08de7a64fade0a,6,41),(0x1007b0bf466fee6ddd628,13,18),(0x135c1352fb222ee63888,13,23),(0x39b8a0467421a51e3df68,13,45),(0x35fe41f1fdeea84aef00,14,25),(0x16fb3038cb6a4b62772a,14,38),(0x7e194257c848144a410,14,43),(0x4496c05e24b3e8e4955c,14,44),(0xc388e84c0a8937e5c67a,14,52),(0x31582189bf4df16094df2,15,52),(0xe324a96e13971ffa0e44,16,31),(0x2477a9261e33a4db110c,16,44),(0x3754e2984ff00f7814b8,17,44),(0x2fe80d2591655da0d2e08,17,52),(0x15b8dd4918a24fc79cb50,18,35),(0xc8fd1a78a567473d6aa,18,43),(0x6b29df6366ee3de9c0e,18,44),(0x41fa5f66b313c9897c1ac,18,52),(0x3930e2c71ca8a2fa71a4,19,44),(0x37c485ee9ebba25078614,20,50),(0x12e5e8cf7cb34c2403b64,21,37),(0x2b83ef8423bf0911634a,21,38),(0x49a32de717be8d3c6da0a,21,49),(0x2d4ddba5b540e37669978,21,51),(0x790626ce7bf9ecabd674,22,24),(0x2c021b17168773d56396,23,51),(0x29cb24b2db696e44c1124,25,25),(0x29e8b621308aec8d5dfc4,25,47),(0xbe789469baadd650fe582,25,50),(0x4b1a56dd0d5cc09f0fce,26,52),(0x135a2a5d38fd6145cf770,27,35),(0xcd105371147b358df09c,28,32),(0x169007f684909ee07f3da,28,45),(0x51863f8a024513e2241b0,28,53),(0x1aa26ff934a4beaf46998,28,54),(0x844050c04ecd201a36f2,29,40),(0xadd3504d3ccbfea6ce,29,45),(0x10f39259467774b8d44d8,29,46),(0x42b16bef384160dd120,30,31),(0x1148a13ebc56f5b6e035a,31,39),(0x499ee4125cf84e13c9faa,31,49),(0x17e36e6f03dad4cfc278,31,51),(0x1079db781ac156d45d90,32,38),(0x11796360fc707a83d3202,32,51),(0x634d0975de4e1ef10b1f0,33,35),(0x295ba80280180db4ee4b0,33,48),(0xe1ac677bd91beb207e0,35,38),(0xc623ccd764a588484902,35,42),(0xb937b0466b4a29179aa,37,43),(0xbb00ff82c8459dee0ae,37,44),(0x876ac409cd58a98b9ec,38,38),(0x7cbeccf8ad1eaee9fbb,38,43),(0x17ecc42b2006f04111e9,38,44),(0xf1b4310bbadcc89a0919,38,50),(0xab6ed0f0951cbcd85848,38,51),(0x18705e4ef5ce1f23246d0,38,54),(0x1337ffaf329d61660cc6,39,42),(0x576deaf43bf7f0cddd31,41,46),(0x97ed8a60ff0480dfd4b5,41,50),(0x9505ba99d282120d8efe,41,54),(0x64a434fd0acadd83d39,42,44),(0x4fc5a7573e8a2267dfb4,42,51),(0x81bd418676f7a1e0e6ad,42,54),(0xd4efec0982789490b475,43,45),(0x4599c9e8c96d5f037104,43,48),(0x4c9742e53568e226dad1,43,50),(0x14db5d6d81023e135f921,43,51),(0xabc33f2d7928c7262a24,43,52),(0x9b9588295adad7c61601,44,49),(0x3aaaf18186407ba48414,44,50),(0xd0a4b9560047ce71b079,44,52),(0x70b78d06240feaaa764a1,45,45),(0x3eee5e4afa380393aad71,46,53),(0x8f59ec39f2bd977f07bee,50,53)]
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
theorem conclusion : AffineWireTree.Solves t420 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N420

namespace W113Vega13.C12.N421
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t421
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t421.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1b7b80f4bf093bcf20,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04013302]⟩,⟨2,0xc424e10e73323c3e20,0x1001101111200,[.raw 2 0x1f5d57f 24 0x7d354b32072c032b142028173211140e320601fa13013302]⟩,⟨2,0x33db6e19fe65f5d5c0,0x1201101111000,[.raw 2 0x1f5d57f 8 0x134020904013302]⟩,⟨2,0x29362fd003498696820,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xec140e34831e34a500,0x1110010000112,[.raw 2 0x15f7fd7 8 0x133020c04012802]⟩,⟨2,0xf24dc470fc418a6a20,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020904]⟩,⟨2,0xe6715c25111accfa60,0x100101211001,[.raw 2 0x37ddd7d 14 0x134013301280601360135013306]⟩,⟨2,0x33dfced0feba7b360,0x1101201010001,[.raw 2 0x177ddfd 8 0x12e020c04012702]⟩,⟨2,0x46f1db9abd83612200,0x1000110121100,[.raw 2 0x1fd775f 19 0x1936012b012632243203190b01350133012d06]⟩,⟨2,0xa07a0ba3d135d4e740,0x1001010100120,[.raw 2 0x1f777df 12 0x1360201350130012d022408]⟩,⟨2,0xfe1442bcc34387b40,0x1011010200110,[.raw 2 0x1d77fd7 14 0x136013501330601340133012806]⟩,⟨2,0x23bdcfa23bea9ecae0,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04012d02]⟩,⟨2,0x6ac1fda95d4c320c80,0x1201001110001,[.raw 2 0x1f7d5fd 10 0x12e0223020c06013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t421.length) := [(0x42f1230ad912447af80,3,13),(0x2bf37134f14000d880,3,16),(0xde49a8028bf632f4740,3,36),(0x51610f577a744ca286,3,43),(0x6572d7f7a14fade7220,3,49),(0xf87cd4e761ed5b6e0,3,51),(0x26c648c99a40e38c880,6,13),(0x22187b30954e4074cc0,6,25),(0x53da7f509748ff77280,6,29),(0xf445a98c7a5dde3080,6,32),(0xe8eafb559f7845e920,6,38),(0x1188586836818a24120,6,39),(0xdd8308243d11e210680,6,47),(0x16c07c191ba0e62f9f40,6,49),(0x643fb36fe87ffc0e700,6,51),(0x245a28f33a9dfd3af00,12,35),(0xb2009ed3d3f072f9e0,12,44),(0xa002d31f6c11709a00,13,35),(0x471b6588875d61ffe6,13,43),(0xd9ad334f7594c9c480,14,35),(0x11b03611607f105142,14,43),(0x10453e5a8d9546371c0,14,47),(0x35d1600834ea4915680,14,52),(0x241fe16cf5329a73600,18,35),(0x12ec5ba80f6a181ed4,18,43),(0x4ae2a1a0762f6a80be0,18,52),(0x1718cecef8b57c73da0,21,47),(0x5949463fa686f4c400,22,52),(0x1fdf946a25e35244ee0,22,53),(0x8a534b8c3a87fba,23,43),(0x56ec3cd7e6eff1daf00,24,35),(0x7d8b3c12ceb1b543c0,25,46),(0x33e69db060264844700,31,51),(0x31c0846ceed9a24300,32,32),(0x8be3be0dfc45bfc480,32,36),(0x1505919c575bf55fa0,32,37),(0x564e980344900865640,32,46),(0xc40e5d80a7369f7340,32,47),(0x1fa422ebde648ac70c0,32,51),(0x2874ee8c9686d1f2c40,32,52),(0x5de971e0c2d68b1a40,35,42),(0x7f68563f58cf26c348,35,43),(0x26f380a81089baaef00,35,53),(0x7ac1faaa9896e16e800,35,54),(0x8dacef6e07ab3ecf1a0,36,40),(0xd3455bf94814f0a5080,36,46),(0x1c46f256164ef0be0,38,38),(0x6110505ebe045cecf,38,43),(0x5a611159c8d98abe0,38,44),(0x5b1ddc58191cc6c4f0,38,53),(0x14508e280be1821d940,39,40),(0x8a9e6d2344a953d430,40,47),(0x4b817e5e86c8e9e0eb0,40,53),(0x1c4d234f00cb4d4ed,43,43),(0xb60913baaae2f8d917,43,45),(0xc225309765d427a8,43,46),(0x468c071a4427601251,43,48),(0x4faa4426c4618c2fff,43,50),(0x40de39f805bf4b143f,43,52),(0x15fd2f643b7f2ab60,44,44),(0x31e459737044b30190,44,45),(0x191689a4f26b3f9e70,44,47),(0x1031f4a7d5a28e5250,44,48),(0x2c793f68308e8fe60,44,49),(0x1de16c67b005a16070,44,50),(0x33b48c754d49bafa10,44,51),(0x58b9c87aad1a18f020,44,52),(0x8464d12c26a1b25d0,44,54),(0x7a170632d94f030a780,45,45),(0x12fc391a8913be2c9580,45,53),(0xc5e3bc7ce3946611410,46,47),(0x7c803d6494e3935ff00,47,50),(0x174e1cfb972ab1171b0,48,48),(0x91b01497e6834c07770,48,52),(0xafce0bbfe11e6e5980,50,52),(0x48f118003b88af802d0,50,53),(0x36621f80ce9114af990,52,52),(0x42c8e5138217c5a39e0,53,53),(0x33b80c056a908018fb0,53,54)]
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
theorem conclusion : AffineWireTree.Solves t421 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N421

namespace W113Vega13.C12.N423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x40e9de911749de48bc9040,0x100101011002,[.raw 2 0x37ddd7f 19 0x13602032c032b022a02290226192532167d0f]⟩,⟨2,0x92a870d1013f773b83285c,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x1bbe37a822fce637e905efc,0x100100121100,[.raw 2 0x37df75f 15 0x1936012c012632221909012f020a04]⟩,⟨2,0x50a484721f714f0397ca9c,0x110100121100,[.raw 2 0x35df75f 15 0x1936012c01263222320a190b012f02]⟩,⟨2,0x177e691658e53d147baf940,0x100101021001,[.raw 2 0x37ddf7d 28 0x13602182c172b0d29182604a6230a200a1a0a1601e614780d04d815]⟩,⟨2,0xd781d91659d6d156bc94a8,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x12518dee05bd7aa051814c,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x13760a8f93c788e38b0e5e4,0x102001010011,[.raw 2 0x37fddf5 8 0x12d020132020a04]⟩,⟨2,0x1ac3741b34aeab67eada90,0x112001010011,[.raw 2 0x35fddf5 8 0x12d020a04013202]⟩,⟨2,0xa66a153217958f2aa86920,0x1101001020011,[.raw 2 0x177dff5 13 0x12d020c04012b192701261907]⟩,⟨2,0x55558d5b694174e9afa324,0x1200101111000,[.raw 2 0x1fdd57f 8 0x134020133020904]⟩,⟨2,0x705c8acbfc30d980e39fe0,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020904]⟩,⟨2,0x286be6fcfc744c244d2818,0x110010000112,[.raw 2 0x35f7fd7 8 0x133020128020c04]⟩,⟨2,0x859d7116dc0abf5e5fc1ac,0x1100010000211,[.raw 2 0x17f7ff5 15 0x135020c04012c19280126320a1909]⟩,⟨2,0x126f00249862bea3322f6cc,0x1110010000112,[.raw 2 0x15f7fd7 8 0x133020c04012802]⟩,⟨2,0x6a5cc9c1757c13c5b2ecac,0x110001010211,[.raw 2 0x35fddf5 35 0x323601e134193301c830152c132b322301be205a1d5a15640e640d640a05ee1b013202]⟩,⟨2,0x4c24276e82cdd8d1598750,0x1001010100112,[.raw 2 0x1f777d7 40 0x1af35048d32642d112c0e2b102a642303f42201aa19018c161e12500e01c80c08e51b0136020a04]⟩,⟨2,0x2d591db2491e72ab3a6ea8,0x1002110101100,[.raw 2 0x1fd775f 8 0x13202012d020a04]⟩,⟨2,0x5054cb89391326e58d681c,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012e02]⟩,⟨2,0x68a6cc60594a8609aaa0f4,0x110101011200,[.raw 2 0x35ddd7f 45 0x1936012c0126320a190901af35048d32642d112c0e2b102a642303f42201aa19018c161e12500e01c80c08e51b]⟩,⟨2,0x184a43c05fd91cc7759a44,0x1011210100110,[.raw 2 0x1d777d7 19 0x32c032b022a02290226192532147d0f013602]⟩,⟨2,0x5418d5c6f0db477b4a66e8,0x1101111002,[.raw 2 0x3f5d57f 8 0x128020133020c04]⟩,⟨2,0x185d66a17ffbf7b2fe4ea0,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0x11e0cdb29708b6d5274e00,0x1001010100211,[.raw 2 0x1f777f5 45 0x1af35048d32642d112c0e2b102a642303f42201aa19018c161e12500e01c80c08e51b1936012c0126320a1909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t423.length) := [(0xdb27b1d9d5ce56a9f01f94,6,41),(0x6f63dab3f5f6486f1824f4,10,42),(0x9e93a12ad46acb681f70e0,13,13),(0x1d91affd8fe97058bce9524,13,45),(0x41fee909d7abb2386d94c,14,43),(0x22ef8b255c8e3ba89f2950,14,44),(0x272d34d02dd7d6a693af068,14,53),(0x9b1da5df53db50f7800858,15,52),(0x57528bad9f06cbcd6a2080,16,16),(0x3b4bcf35017bfe879b2560,16,31),(0x8d05973ae0ba91e30bbc4,16,44),(0x250403b769c2d108b36ca0,17,17),(0x2256186371788f3620fb68,17,44),(0x78d108b563dcc0c0a53f24,17,48),(0x34e7765b74c693c7c603480,17,52),(0x210bc44c828647b60f3144,18,43),(0xf659217fea82ae3d551dc,18,44),(0x14e79b138f60aff04586aa8,20,20),(0x32e0b06f66ef12f28eeb88,20,23),(0x175db9da5c2d7891c64f1b0,20,25),(0x16af9ce8d1905dc3b98132,20,38),(0x39e0bc059b81eb82cb98c,20,41),(0x2b9ba4318f4e130d91f218,21,24),(0xd5f075fd74d52465c18be,21,38),(0x51e6c4395df9df383a93c8,21,41),(0xda4e5d320d90fd81895140,21,53),(0x6501994c04d8a612d07dc0,22,25),(0x142da1be4be65cf7f65d7e,23,38),(0x6a67c7ca36694d6f96008,23,41),(0xbee7af44be49e30f3d9038,27,32),(0x15b239f7970119103c3114,27,38),(0x2fc99e2ff745ee538d3da8,28,32),(0x4e25f86c66ff241f9437c,28,38),(0x2501f03992b48339a101dec,28,45),(0xee6df7270edff20ddc9dd0,29,29),(0x2a8ec07859395f5930ffd8,29,32),(0xa8f397615fdc4a0e4bc88,30,30),(0xc81e60c534b81d2456d8e,30,38),(0x66f317ce40c3befd38a30,30,48),(0x8f50cb21aed6e8cf424f18,31,35),(0x191640686265bb8e062266,31,38),(0x8974d1546f415a415568a4,31,53),(0x3a3c70edd09e316dfd3756,32,38),(0x17a9c2af0e9c1acabbacfc,32,44),(0x8c7f61a2584401c62c3098,32,49),(0x6889fb540a04d816e71348,33,45),(0x43219dad85e2f4577308f0c,33,48),(0x19352fb323e3439fecb6b7c,33,52),(0x11ce7fbc3c9ce3b38f5ea6c,33,53),(0x92a17c23aadcdc9a5372d0,35,42),(0xdd11657d5a438ebad9a478,35,43),(0x1b6a8090236ce3936523e8,36,42),(0x155a2972728903803df2f,38,38),(0x17f8c6ce3f2735723f796,38,42),(0xac131055a9d144f1d8243,38,43),(0x25ae7c964e0024479a846,38,44),(0x1a3654cc3098a35da09c1e,39,42),(0x33be3b5bbf60550948485e,41,47),(0x7b9d4651a52983ff74b64,41,50),(0x133c9315bcd9a08e7d90fd4,41,54),(0x72bade98283e96b350228,42,44),(0xbe328618a41dbcf59df2,43,43),(0x284ce8cb2cde599b697084,43,52),(0x7ca0d48d773bb768163184,43,53),(0xbc8f860095d0fbe6e21b4,44,50),(0x4b92f9f90bd09fcbb3377e,44,52),(0x61aa51e93a396c0c126e1a,44,53),(0x36763daae8c197f8c9f23c,44,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N423

namespace W113Vega13.C12.N425
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t425
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t425.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,49905,0x1101201010001,[.raw 2 0x177ddfd 8 0x12e020c04012702]⟩,⟨2,0x316f2,0x110010000112,[.raw 2 0x35f7fd7 8 0x133020128020c04]⟩,⟨2,67095,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1370136013506012802]⟩,⟨2,0x4c5a2,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,54480,0x100101211001,[.raw 2 0x37ddd7d 34 0x3a93505a3340b2b012a03a92802de2402de23501f141e01aa1c0a1608b317013602]⟩,⟨2,65066,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909012d02]⟩,⟨2,12505,0x102001010011,[.raw 2 0x37fddf5 8 0x12d020132020a04]⟩,⟨2,55816,0x1012010100110,[.raw 2 0x1df77d7 8 0x13602012e020304]⟩,⟨2,44481,0x1012010101110,[.raw 2 0x1df7757 8 0x136020304012e02]⟩,⟨2,58212,0x1001101111200,[.raw 2 0x1f5d57f 13 0x12c19280126320c1909013302]⟩,⟨2,5355,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04013302]⟩,⟨2,71864,0x1201101111000,[.raw 2 0x1f5d57f 8 0x134020904013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t425.length) := [(6500,0,0),(13325,0,1),(14443,0,2),(14467,0,3),(11893,0,4),(14481,0,5),(13395,0,6),(14497,0,7),(14420,0,8),(12695,0,9),(13759,0,10),(13687,0,11),(12910,0,12),(7817,1,1),(13680,1,2),(12806,1,3),(12540,1,4),(13646,1,5),(13538,1,6),(12542,1,7),(13519,1,8),(13966,1,9),(13104,1,10),(13362,1,11),(12715,1,12),(7023,2,2),(13692,2,3),(14048,2,4),(12708,2,5),(13142,2,6),(14046,2,7),(12683,2,8),(12770,2,9),(13369,2,10),(13114,2,11),(14427,2,12),(6954,3,3),(13374,3,4),(13628,3,5),(13384,3,6),(14498,3,7),(13728,3,8),(12605,3,9),(0x6725f,3,10),(13440,3,11),(13279,3,12),(0x2a9f5a,3,36),(0xd5fdd,3,52),(0x141903,3,54),(7493,4,4),(13214,4,5),(13958,4,6),(13332,4,7),(13092,4,8),(14525,4,9),(13827,4,10),(13708,4,11),(14813,4,12),(6736,5,5),(13526,5,6),(13378,5,7),(14286,5,8),(13483,5,9),(13991,5,10),(13766,5,11),(12692,5,12),(6848,6,6),(13171,6,7),(13462,6,8),(14072,6,9),(0x5c33bd,6,10),(13662,6,11),(13736,6,12),(0x148439,6,13),(0x60923,6,29),(0xdc4dd,6,37),(0x19c3e6,6,45),(0x2866fd,6,49),(0x1928b4,6,54),(7543,7,7),(13465,7,8),(12136,7,9),(13772,7,10),(13468,7,11),(14073,7,12),(7010,8,8),(13352,8,9),(13262,8,10),(13615,8,11),(12701,8,12),(7585,9,9),(13410,9,10),(13766,9,11),(13627,9,12),(6530,10,10),(13493,10,11),(13809,10,12),(0x18b2f,10,32),(91596,10,43),(0x11d500,10,46),(0x283b1c,10,50),(0xc19cb,10,53),(6807,11,11),(13445,11,12),(7428,12,12),(0x759a29,12,35),(49476,12,44),(3671,13,43),(0x31c79,14,36),(4514,14,43),(14245,14,44),(90024,17,35),(24329,21,47),(15269,22,43),(28402,24,35),(31406,32,32),(40866,32,36),(0x47358,32,39),(0x66543,32,40),(0x7e722,32,51),(0xb5d26,34,35),(60633,35,38),(23626,35,44),(0x1251e5,35,45),(27380,35,46),(0x1ee7e1,35,49),(0x134316,35,50),(0x141e8a,35,52),(0x5b52d,35,53),(0x166234,35,55),(0x51843,36,46),(0x1327c9,36,50),(0x19a2a3,36,53),(18078,37,43),(38296,37,44),(1725,38,43),(1602,38,44),(15872,39,46),(0x2ecb6,39,55),(0x172154,40,47),(0x7c5ad,40,52),(0x27f71,43,45),(7245,43,46),(33774,43,51),(20452,43,54),(34611,43,55),(797,44,44),(22369,44,45),(47098,44,49),(5479,44,51),(55628,44,52),(69207,44,53),(7474,44,54),(0x8b21e,46,47),(0x2d9b9e,46,52),(0xe82b8,47,50),(0x1bdec,47,55),(0xd5d11,49,55),(18325,50,52),(0x400a1,51,53),(0x21a242,52,55),(0x131558,53,55),(0x9db94,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12605,![1,2,-3,-1,-2,2,0,-3,2,2,-1,1,-4]),(1065,![12,21,-34,-8,-20,21,3,-27,23,15,-5,6,-40]),(1125,![33,-12,4,25,-30,11,-12,33,14,-40,3,-2,-15]),(830,![13,26,-26,40,-5,-5,-18,-18,-9,0,-8,8,39]),(3153,![9,6,-2,0,-1,-40,1,-2,19,4,40,8,-4])]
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
theorem conclusion : AffineWireTree.Solves t425 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N425

namespace W113Vega13.C12.N426
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t426
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t426.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2cd45,0x1110010000112,[.raw 2 0x15f7fd7 8 0x133020c04012802]⟩,⟨2,85301,0x110010000112,[.raw 2 0x35f7fd7 8 0x133020128020c04]⟩,⟨2,63313,0x1201101111000,[.raw 2 0x1f5d57f 8 0x134020904013302]⟩,⟨2,21970,0x100101211001,[.raw 2 0x37ddd7d 34 0x3a93505a3340b2b012a03a92802de2402de23501f141e01aa1c0a1608b317013602]⟩,⟨2,41708,0x110101211001,[.raw 2 0x35ddd7d 32 0x19634062b012901fa2401fa230a203c1f6e1c0a1601fa0a03a9150137020c04]⟩,⟨2,0x473ef,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,28681,0x1101201010001,[.raw 2 0x177ddfd 8 0x12e020c04012702]⟩,⟨2,3775,0x1000110121100,[.raw 2 0x1fd775f 19 0x1937012b01263224320c3203190d012d020a04]⟩,⟨2,36060,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909012d02]⟩,⟨2,65237,0x1002010100110,[.raw 2 0x1ff77d7 12 0x137020c04012e020a020306]⟩,⟨2,73732,0x1001010100120,[.raw 2 0x1f777df 14 0x137020c04012d0224020a020308]⟩,⟨2,80602,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04013302]⟩,⟨2,24178,0x102001010011,[.raw 2 0x37fddf5 8 0x12d020132020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t426.length) := [(2964,0,0),(7735,0,1),(8227,0,2),(6095,0,3),(8004,0,4),(6690,0,5),(6719,0,6),(6301,0,7),(6189,0,8),(7608,0,9),(6803,0,10),(6784,0,11),(6798,0,12),(3841,1,1),(8278,1,2),(6565,1,3),(7049,1,4),(6303,1,5),(6728,1,6),(7330,1,7),(6150,1,8),(6083,1,9),(6734,1,10),(6801,1,11),(7507,1,12),(2467,2,2),(7249,2,3),(6427,2,4),(7605,2,5),(7402,2,6),(6160,2,7),(7959,2,8),(7764,2,9),(7037,2,10),(6771,2,11),(5639,2,12),(3398,3,3),(7627,3,4),(7246,3,5),(7068,3,6),(6949,3,7),(7018,3,8),(7591,3,9),(0xa702c6,3,10),(7255,3,11),(7196,3,12),(0x2816f,3,20),(0x24b420,3,35),(0x37ca7c,3,36),(0x37752,3,39),(0x345f8a,3,52),(0xe34bc,3,54),(0x72ec2,3,55),(3228,4,4),(7394,4,5),(7121,4,6),(7283,4,7),(7714,4,8),(6625,4,9),(7075,4,10),(7154,4,11),(7002,4,12),(3452,5,5),(7117,5,6),(7613,5,7),(6780,5,8),(7007,5,9),(7206,5,10),(7302,5,11),(7848,5,12),(3547,6,6),(7230,6,7),(7209,6,8),(6956,6,9),(7182,6,10),(7287,6,11),(7241,6,12),(0x149988,6,13),(0x12b95c,6,29),(0x20e7f,6,38),(0x310b6e,6,49),(0x14880f,6,53),(0xcdbb3,6,55),(3127,7,7),(7650,7,8),(8169,7,9),(7208,7,10),(7099,7,11),(6161,7,12),(7155,7,44),(3202,8,8),(7266,8,9),(7243,8,10),(7340,8,11),(8035,8,12),(2856,9,9),(7178,9,10),(7433,9,11),(8104,9,12),(3602,10,10),(7229,10,11),(7227,10,12),(0xf0596,10,14),(0x8192f,10,22),(0x493e9,10,32),(0x563bc5,10,46),(0x173e9a,10,50),(0xab489,10,55),(3590,11,11),(6988,11,12),(30572,11,43),(2926,12,12),(0x985676,12,35),(0x286b12,12,36),(80977,12,44),(0xe7b5e,12,47),(0x29b0ce,12,52),(0x133eba,12,55),(22172,13,43),(2175,13,44),(0xcc668,14,36),(3797,14,43),(19981,14,44),(824,16,44),(10782,18,43),(97473,21,47),(0x4ebe7,22,47),(82052,22,52),(1816,24,44),(5001,25,44),(0x1981c,29,32),(3386,29,43),(1386,31,43),(0x963a4,32,35),(0x109913,32,36),(89997,32,45),(0x95d70,32,51),(0x2564a,32,52),(0x2021f,32,55),(0x214b02,35,35),(50432,35,38),(18280,35,44),(0x1a39d0,35,46),(73443,35,50),(3741,37,44),(1679,38,43),(1438,38,44),(0xa5e9a,40,47),(0x13a856,40,52),(0x56f9f,40,55),(63845,43,45),(23986,43,46),(38121,43,48),(21055,43,49),(1809,43,52),(17928,44,50),(28872,44,52),(61055,44,53),(0x135411,46,47),(0x21c591,46,52),(0x28f87,46,55),(0x3d8fb,47,50),(0x6c762,50,52),(0x1e5c8,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1100,![1,26,-40,0,-6,17,4,-30,23,27,0,-7,-40]),(924,![40,-1,-15,24,-32,6,1,17,23,-31,0,3,2]),(2574,![1,23,0,10,-1,-35,-1,-20,-6,-10,0,40,-2]),(340,![17,7,-16,33,2,-18,25,20,-28,40,0,-12,15])]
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
theorem conclusion : AffineWireTree.Solves t426 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N426

namespace W113Vega13.C12.N429
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t429.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x59b72e4393a8ceb8184c,0x110100121100,[.raw 2 0x35df75f 13 0x1936012c012632221909012f02]⟩,⟨2,0x5399e263ffb8e7c0d662,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x32dc31b974cea9fb379a,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x26ef0ef71e9cd4376f26,0x1001210100110,[.raw 2 0x1f777d7 11 0x1932012c01291907013602]⟩,⟨2,0x10caaa9805a5913f18ee,0x1101001210001,[.raw 2 0x177ddfd 10 0x12e0223020c06012702]⟩,⟨2,0x8b62382b287aaae6479c,0x1110010000112,[.raw 2 0x15f7fd7 8 0x133020c04012802]⟩,⟨2,0x205d7bc43d04f0617b92,0x1101001020011,[.raw 2 0x177dff5 13 0x12d020c04012b192701261907]⟩,⟨2,0x7fa4b6ad2128c0ab9748,0x102001010011,[.raw 2 0x37fddf5 8 0x12d020132020a04]⟩,⟨2,0x1a38f28abff20a4e7fa0,0x1110010000211,[.raw 2 0x15f7ff5 13 0x133020c04012c192801261907]⟩,⟨2,0x4d672cab91dab681bf64,0x110010000112,[.raw 2 0x35f7fd7 8 0x133020128020c04]⟩,⟨2,0xbda6f77c6f9680d0aca,0x1101201010001,[.raw 2 0x177ddfd 8 0x12e020c04012702]⟩,⟨2,0x430daaf5d5ff5252b552,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x5270432093d17564d600,0x110120001110,[.raw 2 0x35dff57 8 0x131020135020604]⟩,⟨2,0x13b7f50b75425c17950a,0x110101021001,[.raw 2 0x35ddf7d 26 0x1360201963501962d0d2c012907260a1a3c193c143c0f02c513]⟩,⟨2,0x2f46bb7691a354795a5a,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x135020131020604]⟩,⟨2,0x11313fe0835bb308f936,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0x2d003f75e1ec213b805e,0x100101111200,[.raw 2 0x37dd57f 21 0x19361932192d012c012632243223190f0134020c04]⟩,⟨2,0x6cd81a76c9d2e13b9e4,0x1100101110200,[.raw 2 0x17dd5ff 19 0x192e012c012632243223320c190d0134020304]⟩,⟨2,0x411dcddddfc700c11cfc,0x1100101111200,[.raw 2 0x17dd57f 21 0x19361932192d012c012632243223320c1911013402]⟩,⟨2,0x32f8329a7b6d6e14bd3e,0x10210101110,[.raw 2 0x3df7757 8 0x12702012e020c04]⟩,⟨2,0x8efd80fc9b499fd2d32,0x111001020011,[.raw 2 0x357dff5 17 0x12d020a041935012c012632243203190b]⟩,⟨2,0x11e4f44180f848012c4e,0x1101111002,[.raw 2 0x3f5d57f 8 0x128020133020c04]⟩,⟨2,0x6d7b23eebb030e9f5ac,0x11010000112,[.raw 2 0x3d77fd7 16 0x1340201360132012d02240223020c0c]⟩,⟨2,0x1061341112479bc38614,0x11010000211,[.raw 2 0x3d77ff5 21 0x1340219361932192d012c012632243223320c1911]⟩,⟨2,0x4f7ae4bc7494e5a1518,0x11010001112,[.raw 2 0x3d77f57 14 0x134020304012e02240223020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t429.length) := [(0x45142ebc05625e4219f4,6,38),(0x22e52329429102405720,6,41),(0x4f53fed1e1b25886b8ec,12,38),(0xaca270be93c83ef17732,12,43),(0xb22a5bfb2b6290514ce2,12,44),(0x335134a84602c9bb17b4,13,14),(0x37fe506e28e61c7a6050,13,18),(0x12b44784194655cfaac0,13,45),(0xb487e22a76f53ccadaf4,13,46),(0x6afc7c15b8687fa381a0,13,50),(0x9f6c6272f31b5a91227a,14,48),(0x1027674f41f4411402eda,14,49),(0x5545183649831f566614,14,51),(0x5f3ae0adfe7c950df16,15,44),(0xa35a64b91f32a6d6dae4,15,50),(0x1465abf76146e8a988f70,15,54),(0x13294ca8964dbd73b734,16,32),(0x65cbfaa4a3f9b99a22c,16,44),(0x31f8c8bb97ae7c264474,16,48),(0x1c46744a6b5aed2016b8,17,44),(0x2a0a7dafe9d07c101ca,18,44),(0xbc8ec193d80eb3a696c8,18,54),(0xc4ca421c7c380a2fe64c,19,54),(0x19d7603f93e3f6ad71b68,20,50),(0x1541cb8b6b62e13ddcb14,20,52),(0x81f97af48eb4af3e8d7e,21,37),(0x1c6decd0fc2220fe26c,21,38),(0x667a86253694a1e17f3c,21,49),(0x77b5b4eff59a164973f2,21,52),(0x8070d483d095e1f9176,23,38),(0xb8ab6729ed83ec719ba4,25,25),(0x415b37335798bb66ee6,25,38),(0x5899760291639097090,25,44),(0x14bdcecc1f5df87b9e99a,25,50),(0xc31eb084b68575dccd0,26,35),(0x40bf3783db6bf9188fd4,26,54),(0x15cd47b5352ec15aa58ca,27,54),(0x39bbfc86c9f19f581186,28,54),(0x9acfe26f73233700f6f6,29,46),(0x2a90128b5097fc7348e8,30,30),(0x8abf0a52d8c852755cca,31,49),(0x152eb4084d7e8d1400e0,32,38),(0x58e82761c9f0d8b5b38e,32,45),(0xf7b40739c2e67b8bf9ae,32,46),(0x1a97fbd72e2a17e3f226e,32,49),(0xb833a3733fb58d8d33d2,32,51),(0x218d6c7bac6f1dfa84164,33,35),(0x31d67f587b53b3eef0ea,35,38),(0x1bd1cbec141f4c1a9184,35,41),(0x69469ce3c8b6bdd58a14,35,43),(0x1a013d17f85c30875f74,35,44),(0x43c27bf36c38a40d8496,36,44),(0x3a276af2573855f8fa27,37,44),(0x40d4349352fc5dc03b,38,38),(0x2fc227e8dec38b64caa,38,43),(0xa551dad0decb760c21,38,44),(0xece3e5a703c4b3016a1,41,50),(0x1bffcc3bd5237aba05e5,41,54),(0x3031b01fe34b0121a84d,43,46),(0x364f16cf8cafddb1c54e,43,48),(0x23835a55f41755bf8ad,43,50),(0x721b680895e03ee3b4a,43,51),(0x2f73c681c8046508774f,44,45),(0x6e7e37100f4187e74977,44,51),(0x1eb0bad6a87c4eddda186,45,45),(0x7905bd9388113fa7933,48,48),(0xa4d680552fd9a8b5db8e,52,52)]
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
theorem conclusion : AffineWireTree.Solves t429 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N429

namespace W113Vega13.C12.N431
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t431
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t431.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xc7644c982f4043857b0e,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1370133013206012802]⟩,⟨2,0x43496b4dfd9eff556de2,0x110010000112,[.raw 2 0x35f7fd7 10 0x1330201370132012806]⟩,⟨2,0x42fc4b3b10f1898355ee,0x1101201010001,[.raw 2 0x177ddfd 10 0x1370132012e06012702]⟩,⟨2,0x6b79884d349dd6ab578,0x1001010200110,[.raw 2 0x1f77fd7 19 0x136020537053014240a230220061c0217140f]⟩,⟨2,0x188b6e932a3cd32ae6b4,0x1001010201110,[.raw 2 0x1f77f57 14 0x136020304012e02240223020a08]⟩,⟨2,0x95d28e703a610d04bb8,0x1001010100120,[.raw 2 0x1f777df 10 0x1360201370131012806]⟩,⟨2,0x245122698d06205d6506,0x1001010101120,[.raw 2 0x1f7775f 24 0x136020304019637062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x6cfda0699c31f3f4a84,0x1011010000211,[.raw 2 0x1d77ff5 21 0x1370134013206192e012c0126322432233203190d]⟩,⟨2,0x6d2649eb8022c097c94,0x1011010001211,[.raw 2 0x1d77f75 21 0x13701340132020308192e012c012632243223190b]⟩,⟨2,0x5ceae5eb309991a7dd4c,0x1101001010021,[.raw 2 0x177ddfd 10 0x1370132012d06012702]⟩,⟨2,0x5a385f7b075056564dbe,0x101001010021,[.raw 2 0x377ddfd 10 0x12d0201370132012706]⟩,⟨2,0xe6b80ade66547ac72e6,0x110101011201,[.raw 2 0x35ddd7d 27 0x23370f342832142e012b02211020081f020e0a0a28032d17013602]⟩,⟨2,0x27f362215ec5256c1956,0x101201010001,[.raw 2 0x377ddfd 10 0x12e0201370132012706]⟩,⟨2,0x24d5d7eff3ffb5812250,0x110120001110,[.raw 2 0x35dff57 8 0x131020135020604]⟩,⟨2,0x2f92e84c07ea57f2b1c,0x1011010001112,[.raw 2 0x1d77f57 16 0x13701340132020308012e0224022306]⟩,⟨2,0x33f599dbff243917b96,0x1010210101110,[.raw 2 0x1df7757 10 0x1370132012706012e02]⟩,⟨2,0x140f9fe38dad25e9607c,0x10210101110,[.raw 2 0x3df7757 10 0x1270201370132012e06]⟩,⟨2,0x2d1d3cd9d43ca56a952,0x1001010121001,[.raw 2 0x1f7777d 28 0x135020304019637132c062b0129132602ac240a213c1e781d03db13]⟩,⟨2,0x1c0430c9507461fa722a,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x135020131020604]⟩,⟨2,0x1fe0df6d5bd3e7eabd34,0x100101111200,[.raw 2 0x37dd57f 21 0x192e012c0126322432233203190d01370134013206]⟩,⟨2,0x35df2fb6c514b62d598e,0x1100101111200,[.raw 2 0x17dd57f 21 0x19371932192e012c01263224322332031911013402]⟩,⟨2,0x16fd6fcbb38e158ec712,0x1001101111002,[.raw 2 0x1f5d57f 10 0x1370132012806013302]⟩,⟨2,0x1824fb5846a510ec0ab8,0x110101020110,[.raw 2 0x35ddfd7 28 0x19637132c062b0129132602ac240a213c1e781d03db130135020304]⟩,⟨2,0x18f26ba45710657794ca,0x110101021110,[.raw 2 0x35ddf57 32 0x7d37019631322f092c04260a214620321d28170a140a1101fa0302ac19013502]⟩,⟨2,0x381990da24a0a59db8f0,0x102001010011,[.raw 2 0x37fddf5 8 0x12d020132020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t431.length) := [(0x5ea25b9065526063772,3,41),(0x55ba8b0efa337781ce6,3,42),(0xe17123931d10ea0673a0,6,25),(0x7ea29a0a44083b4c3c70,6,38),(0x6f4593521decab49c334,6,41),(0x283fcad7d961363bbc0,6,44),(0x81dd79e5fe9d7a1cce12,12,43),(0xe7c99a154c00264cb3c2,13,40),(0xd466f2bc8f4146f76e60,13,52),(0x7664b2c6886bc71e2bc4,14,48),(0x12d7f2b27976dc52f5948,14,49),(0x26a53554e9ded8278fa2,14,52),(0x3cf943ba1fe38b5859fe,14,55),(0x158fc9fa5716edae87014,17,55),(0xae4a43a41c6ef00c504,18,43),(0x38202859831ad4c741f0,18,49),(0x10647873c7dd5d7c7c44,20,52),(0x24aa7f703e35cb99ee,21,38),(0x6fdb27f449b45fb77c8e,21,49),(0x41ee692acbae43ca5f4a,21,52),(0x19b956add181f847b1ca,23,52),(0x3a1793902610ae8991f8,25,40),(0x75604825886b672bf40,25,47),(0x86b18c2082db39aa4de,26,55),(0x3eb650767cd6d47ac5a4,27,55),(0x4d5c22435dba9312970,29,29),(0xf0ba375ecacc89cb8eca,29,46),(0x66e063ddad2e79e1d880,30,32),(0x17d978b0c898365cc324,31,31),(0x536eacb946b0db3d6210,31,36),(0xaa483766f6c93ad48c90,31,49),(0x3895aba515bbef7e16cc,31,51),(0x34443fa01fb869d45208,32,32),(0xe9d41a291c43e62ceb7c,32,37),(0xa340a6faedf02e7166a,32,38),(0x25cede9e8a791d21f2d24,32,45),(0x242b056f8212d34c5e61e,32,49),(0x128462f0e5d66f8667268,32,51),(0x4942a2b3efa09bf0ab0,35,38),(0x2bde8ab3ccf494da6468,35,43),(0x29508471beb3e21db2c,36,44),(0x4404ed93d1c65c82cf8,37,43),(0x362750ac107df974dd017,37,52),(0x4ac67e716f2bae79d26,38,43),(0x224be1457fe4d590503,38,44),(0x1ceea2149dba77e7c7f,38,46),(0x4d380bdec79723192bc9,38,50),(0x36e6c14dca6cbc2d2b5,38,54),(0x4064f79341eee29d3120,38,55),(0x1555dd7d6ead05c1d0c7,42,55),(0x32f9ccf6b674d0d56902,43,46),(0x3e0e866aaf6a52068fa7,43,48),(0x2884f190156be1b7b10,43,51),(0xc4c0911b330892e3544,43,53),(0x333bbf45e8230483ddcf,43,55),(0xf33296474661a36177,44,44),(0x3fa9c9daafdafab65bd,44,45),(0xe6f9f6b6b5dae140933,44,46),(0x5c9611c8047bae237aad,44,50),(0x6676aca2ba380c366ad9,44,51),(0x124d59ca4732b4cf7d51,44,54),(0x6481a0bdf60ec7f37814,44,55),(0x13bd1c10d9d79bb9393fb,45,45),(0x1aeb7f26c6c89895dd72a,45,55),(0x126b58674016fab1a08b7,47,47),(0x17522ed929d7ef05247f4,48,55),(0xb39e9d8cbb81476eceda,52,52)]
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
theorem conclusion : AffineWireTree.Solves t431 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N431

namespace W113Vega13.C12.N432
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t432.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,6031,0x1012010100110,[.raw 2 0x1df77d7 10 0x136020a04012e020304]⟩,⟨2,8012,0x1001010100120,[.raw 2 0x1f777df 12 0x13602012d0224020a020308]⟩,⟨2,22260,0x10210101110,[.raw 2 0x3df7757 8 0x12702012e020c04]⟩,⟨2,58707,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012e02]⟩,⟨2,21749,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,34899,0x1101201010001,[.raw 2 0x177ddfd 8 0x12e020c04012702]⟩,⟨2,0x42c4c,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,32190,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x28751,0x110010000112,[.raw 2 0x35f7fd7 8 0x133020128020c04]⟩,⟨2,0x1afd2,0x1110010000112,[.raw 2 0x15f7fd7 8 0x133020c04012802]⟩,⟨2,23431,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x135020131020604]⟩,⟨2,17725,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909012d02]⟩,⟨2,0x2b623,0x100101111200,[.raw 2 0x37dd57f 19 0x192e012c0126322432233203190d0134020c04]⟩,⟨2,32888,0x102001010011,[.raw 2 0x37fddf5 8 0x12d020132020a04]⟩,⟨2,14668,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t432.length) := [(3318,0,0),(6383,0,1),(6701,0,2),(7067,0,3),(7853,0,4),(7496,0,5),(7822,0,6),(7032,0,7),(6388,0,8),(7576,0,9),(6102,0,10),(6558,0,11),(7044,0,12),(3030,1,1),(6744,1,2),(7388,1,3),(6488,1,4),(7291,1,5),(7199,1,6),(7945,1,7),(7200,1,8),(7634,1,9),(7765,1,10),(7219,1,11),(7439,1,12),(3576,2,2),(7071,2,3),(6967,2,4),(6697,2,5),(6800,2,6),(6937,2,7),(7291,2,8),(7005,2,9),(7542,2,10),(7484,2,11),(7112,2,12),(0x5f2a8,3,3),(6788,3,4),(6918,3,5),(6915,3,6),(6907,3,7),(6939,3,8),(6910,3,9),(0x19481b,3,10),(6895,3,11),(6920,3,12),(64689,3,32),(0x4b4d4c,3,34),(0x1c18a7,3,36),(0x592b4,3,37),(40704,3,43),(0x66da3,3,46),(0x129aee,3,48),(0x3eb88,3,49),(0x2c585,3,55),(3877,4,4),(7046,4,5),(6491,4,6),(6879,4,7),(7004,4,8),(6185,4,9),(6799,4,10),(6577,4,11),(6709,4,12),(3251,5,5),(6631,5,6),(6228,5,7),(7519,5,8),(6463,5,9),(7133,5,10),(7609,5,11),(6936,5,12),(3090,6,6),(7051,6,7),(7457,6,8),(6355,6,9),(7688,6,10),(7172,6,11),(6879,6,12),(0xfc75f,6,13),(0xe55a6,6,16),(0x43605,6,29),(0x4b22a,6,37),(0x19510,6,38),(7127,6,41),(0x20aefe,6,45),(0x260517,6,49),(3137,7,7),(6821,7,8),(7345,7,9),(6986,7,10),(7496,7,11),(6934,7,12),(3417,8,8),(6909,8,9),(6209,8,10),(6622,8,11),(6898,8,12),(3521,9,9),(7694,9,10),(6965,9,11),(6934,9,12),(3102,10,10),(6524,10,11),(6872,10,12),(0x1d2554,10,37),(0x1e3658,10,46),(0x256846,10,48),(0x127cfb,10,52),(0x9c6fb,10,53),(0x2ae391,10,55),(3095,11,11),(6880,11,12),(50633,11,43),(0x3077cb,12,12),(0x47fe3,12,13),(0x1d4707,12,35),(871,12,38),(0x19a58,12,43),(0x19c2d,12,44),(56285,12,47),(0x16fed3,12,48),(0xe54f6,12,51),(46309,13,32),(0x26c73,14,36),(0x2431c,14,49),(0x530ef,18,36),(0x5b4a8,31,36),(0x20d28,32,32),(0x904b5,32,36),(7412,32,38),(10828,32,43),(0xa8aea,32,45),(4430,32,46),(72458,32,48),(37091,32,49),(0x1f4a0f,35,36),(24358,35,38),(47191,35,43),(0x8e3ad,35,52),(0x9292b,36,37),(5517,36,42),(0x6f3fb,36,55),(58545,37,43),(36185,37,44),(2340,38,43),(410,38,44),(0x153ef3,40,47),(2215,43,43),(0x216c4,43,45),(14864,43,48),(37468,43,49),(18400,44,49),(17391,44,50),(0x1e524,44,51),(5270,44,53),(4730,44,54),(0x1be97,48,49),(0x230e6,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(34962,![1,3,-4,0,-2,4,0,-3,3,3,1,-4,0]),(0x1e3f5,![1,-2,1,0,-2,2,-2,4,0,-1,1,-3,0]),(627,![8,-17,10,0,-19,24,-16,40,0,-14,11,-30,0]),(725,![40,-3,-18,0,-6,-25,-33,-6,24,-21,37,23,0]),(550,![4,28,5,0,-23,-27,-4,20,-28,40,21,-3,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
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
theorem conclusion : AffineWireTree.Solves t432 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N432

namespace W113Vega13.C12.N433
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t433
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t433.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x6ff48a1c8f00cd34ebe,0x110100121100,[.raw 2 0x35df75f 13 0x1935012b012632221909012f02]⟩,⟨2,0x868bf409d3e0f95b9d2,0x1110010000112,[.raw 2 0x15f7fd7 8 0x133020c04012802]⟩,⟨2,0x3eb5581995b3500d9fe,0x1110010000211,[.raw 2 0x15f7ff5 13 0x133020c04012c192801261907]⟩,⟨2,0x526e596007e7f4c969a,0x110010000112,[.raw 2 0x35f7fd7 8 0x133020128020c04]⟩,⟨2,0x13f6ad2110ff605f34,0x1101201010001,[.raw 2 0x177ddfd 8 0x12e020c04012702]⟩,⟨2,0x199f118b6675dbdeb72,0x110101001210,[.raw 2 0x35ddf77 21 0x135020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x531af78fa67ced7406c,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x30b1eea2fff0c80ff14,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x26a2d50ed6b3a8d7034,0x1101001020011,[.raw 2 0x177dff5 13 0x12d020c04012b192701261907]⟩,⟨2,0x3f447fe426bdbb1815a,0x102001010011,[.raw 2 0x37fddf5 8 0x12d020132020a04]⟩,⟨2,0x2aa31bb56bb580f4214,0x110100101120,[.raw 2 0x35df75f 8 0x135022204012f02]⟩,⟨2,0x58ff7fb8be39246b3c6,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x21da2ccc379a1beb17c,0x1001010110021,[.raw 2 0x1f775fd 8 0x12f022204013502]⟩,⟨2,0x2715d905a1664ec5b2c,0x10210101110,[.raw 2 0x3df7757 8 0x12702012e020c04]⟩,⟨2,0x1e57feef0244b50f4fa,0x1001010110201,[.raw 2 0x1f775fd 21 0xd2b072a012602ac230a1a78183c0e02c50f013502]⟩,⟨2,0x43328d9ed1d57f10b8,0x100101111200,[.raw 2 0x37dd57f 19 0x192e012c0126322432233203190d0134020c04]⟩,⟨2,0x368560e0fa3a1e1d9ca,0x1100101111200,[.raw 2 0x17dd57f 19 0x192e012c012632243223320c3203190f013402]⟩,⟨2,0x16fc8bed761956205c2,0x11010001112,[.raw 2 0x3d77f57 14 0x134020304012e02240223020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t433.length) := [(0xa63cd1fa01aa8981274,3,13),(0x6d77637621ee2fdd100,3,23),(0x1837b1bd11c779a6c384,3,28),(0x16318da51db73939336,6,41),(0x644a064dfbb40a41930,10,28),(0xedb9cd5abb46e1c73e,10,38),(0xda7fd1147cf7d3e7b2,10,42),(0x12869eb4db3709139b8,12,43),(0xb11d118a0dfb840eaea,12,44),(0x17ce8988a3bbdd92880,13,14),(0x2ad516e4e10be779e80,13,18),(0x210803baab18e2ccb68,13,23),(0x1b6fd10fd4a7bbc7e9a,13,43),(0xf8b70b9a0cd41c6f02e,13,46),(0x1a607b9daabfbe4af80,13,53),(0x3489be87de262f41d10,14,51),(0x15c7b831e995a2dde6c,16,31),(0x22ce5b6099a5a0b99c4,16,36),(0x1721c70aab56d2b30d6,16,43),(0x14bc21bcfb40764fc066,16,50),(0x1b20ae373e3985fdc82,16,51),(0x292e7dcc698c8d0e22dc,16,53),(0x108855a0b4219903a7d4,17,35),(0x2424cb538c2f78bc16a,18,43),(0x3438e3f1f45b5811630,18,53),(0xb3ad2ee76f04a598360,19,35),(0x1a487202620e39fc136,20,37),(0x3b3f84eb5a461861aaa,20,50),(0x9c07f7d054758325774,21,37),(0x21493546f1f26e55f850,21,49),(0x5e3e1fea311760ae48,22,22),(0xce77a2cd32433c015a,22,38),(0x6619bbbba5edc6a75c,22,43),(0x4778f516eddc379f2e,22,48),(0xffabb6e19802b3d0f06,22,52),(0x1cc178bf7a298d635c8,23,23),(0x8cb05cff6c4b1b1fe7a,23,37),(0x6f2249e3b54b60fe234,25,25),(0x4c63a5babaaa87addc,28,28),(0x171b5ab6fab19f3fbf4e,29,46),(0x149c58f23bb9f7dff00,30,36),(0x27911b46ad276364738,31,53),(0x3b30492aaa2467e6c34,32,32),(0x4d1f5e4ac855de7b4a,32,38),(0xeb261448d05bcdf8a62,32,46),(0x84fb4add967b1bcdf52,32,49),(0xf27a68383f3b91c46fc,32,51),(0x35a4c24a37af70ed718,34,43),(0x2cfed8dfbefcac6f224,35,41),(0x4ac46329d0ec43dedd6,35,44),(0xb32e00d747bee17c875,37,39),(0x34b77e003d2021b6c9,37,43),(0x1aafeec7c350ab1dfc,38,38),(0x38589afa8d223d871d,38,43),(0x1fada41d9a21a4f143,38,44),(0x43ae5d658d214106d7,38,52),(0x2dc1d3cabd129c8acec,38,53),(0x1508c101b57d2d555f6,41,50),(0x1c4ea111516a0073743,41,53),(0x1d266a8b7fb55d0453,42,53),(0x8fc3150f8e9dcf3d27,43,45),(0x8cba99379c765e58f,43,48),(0xe45dd5a040e9f1297a,43,50),(0x4696b4aecc3257d32c0,43,51),(0x7b4b116254f70068f2,43,52),(0x97d1e04693530d51b,44,44),(0x2491ae0636ed1299b4c,44,46),(0x2718dc7642365c2b8d8,44,51),(0x397be11b771ecebd9aaf,45,53),(0x661d8f4c2640829517b,48,48),(0x2d2697aeebe8da00d60d,48,53),(0x11f318fc3a37619fde21,51,51),(0x15bb2d9fb236a4eb139e,51,53),(0x72dab0f86d0fbf5ea14,52,52)]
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
theorem conclusion : AffineWireTree.Solves t433 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N433

namespace W113Vega13.C12.N434
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t434
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t434.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2c0bf185f1a8e044,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x22176f3596bd68ec,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xde87332428f991c,0x1110010001112,[.raw 2 0x15f7f57 12 0x130020c040131012e012706]⟩,⟨2,0x1beac30f76c608,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x1310205300a22041e021d021802100f0d]⟩,⟨2,0xad01ad3b8b60e50,0x1110010001211,[.raw 2 0x15f7f75 17 0x130020c041931192e012c19270126190b]⟩,⟨2,0x653363ad8b55390,0x110010001112,[.raw 2 0x35f7f57 23 0x130026431192e012b012a64240a1d0a1714140a117d13]⟩,⟨2,0x57e192d848a1490,0x1001101110002,[.raw 2 0x1f5d5ff 23 0x6431192e012b012a64240a1d0a1714140a117d13013002]⟩,⟨2,0xb094840e887a480,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909012d02]⟩,⟨2,0x104424fa900e7640,0x1001101110200,[.raw 2 0x1f5d5ff 27 0x6431192e052c012b012a052664240a1d0a1714140a117d17013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t434.length) := [(0x2e354fef9c4bf700,3,14),(0x643f579b177ffc8,3,22),(0x936663a7d329878,3,24),(0x1bd7ded1310cb2a8,3,38),(0x1fa60b92bced10,3,43),(0x5a587b6d78a9f24,6,38),(0x4bf6b07e9bcd4cec,9,47),(0xfa9f5bcb053ab30,10,20),(0x310e42f7525688,10,23),(0xb5c77dcbe12feb0,10,24),(0x308c6fd4d47eb3c0,10,27),(0xf57af2acf317198,10,38),(0x3dbbabf39cfa5b74,10,47),(0xa4af381aca33efc,11,43),(0x532f515c70ad638,12,24),(0x2b52f1f175fee418,12,43),(0x180e548bff7b7414,12,44),(0x1929b149ddea4cbe8,12,48),(0x3ce41e50adce80,13,38),(0x7553b4ac13dc7ea8,13,46),(0x18c6d53b9e4b15c,13,48),(0xe6a8b19be1ed2d8,13,49),(0x66128ff8c240874c,14,39),(0x25da845c9732e59c,14,47),(0x12416d80c26a5b18,14,48),(0x6fe4efe2ccba1140,16,35),(0x9282c7153019e138,16,36),(0xff328fa2a7d53c,16,44),(0x4abf19207a9ac,17,44),(0x663f67dc79502b8,18,36),(0x7fd524b28892310,20,20),(0x2baa603593ad7d44,20,39),(0x89c647c06c52cdc,20,47),(0xd9c452f5dbb82be,20,49),(0x4384c555ed3e8d90,22,49),(0x1495085e10a901d0,24,36),(0x2e8724ed94e964,24,44),(0x909cad1eed386a9e,24,49),(0x13db30bcafe67f40,25,45),(0x45c701a8cd1e6692,25,49),(0x1358201666a771ac,27,39),(0xe03faba96ce41a6,27,49),(0x221935b65e6cdb14,29,39),(0x83836eb297b84ec,29,46),(0x94946fa33e279b18,29,49),(0x491bbe23bd8508,31,31),(0x592ba42d31c96bc0,31,39),(0x4f1e0b54be885a0,31,48),(0x4d8844e8e3289b78,32,35),(0x134288608bfd0b14,32,37),(0xcb4a96ebf7d8a0,32,38),(0x522e2e7a08c59a14,32,45),(0x9c0ad0cd4749cc94,32,46),(0x340108124aa1a574,32,48),(0x67f795121f996148,34,36),(0xd16c63b7a15bfdd8,35,35),(0x3df9f7f9c17fb8848,35,36),(0x2c296c630dbe230c8,36,46),(0x492236ce57095e3a,37,39),(0x1246ef88ef6142,37,43),(0x23e0a85fd5715ac,37,44),(0x4418458cdad42b92,37,45),(0x5b99f6749c239e,38,38),(0x59ffa4651af94c,38,43),(0x85fb3e426783e4,38,44),(0x661d21688da46ec,38,47),(0x95107adceef8935,38,49),(0xbe54ffce3a6fd49a,39,46),(0x22080fac09e385d4,40,47),(0x5304aeb89f82ff6,41,49),(0xa8c7d41ee60aab0,43,45),(0x411852bd250a62,43,46),(0x680a1a6df912d88,43,48),(0x17a89b9d7f20c0,44,44),(0x6c85a26791d3cce,44,45),(0x1e65e131238ccbc,44,46),(0x7df8269ba2b939,44,49),(0x959b60f20a1bf290,45,45),(0x416a8b9940381871,45,49),(0x8c6637dfd809dc3c,46,47),(0x2d4ebda1713bd840,47,47),(0x8771e84977c78d9e,48,48),(0xb88974faa9b17a9b,48,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 85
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
theorem conclusion : AffineWireTree.Solves t434 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N434

namespace W113Vega13.C12.N438
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t438
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t438.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x6f894db84e6327166516,0x1101001010021,[.raw 2 0x177ddfd 28 0x1c83201c83101c82d082c032a01c8230a13320e500d03a913012702]⟩,⟨2,0x1fee378149a1b30ef6176,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13202032c032b022a022902261925321f7d0f]⟩,⟨2,0x1dc3c57609b31bb5d511a,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13202492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x3a658aab3202fd62f16c,0x1101001210001,[.raw 2 0x177ddfd 31 0x1af3201af314b2e642d032c072b062a04264b2504d823320e02de17012702]⟩,⟨2,0x1e18dba55fc6d79daf624,0x210100101100,[.raw 2 0x3ddf75f 21 0x12f0205310a2d021902180210020e020d0a070f11]⟩,⟨2,0x23851ee6c32da2a6c9fda,0x110100201100,[.raw 2 0x35dff5f 23 0x12f0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x329503dbd46482cc2d8a,0x110110201100,[.raw 2 0x35d7f5f 33 0x12f0207045f325f31042c01b4230420261d2a190416261502130212020d01c819]⟩,⟨2,0xfd41deeff8d907e6ce8a,0x1101001020011,[.raw 2 0x177dff5 33 0x1c83201c83101c82d082c032a01c8230a13320e500d03a913012b192701261907]⟩,⟨2,0x7b95e130894b42c9f5c4,0x110201011001,[.raw 2 0x35fdd7d 13 0x130021932012c012a32071909]⟩,⟨2,0x69f5fb62393c58e428e4,0x201001010011,[.raw 2 0x3f7ddf5 10 0x12d02012f020c020706]⟩,⟨2,0x136af95063c41c1d4b428,0x110101021001,[.raw 2 0x35ddf7d 23 0x130020d2c0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x7ee03bde3ca5b1c92fa4,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩,⟨2,0x101c97c859a3e625ee18e,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013202]⟩,⟨2,0x11a1fd5f4a976de6bf18,0x110011020111,[.raw 2 0x35f5fd5 27 0x102c332b032a13261e2102de1e1e1a01a00e01be0d06eb13013202]⟩,⟨2,0x1f2b452e8e053e0a3405a,0x110201000111,[.raw 2 0x35fdfd5 13 0x1930012c012a19070132020704]⟩,⟨2,0x22dc2f40356b6f30ae6ba,0x110100101200,[.raw 2 0x35df77f 27 0x12f02332c102b032a13261e211e1a02de1701a00e01be0d06eb13]⟩,⟨2,0x1ff40ba95acbfe0a12c8,0x1001210100110,[.raw 2 0x1f777d7 13 0x1932012c012a32071909013002]⟩,⟨2,0x4d97b4c424a609159226,0x1001010010211,[.raw 2 0x1f77df5 31 0xf32052e012c012b021f0219061802160210080e040d14071e19012f020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t438.length) := [(0xa8cd908c907e58ea1c1c0,3,15),(0xf0b0dfcdb1a3d0fc1d0c,3,41),(0xc4d851eddf8b19e04f6e,6,41),(0xac1e95666b755ac70202,7,42),(0x33dedd08e16a1b47ebf2c,13,14),(0x216bb672c3c3a2b84e7a8,13,22),(0x2601734535152170edd44,13,31),(0x248f9e23ea24ca632eb0,13,38),(0x5340f5615ebc8094db4,13,43),(0x2ce01a9b1fa2ca1acc4c,13,44),(0x4563cc522970bf37068d0,13,49),(0x1bc184edaa2d194935d20,14,29),(0x1c864fe2046c2768bf778,14,33),(0x9681d7deb4613f304098,15,22),(0x4f5fe0478146cdda03f6,15,43),(0x8c79c5e7f3ef147a2f28,15,47),(0x5a9e7d74c61528228668,16,22),(0x1806ce2c99570e29845bc,16,31),(0x496eeb2ad522cc3a5ccc,16,38),(0x1fb98ffaf9d02b522160,16,43),(0x51b1893c2ffaa91db447e,16,49),(0x4416def9cc88b831c29e4,17,35),(0x1364190f65f53cee680d0,18,35),(0xe36c5d445a45d38ee80,18,43),(0x4fb73c9f4b5b8c83d2d4,18,44),(0x1ce47f653c4d9a2e3560,19,35),(0x288cbcbda56e902da16c,19,44),(0x9348c96c1fe140b4d90,20,44),(0xb2ce640ee50e6bf164c4,21,46),(0xe6a23a0679ad6862f170,22,22),(0x33e150e1ea31b0c7204,22,24),(0x4031e6ecef03f9c2f268,22,26),(0xca6d5d5e1dc3750296e,22,38),(0x277689da494af722d0c,22,44),(0x69cb77a9511426173fb8,22,49),(0x3d80d6cd39531f6df3b80,23,25),(0x3dbcecade769ac8e77e18,23,35),(0xaa91fb1f3da19104ed5a,24,38),(0xb218738ca196ac411ea,24,43),(0x4684890c66a89dd61ad40,25,40),(0x85317e1a05337a33f2a,25,44),(0x20d795a636874239aee3a,25,46),(0x80782e32424a2a88399c,26,44),(0x1f9bb3719b7cbe30bd68c,26,49),(0x36464fc1b931a7ad87dc,27,43),(0xac80ec0522f830cff3f4,28,31),(0x49cb5e38e93d5b2381a,28,43),(0x87c8e9a5456d1d703fa,28,44),(0x5ebee20a52be386fa3d8c,28,48),(0x3094aaad7e17cd566780a,28,49),(0x445c7d8ee8b9a805060c,29,38),(0x1c66fb9cf50f6fe02970,29,44),(0x4210aeae7c9653dac411c,30,31),(0x5e091965eab229acb1ae,30,44),(0x19e721debc6f43c5161f8,31,32),(0xca8058d3f5070050d38,31,41),(0x4adbf22d668b019db096,31,43),(0x15a085ccb0a105b5e9628,31,47),(0xa1e67c560d7c536b53d6,33,45),(0x242bc1ad4d0a72350afa6,33,48),(0x6902e882665936c90a0,34,38),(0xb9561ca80b400433d046,35,42),(0x101eec55507162e6a9a,38,41),(0x7213c8128b8fa14815b7,38,45),(0x972a4acbea4d407adec9,38,47),(0x43d6feb45fee8cc7efef,38,50),(0xd9fd2ef209be2f63c63b,39,42),(0x4854128d7417fbc0721,41,44),(0x8cc049297a7ca690cd2b,41,46),(0x60559db84d10ba820e73,42,45),(0x61a5ffbac76d6fe67696,42,47),(0x721ecf0a595349695a45,43,45),(0x301792360c8fca6b2b7,43,46),(0x2df7342b06b479c68a91,44,45)]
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
theorem conclusion : AffineWireTree.Solves t438 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N438

namespace W113Vega13.C12.N440
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t440.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x8931e492d2f8e8,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x8c8aa1dca1fa00,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xaf29ce203b9bc,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x12d020c040133012f012706]⟩,⟨2,0x901f6d5b890274,0x110100201100,[.raw 2 0x35dff5f 23 0x12f0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x12697a5ad2cc3f8,0x110101021001,[.raw 2 0x35ddf7d 21 0x130020d2c0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x835f9663e0164,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x1d11090eb577d8,0x1101001210001,[.raw 2 0x177ddfd 10 0x12e0223020c06012702]⟩,⟨2,0x2d6b3eeb815458,0x110100101200,[.raw 2 0x35df77f 27 0x12f02332c102b032a13261e211e1a02de1701a00e01be0d06eb13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t440.length) := [(0x2f1d37ae9673550,3,13),(0xe9fbd83b090368,3,15),(0x3872e1b74c28088,3,24),(0x536cfef9bcbf70,3,26),(0x1860cf2d442080,3,29),(0x4c572bc3314e98,3,38),(0x384f3fb186fb0,6,27),(0x2f07044c7a8e4f8,6,29),(0x238bdccf403160,6,38),(0x4f3793cdbb6f38,6,41),(0x452e8ba8753008,6,43),(0x1ba1740a2450118,13,46),(0x6d9e3eeb735290,13,49),(0x115d6769dc8bd0,14,14),(0x5da538b137d330,14,21),(0x10de7e76bd1fbc,14,38),(0x63f5b0f5c510c,14,43),(0x1df795a0cc150dc,14,48),(0x1025c30311418cc,15,47),(0xb31bfd727cdf3c,15,49),(0x25e16184e8ca988,15,51),(0x968a4a4dd2ceb4,16,51),(0x11ab3e987afc68,17,44),(0x97cd411e3312c8,17,47),(0x116043ae0d0c2e,19,44),(0xa5451269568860,20,23),(0x33228aec72f890,21,21),(0xcbb58b7d7fc94,21,43),(0x3b142bc0d58c44,22,46),(0x4db319fa9ac3dc,22,48),(0x17b54976b33dc8,23,24),(0x1ee7ac1445aacb0,23,25),(0x1f4895413c523a8,23,37),(0x1c6bfcdba9cfa8,23,38),(0x11aa17393c81c2,23,44),(0x19d6a7e8781cfe0,23,45),(0x4698632eec48a0,24,25),(0x19b46a09212a64,24,44),(0x52cca04aab1134,24,49),(0x3f57aab4d708ac,24,51),(0x7aaaf2b3b952c8,25,25),(0x259be334ff1288,25,30),(0x3ab72be32ab222,25,44),(0xeb26439f2f9a3c,25,46),(0x4b873aaa2b8789c,25,47),(0x4f99d74606ee0cc,25,51),(0x863547fdc34be,26,44),(0x103b3cd42d830c,26,51),(0x103efd44ad740c,27,44),(0x1d8e13da993ccc,29,46),(0x84b4748987f000,29,48),(0x43455db269fd50,30,30),(0x14cd609beb75ca,30,44),(0xd02c7cfc7df14c,30,45),(0x19ad20684770008,30,47),(0x14eb3af7bc7a5dc,30,51),(0x99ce2158dc8138,31,35),(0xb5bc9127ad9f64,31,37),(0x1e12dd4962f28,31,38),(0xb5aa9ac2bc8910,31,47),(0x8981c7d1092d84,33,47),(0x1632af6c56173e4,34,49),(0x6bee418588fe2,38,40),(0x3933b14731d6,38,44),(0x6f6b7349fe8566,38,46),(0x3e85e133761104,38,47),(0x13e6bbcdbef2e8,38,49),(0x1b9fc2406b0bcec,39,49),(0x39cd2a022c573a,40,43),(0xa7bc00c532314,41,49),(0xf60c71543869e,42,47),(0x740e3075e73c,43,44),(0x3ade9936fa42b6,43,45),(0x19f861537c04e,43,46),(0x57fa508afbb4e0,43,47),(0x2cb7e8f2373e52,43,49),(0x65b2b8f513e356,43,51),(0x2f53019d469b,44,44),(0x6a797d2249f42,44,45),(0x61a1b3efd7eeb5,44,51),(0x6b32904c1217b6,45,45),(0x20e390e0ec24c68,45,49),(0xece67e607f8052,47,49),(0x9e634374c8df66,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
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
theorem conclusion : AffineWireTree.Solves t440 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N440

namespace W113Vega13.C12.N442
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t442
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t442.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4d48f5e201c645ebf5e08,0x1101001020011,[.raw 2 0x177dff5 13 0x12d020c04012b192701261907]⟩,⟨2,0x1b3a7fb3b3497d6e3d664,0x210100101100,[.raw 2 0x3ddf75f 21 0x12f0205310a2d021902180210020e020d0a070f11]⟩,⟨2,0x161ed0ca63756d0686ab34,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x40cc9dfa33bc075ad0d80,0x201001010011,[.raw 2 0x3f7ddf5 10 0x12d02012f020c020706]⟩,⟨2,0x9a94a9e0d09e23d66e58c,0x101001020011,[.raw 2 0x377dff5 13 0x12d02012b19270126320c1909]⟩,⟨2,0x6ca8674ff9114ab19efc,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909012d02]⟩,⟨2,0x6e5db873789180aa745a4,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x42cf888b5ce47f2db9820,0x110101021001,[.raw 2 0x35ddf7d 23 0x130020d2c0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x8a0bac77e02eef380f5dc,0x110001000211,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x10a02cb3ab0b099dcbdfc,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04012d02]⟩,⟨2,0x649cb55bd88150ae5c858,0x1001110110200,[.raw 2 0x1f575ff 21 0x32c032b022a02290226192532187d0f0134020304]⟩,⟨2,0x3efcd750091ec0f986750,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013402]⟩,⟨2,0x95c5392a1d4d6901137e8,0x110001001211,[.raw 2 0x35fdf75 21 0x134020304032c032b022a02290226192532187d0f]⟩,⟨2,0x34352de41b9703fd5d3c0,0x110100101200,[.raw 2 0x35df77f 27 0x12f02332c102b032913261e211e1a02de1701be0e01a00d06eb13]⟩,⟨2,0x1ce69f2b32c50f0b9808c,0x1101011010201,[.raw 2 0x1775dfd 33 0x7d327d31322e4b2d012c052b012a05260196230a1964185a0e320b02931b013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t442.length) := [(0x5cb1f57f57a87fa295574,3,42),(0x56ea03d72c9263a1a4d46,9,43),(0x145e769edb9a70e386798,12,43),(0xb2e5f8802e1cf5c6d6240,13,14),(0xcdf129b7990daee6b29d0,13,24),(0x6f74db51ea4e68651af0,13,31),(0xc5b2e6cb6a8b8f7172d4,13,43),(0x13ad001f5748fe570eb8cc,13,49),(0x674836184b8a720d5534,14,44),(0x2b0beac328a3e6660bcaa4,14,48),(0x27c4ca758e804d9468438c,15,47),(0x3304284733cc0370dd9e0,16,16),(0xddbdb87b38147951f758,16,31),(0x94dc04f71013d2e9e784,16,44),(0x178a0ed670b6f8c7f22ba0,16,49),(0x6efeb7112ad3d199b28,18,44),(0x13c80639ce3011f0dcde0,19,44),(0xd950ce9ff22295633df8,20,22),(0xa07d77a68db8eee45bb48,20,24),(0x5bcf0665da4ec161e8b10,20,29),(0x25102af6e243003d1ac70,20,38),(0x10c85644292748af6fcb7c,21,52),(0x19ed1844ba4759cc5b848,22,29),(0x179110b4259bb24a5e1bb0,23,25),(0x1f3eaaae3a5f0d8d5ab5a0,23,35),(0x16c636950ed327f9fd8b98,23,45),(0x784b560d2f074d43e3830,24,24),(0x5fd8837f51cfc12d0ac8,24,26),(0x1318dec1ba013748224b4,24,38),(0xf42dc97e303b52f8958,24,41),(0xe134a559a318d7756aae,24,43),(0x13de5c2bb3653ed289f14,24,44),(0xe2e96380857ef1fdddb4,25,42),(0x2433545c837e98e847c08,25,44),(0x9cbe9fee1c165819422c4,25,46),(0x32effca16c9a5a56aeac4,26,49),(0x647ea7c22f0b31064379c,28,48),(0x8c8d3b871284620a071cc,28,49),(0x49ed1216e28b3b436f288,29,29),(0xc0851758838fbe5c84d8,29,38),(0x10845554ae1e30c57cb84c,29,40),(0x1bcba9530a6cb9a3c96,29,43),(0xb51d1684001229a264cbc,29,51),(0x13ad85fd9d258420f28b8,30,30),(0x8e05562959bed14147c8c,30,37),(0xeb62ad55b5fd5ed7cea64,30,49),(0xba30de5bad1f948570498,30,50),(0x6351fefa7f485d341eca0,31,35),(0x155fb4893caac598a54144,31,47),(0x19e040ef8c639d845eb5c8,31,52),(0x186134f968ef6699d48f0,32,46),(0x16a4beddef2a036b60b6a4,32,49),(0xb0989f435924963035b4,33,45),(0xffd7f814ff7abcfb503bc,33,47),(0xbb00aafca34f5bfa5e888,33,49),(0x7b09be90c585cf2aafd98,33,52),(0x35d49915fe0b146beb3ec,34,44),(0x16f9f4c39b5930bc5e718,35,42),(0x167f8bb929e2437bf1928,37,44),(0x19bd38c9f89873092d40,38,38),(0x2ea3745f2d2ed2468a29,38,43),(0x215819bc95d59f50e3db4,38,45),(0x37a2450c78615a5376f7c,38,47),(0x22dd828953fe18fd0810,38,51),(0x9dcef9a3bb24535abf468,40,40),(0x2dd5f6acef6fdfd1b4fb6,41,46),(0x1327c340b783489fd37d2,41,47),(0xe546ebaf3dee61963e80,41,49),(0x239f4730e75aef57256,42,44),(0xaec1f0d997a22a8f941e,42,51),(0x276b9c1768b019c05ffee,42,52),(0x8a95c05a0f6d85ad34d,43,43),(0x729b1775f0f37eeafe59,43,45),(0x6901ede5501bbe0b74a9,43,46),(0x37a2450c78615a5376f7c,43,47),(0x2878eda4303a0a9896c2c,43,49),(0x4c0dc49b177da92fe96ca,44,45)]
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
theorem conclusion : AffineWireTree.Solves t442 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N442

namespace W113Vega13.C12.N443
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t443.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x318e20038870cc22f44,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xb890a8180452e94f0a2,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x8d4145cb2485f89d8e6,0x210100101100,[.raw 2 0x3ddf75f 23 0x12f020534053205310a2d021902180210020e020d0f13]⟩,⟨2,0x7180daf8c174918917e,0x101001020011,[.raw 2 0x377dff5 13 0x12d02012b19270126320c1909]⟩,⟨2,0x9291798a94ae2ce7698,0x110201011001,[.raw 2 0x35fdd7d 11 0x130021934012c012a1907]⟩,⟨2,0x57aee8570a351c919d2,0x101201010001,[.raw 2 0x377ddfd 8 0x12e020127020c04]⟩,⟨2,0x61d4957d13ad5b9b4a,0x1201100111000,[.raw 2 0x1f5f57f 12 0x134012f012d020c08013202]⟩,⟨2,0x31e98c11f771cd4726c,0x201100111000,[.raw 2 0x3f5f57f 12 0x134012f012d060132020c04]⟩,⟨2,0xfb54e015638b0fc7e5e,0x110201000111,[.raw 2 0x35fdfd5 11 0x1930012c012a1907013402]⟩,⟨2,0x2d9435abefb5a7fe5a2,0x110001020111,[.raw 2 0x35fdfd5 26 0x1af30132c0c2b062a02ac23322178203c0e780d04d813013402]⟩,⟨2,0x79c086100bb9f38fe7e,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,0xc7170c1d683060f101c,0x110100101200,[.raw 2 0x35df77f 27 0x12f02332c102b032913261e211e1a02de1701be0e01a00d06eb13]⟩,⟨2,0x6a95c1d514cd25db940,0x1001210100110,[.raw 2 0x1f777d7 11 0x1934012c012a1907013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t443.length) := [(0xc0b80262683bdff47c0,3,19),(0xec687bd03215dfb2408,3,26),(0x13fad0342eba358cb49c,3,33),(0x482efc0492234ebee30,3,41),(0x378e774bc317e9e2282,3,43),(0x972b2b3f255a94d58e,6,41),(0x1fe0202ecd58fbb039f0,13,14),(0x4ebf6f1f44cc37af458,13,22),(0x7aeec493d4b980e231c,13,24),(0x33f85988547b264e440,13,31),(0x15bca85b5f675d5c22,13,43),(0x2019ab520f094ddd96d,13,44),(0xd772f73592e1cfc5c72,13,49),(0x32eb29a70f67cc8a430,14,32),(0xb8f28931e657fbc4f4,14,43),(0x1defa9c086056e950170,14,48),(0x204865c0ef16d08e4ab2,15,49),(0x7b09c11d9f82a21b9e0,16,31),(0x6a7eb9615475e093ae,16,38),(0x3c29b2473ea4c139fe,16,44),(0xa08337c82d667a4a1be,16,49),(0x17039cf1e6eb413c0bb,17,44),(0x9ca29538fa7b268558,17,45),(0xa3f70d7b0e813a22fe,20,38),(0x8b310d1b389316c357,20,44),(0x9ca29538fa7b268558,21,45),(0xcdf598f0b8181e89940,21,47),(0x1c3838d5d1f15ded51c4,23,25),(0xe0e81f96640c85f95b8,23,35),(0x7b2c5800d2f512215e,23,41),(0xf6796dc3156f8c875c0,23,45),(0x411a6bfa0c688e27848,24,25),(0x178ac85fff5b7957370,24,38),(0xd6d063cfc1a425b5818,25,46),(0x8eb52e80df2bbd8a1e,26,38),(0x29447d56da11e8c06d7,26,44),(0x11d3062c833884795084,26,47),(0x117b61c51c2dffa26f0,26,49),(0x506a2f83a60ec50b76,27,38),(0x68cd0a5746d91f047,27,44),(0x508a841aab3fb26e2f,28,44),(0x1dbd84942ad603b1b3de,28,48),(0x66163e5446898c6a4bc,28,49),(0x3ebf52e402f668d836,29,38),(0x6997e1e31ef57b60544,29,40),(0x58871b771e96a9b876,29,44),(0x76f0ea711031f1703e,29,46),(0xb361aa5f4a384ec6148,29,48),(0xae7113c2599cffcbfc,30,30),(0xfc1d435096049db3de,30,44),(0x10190c96539dbaf171ac,30,49),(0x64787f337b06c457906,30,50),(0xa46aa7800f1096b2eac,31,35),(0x17171310d100cede9bc0,31,47),(0xa0690dd276fa8f68322,31,50),(0x25b8f240f4c011526fc,32,46),(0x4af0a06f540a12f41c6,32,49),(0x18c12c32cacf6a7b7f4,33,45),(0x16109dc97b604108fd4,33,47),(0xd1e5b40e91a74e2dc2e,33,49),(0x1084dff06ce84f2ea4,34,38),(0x222988c4a6b2406c48a,35,42),(0x144ec7417f1212a792,38,41),(0x93370119d8915da5e,38,43),(0xdca4be59fbc103291,38,44),(0x576b5eb55ffe6c8bc85,38,47),(0x88f09e9736576c4d66c,38,52),(0x487ffdd584ba1de714,41,44),(0x323ebadb3705f7b0320,41,46),(0x1b29a651dc8bf6ab4,41,49),(0x27b5dc1335c1a1ffe5f,42,51),(0x160ec33d870df9c0ac,43,43),(0x13a571af4d1137f6099,43,45),(0x69cd4b111709d29061,43,46),(0x4c0e7bfe79d74627030,43,47),(0x1c377da6b8247be4a23,43,49),(0x1a7ec4fe73a1801c1d2,43,52),(0xfa6c119df45be3de4,44,44),(0x18a5bceba3e32f1fe2e,44,45)]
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
theorem conclusion : AffineWireTree.Solves t443 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N443

namespace W113Vega13.C12.N445
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t445
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t445.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x151152bb8c1a7a0,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x48df8cb4609c530,0x120101011001,[.raw 2 0x37ddd7d 8 0x130020131020c04]⟩,⟨2,0x1917978867bee8,0x1101201010001,[.raw 2 0x177ddfd 8 0x12e020c04012702]⟩,⟨2,0x3c72966cebf8898,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x47a272be6b6c8,0x210110101100,[.raw 2 0x3dd775f 10 0x12f020704012d020c04]⟩,⟨2,0x26ac7f34c239384,0x100101211000,[.raw 2 0x37ddd7f 19 0x13202032c032b022a02290226192532167d0f]⟩,⟨2,0x2ff797ffdd6b48,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0xbf406a83feb684,0x100101121000,[.raw 2 0x37dd77f 27 0x13202102c332b032a13261e211e1a02de1401a00e01be0d06eb13]⟩,⟨2,0xb0833eae99c958,0x1100101121000,[.raw 2 0x17dd77f 27 0x132020c044b313230022c032b0a1f0a1d1e180a160a0e140d6415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t445.length) := [(0x1dea749899c3f150,3,13),(0x817be7749941df0,3,16),(0x4750c0d9627a050,3,20),(0x2c9378f9d7935b20,3,24),(0x1dacf231e518190,3,29),(0x19358e8f8874938,3,43),(0xc85bed4fb64278,6,38),(0x122faac289f2ed0,7,31),(0x25dba8f3bc62d40,12,13),(0x4b6c6e2716a10,12,19),(0x714c59163773820,12,25),(0xc0290b3ccbe8d8,12,38),(0x1e30b95bb67bd8,12,41),(0x5c868e667034a88,13,14),(0x15866dae4d5f00,13,24),(0x1b499eca8cda8e0,13,31),(0x55bd15a662ff4c,13,43),(0x57a1a7c55049be0,13,46),(0xfd31417a4d8f81c,13,50),(0x435d79717b2dd0,14,15),(0x205526098ebca60,14,30),(0x1287713ba8231128,14,36),(0x7eef880598cdd4,14,38),(0x22d32f240e091a8,14,39),(0xfca0b31e3458e0,14,43),(0x17974a6bed34fb0,14,49),(0x869382143f982c,14,50),(0x136e31c31f16a4,15,43),(0x720f6fb98ad7020,15,50),(0x1366727b145a3e0,16,31),(0x1a5cab22fb6af0,17,43),(0xa43ab7b4ace338,17,48),(0x3a10058ca06410,18,43),(0x4e79ff71065322,18,44),(0x114cec6791f9554,20,46),(0x435d79717b2dd0,21,21),(0x427572d28a90268,21,49),(0x23b62431cf92f0,22,47),(0xff2d0a7ecce2e0,23,29),(0x11b4757112fc7858,23,37),(0x93f09336dbaef4,23,43),(0x2f3efeb7d5ba1e,23,44),(0xa869af9bb3f288,23,47),(0x5332f37ea5824b8,23,49),(0x6dbb872b326eb0,24,24),(0x1a7516ec12b00,24,43),(0x1631d8af5a7d08,24,44),(0x2f0c977a57faee8,24,45),(0x8aed32604d35f68,24,48),(0x2cff96c8a2f4ac8,24,50),(0x789449ad1bbc6a,25,44),(0x11a89a9bb146e960,25,46),(0x1abc55bac64db4,26,43),(0x6f414a47d215828,29,48),(0xa6576c7c9057e,30,44),(0x2ebdfa06061e58,31,43),(0x5704bdd7acbbc4,31,44),(0x2c821b926177160,31,47),(0xb15a360f933f5b8,31,50),(0x11aef9bb9d90c78,36,38),(0x27ca31a31da8960,36,50),(0x5e9f063813ff0,38,43),(0x9bf7edab8770e,38,44),(0x28206569efa27e0,38,46),(0x353a126486b3f8,38,47),(0x12579646bc7460,38,48),(0x34e49057cc48da,38,50),(0x78e203f78e57ba4,39,46),(0xac746a184594,41,44),(0x17bd8e8e50e014,41,46),(0x6908151bc2b59,42,44),(0x7b2ce2e06fb218,42,48),(0x12e26c81095e4c,43,43),(0x1c09f78209cce2c,43,50),(0x4def59577cdb55,44,45),(0x256f7ee525fb1df,44,46),(0x14b72b781aa931,44,50),(0x1dc2326aaeaf7938,45,48),(0xebbecc2177586b4,46,48),(0x12001a5ad2fc1ee,46,50),(0x984e9efa30446a0,47,48),(0x1b5184c34758fea2,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 81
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
theorem conclusion : AffineWireTree.Solves t445 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N445

namespace W113Vega13.C12.N448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2fe29b64683dbdc4bce,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2565ece136741b277a8,0x101001020011,[.raw 2 0x377dff5 13 0x12d02012b19270126320c1909]⟩,⟨2,0xe23f142fbefbd9e93a,0x201001010011,[.raw 2 0x3f7ddf5 10 0x12d02012f020c020706]⟩,⟨2,0x2c920c63701514b118,0x102101010001,[.raw 2 0x37dddfd 10 0x12e020131020c020306]⟩,⟨2,0x9b2fb696c1dfdc2e5e,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04012d02]⟩,⟨2,0x1a1090b1bd22e5ccec0,0x1210110101100,[.raw 2 0x1dd775f 10 0x12f020c020706012d02]⟩,⟨2,0x2747d4118bcb1224fa,0x101001021011,[.raw 2 0x377df75 17 0x12d0203041931012b01263224320c190b]⟩,⟨2,0xc3d8196a66234a0ca,0x210110101100,[.raw 2 0x3dd775f 10 0x12f020704012d020c04]⟩,⟨2,0x4c9c4172fd867c1dde2,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x2d4804ce2a74da9b4c6,0x110001000211,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x180ff2076697b6a552a,0x110001001211,[.raw 2 0x35fdf75 21 0x134020304032c032b022a02290226192532187d0f]⟩,⟨2,0x1d10a3fdb6aa6b3d6a8,0x120101011001,[.raw 2 0x37ddd7d 8 0x130020131020c04]⟩,⟨2,0xa0bba7b862f976819e,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0x26014d6859817d2a532,0x1110001001211,[.raw 2 0x15fdf75 34 0x134020c0203067d31322f7d2e032c042b0226192564240a1e14193c18640701c819]⟩,⟨2,0x155f905fba4df059684,0x100101110200,[.raw 2 0x37dd5ff 17 0x192e012c012632243223190b0132020304]⟩,⟨2,0x1c409782784bba502f4,0x1001110110200,[.raw 2 0x1f575ff 21 0x32c032b022a02290226192532187d0f0134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t448.length) := [(0x5cf73d38a8605b80bb4,3,14),(0x16f352fa77f822ad7ac,3,18),(0xb57507fd2cbf060aa6,3,42),(0x129c013b325e53462c0,3,43),(0x701e76d8d4778359f8,7,38),(0x74fb9c93860b5a661ac,11,16),(0x5de48144885f802f1b4,11,31),(0x4ee2015f3477c2b9708,12,43),(0x34db2ed1dec4a807ec0,12,44),(0x56a6891d4d8d707be0,13,38),(0x4e58ec589860a04f314,14,51),(0x1da6f8bdf96d42a720,15,16),(0x652da93e779108b7080,15,47),(0x22147866482b57ec6dc,16,31),(0x4663986cea39f17eb2,16,38),(0x4aa0a4c9603c52634a,16,43),(0x724af524d44d75e6a,17,44),(0xee6ff1f92a4f55d0994,18,36),(0x2c252de2cbcd4c306,18,44),(0x4160810caa0a79e5080,20,20),(0xb0cb08d1667d65ac220,20,46),(0xbd6e6b579b2c444b82,20,52),(0x2501b966da9f0977e10,21,52),(0x36c933f5860be003d68,22,52),(0x466c8ba9cc0b24355a0,23,25),(0xc471af34505d175c27c,23,37),(0x6efc29dc9e1c917348e,23,45),(0xe4d54d988b1a92bd46,23,47),(0x23a5e6e15e1c1b2cffc,23,51),(0xbe9e27e5862fb6a1e74,23,52),(0x83c80d62ee95226a5c4,24,24),(0x36384ae92fc7dbf508,24,38),(0x8250648a24857810ff2,24,45),(0x140ac63f1f60a038f24,25,25),(0xaf65bda4cce82359dbc,25,36),(0x76862e8e502e8bc35a,25,44),(0x2871d26cb5683707764,25,46),(0x6527532fef6c23b34f0,25,52),(0x48373bfdca3d065ac14,26,36),(0x48ee0a53af4c9e4f50e,29,40),(0x6abdd45d1620cb880c0,29,46),(0x18915f8dc2a6b76c86a,29,48),(0x57b53e9386fa4330090,30,36),(0xa0dde9eb98c253bd6c,30,47),(0x187b032d4cc4694194,31,31),(0x2fd336c90d5f30b128e,31,47),(0x5917620c7551fe86de0,31,51),(0xda0c8f9e3d8fdebc9c4,31,52),(0x8dcfc5e1b0d5a1d67e0,33,47),(0x2c66a623b8b70e2b72,33,48),(0xb45bfefbd6c205fba,36,43),(0x1f6e01321066dd10c8d,37,44),(0x400f2f86a5b94e8e3c,38,45),(0x13090309988b346ac40,38,46),(0x10ad631803f31ae63e4,38,47),(0xeb2aaf26ef87e1d314,38,48),(0x122c82412ea395df61a,38,51),(0x1136e24eaf8435df110,40,40),(0x4739095302cc909d5d,40,44),(0x48c547610e676b0a36,41,47),(0x7dcd8b71601314293e,41,52),(0xa265431aee6ab6eb71,42,47),(0x1fde853bfba0a82f77,42,52),(0x476d2354ededa5bbc,43,43),(0x119ff54786b9ba49e92,43,45),(0x2267803c2db9cd7c74,43,46),(0x8100c7dac619bb8cc2,43,47),(0x564aa54d5c9547a1b4,43,48),(0xebc1b6213a1f34266,44,44),(0x12014b7196bba289f20,44,45),(0x135e657254f5aaef08b,44,46),(0xc62cdac6abdb9d516d,44,47),(0x1c1c984959754b9ff54,44,51),(0x1896904036e48e3cf9a,46,49),(0x407f50f4004e2c889788,46,51),(0x5cc9196a3fed0abe376,50,50)]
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
theorem conclusion : AffineWireTree.Solves t448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N448

namespace W113Vega13.C12.N449
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t449.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5145fbf2760551d00,0x100101111200,[.raw 2 0x37dd57f 17 0x192e012c0126322432233203190d013202]⟩,⟨2,0x4ae78aadcf971b9c8,0x1101001020011,[.raw 2 0x177dff5 13 0x12d020c04012b192701261907]⟩,⟨2,0x37d6fb0fbb88654c0,0x102101111000,[.raw 2 0x37dd57f 12 0x134012f012d020608013202]⟩,⟨2,0x2dd6ff51f315727c8,0x210100101100,[.raw 2 0x3ddf75f 10 0x12f02012d020c020706]⟩,⟨2,0x7d2abe0e051effe0,0x1210100101100,[.raw 2 0x1ddf75f 10 0x12f020c04012d020704]⟩,⟨2,0xa777154b74ca59f10,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x2aa9e04306be1858,0x210110101100,[.raw 2 0x3dd775f 10 0x12f020704012d020c04]⟩,⟨2,0x4c7f4b9cc695d5808,0x1210110101100,[.raw 2 0x1dd775f 10 0x12f020c020706012d02]⟩,⟨2,0x14c9c9eb3de2563c0,0x110200101100,[.raw 2 0x35ff75f 14 0x12f0201340132012d022402060a]⟩,⟨2,0xe66bcbc31cbf7eed8,0x110201000111,[.raw 2 0x35fdfd5 11 0x1930012c012a1907013402]⟩,⟨2,0x9f56df9567c244f30,0x110200000111,[.raw 2 0x35fffd5 14 0x132012f012d0224080134020604]⟩,⟨2,0x140e119e09dba1688,0x120101011001,[.raw 2 0x37ddd7d 8 0x130020131020c04]⟩,⟨2,0xbde6e8c134eaca3f0,0x1001210111000,[.raw 2 0x1f7757f 11 0x134021930012c012a1907]⟩,⟨2,0x34e74584a951657d0,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0x48e8b1d8e33f5c650,0x1012110101100,[.raw 2 0x1dd775f 12 0x1340132012f020608012d02]⟩,⟨2,0x6c7849c1bd2d1d490,0x110201011001,[.raw 2 0x35fdd7d 11 0x130021934012c012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t449.length) := [(0x135310b84c14c6c4d0,3,14),(0x741a893d3ed91e06a0,3,15),(0x52d65d83101d587690,3,16),(0x118a5009b5bb5e1990,3,31),(0x5ff399db020378550,3,43),(0x18d74e205771a87060,6,29),(0xbabc341fb5a5c6888,6,37),(0x256e5b97672893a9c0,12,15),(0xf44df17212847c550,12,16),(0x5365fbbdf3fd2de88,12,43),(0x613dbca0081222590,13,14),(0x24174f98de24c4416,13,44),(0x9617c4ed46af81f50,14,16),(0x4a8b78f1d1302fd90,14,31),(0xcba7630c79ce1d58,14,45),(0x21425cb25e47757f20,14,51),(0x254799ff6027884568,14,52),(0x621d84b825b8830,15,44),(0xded1b31470ba5cd70,15,47),(0xd91885023fd4c98,16,43),(0x50c33a7705d2f3a0,16,44),(0x156e798ab28a6f5c60,16,47),(0x2608438818e3f04d8,16,48),(0xceadff3cf5e44662,17,44),(0xe370d532d73245fb8,17,45),(0x13c55e86ae6f053af8,17,52),(0x73ee4978a82135910,18,45),(0x790587f6b489154b0,18,48),(0x25775958a1b7624808,18,51),(0x12b2a70fbac2394f6,19,44),(0xfc63a9e30bfb6c648,20,40),(0x9af904c24fe969c0,20,44),(0x30833f77bd59b3ac0,20,46),(0x17b8eae50b06c0af88,20,47),(0x933cabd07e7b9bd20,20,48),(0x6ca40c4a45d42c700,23,25),(0x22ebbb3238389b2e60,23,36),(0x2daf681a0f5bd4110,23,51),(0xb9b75b81d05a242d8,24,47),(0x21b639bcc561896300,25,36),(0x1067835599cb0c2ff0,27,47),(0x512caf45c18fdcc8,29,44),(0x1ff190750b4861f728,29,48),(0x14fa93ca217ba3070,31,31),(0xc4d32bf4627b84940,31,35),(0x9f21a01aa5d618798,31,47),(0x2cc3e3cd905969c838,31,51),(0x30bbc80cc77303f830,32,36),(0x189889c477154c406,32,44),(0x93610541129447e0,33,44),(0x3bdd23cd61bc09e110,33,47),(0x1e5207aad658104b80,35,36),(0x182eeda71e3af83c0,35,43),(0x1283a63db363eddb0,36,43),(0x60fd6f74e37f2bc,37,38),(0x75c15dcbf65e438b8,37,40),(0x79481eab5960412e0,37,46),(0xebe4658008cdaf320,37,48),(0x36c0b852b9d07c24,38,38),(0xe2f271cb10e4b268,38,46),(0x7b7508027d9efbb64,38,52),(0x1f80d14086738ea5,41,44),(0x1dc1077b0d1abf120,41,47),(0x358e84b758e848cc4,42,47),(0x26c0c2360ceb65edc,43,45),(0x51d24cdc8321e47e0,43,47),(0x2d56bd09abc89676c,43,51),(0x20082a7d75b4d1fc0,43,52),(0x23dcfe30b43ea1bc,44,44),(0x18831fed5b64dde65,44,51),(0x88a81b9a92d95660,45,48),(0x439612d72f309a95d4,46,51),(0x2b64a5972bb80416f8,48,51),(0x6a2c8549c6fbe4b60,49,50),(0x2fe09be1094d49cbd4,50,50),(0x2c11d194b769bf0328,50,51)]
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
theorem conclusion : AffineWireTree.Solves t449 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N449

namespace W113Vega13.C12.N451
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t451.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x271d09ea1482a4a5,0x210100101100,[.raw 2 0x3ddf75f 10 0x12f02012d020c020706]⟩,⟨2,0x1b9a92adf747cc76,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x137f3480f3b290cc,0x100101111200,[.raw 2 0x37dd57f 17 0x192e012c0126322432233203190d013202]⟩,⟨2,0x1801bd96b4f53b7,0x1210100101100,[.raw 2 0x1ddf75f 10 0x12f020c04012d020704]⟩,⟨2,0x15888b83576f1f40,0x110200101100,[.raw 2 0x35ff75f 14 0x12f0201340132012d022402060a]⟩,⟨2,0x14894d8fc220a07,0x210110101100,[.raw 2 0x3dd775f 10 0x12f020704012d020c04]⟩,⟨2,0x1653b4fee5e36e19,0x1210110101100,[.raw 2 0x1dd775f 10 0x12f020c020706012d02]⟩,⟨2,0xce0f4d947ca15d6,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x6fb1e77a7c4574a,0x1101001020011,[.raw 2 0x177dff5 13 0x12d020c04012b192701261907]⟩,⟨2,0x9a73f9a3ae0229c,0x102101111000,[.raw 2 0x37dd57f 12 0x134012f012d020608013202]⟩,⟨2,0x9b7865b6492e8a0,0x110101021001,[.raw 2 0x35ddf7d 23 0x130020d2c0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x119c907210c5c8d8,0x110200000111,[.raw 2 0x35fffd5 14 0x132012f012d0224080134020604]⟩,⟨2,0x51acb2a4191a0b8,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0xeb86a270c00258,0x1012110101100,[.raw 2 0x1dd775f 8 0x133020a04012d02]⟩,⟨2,0x2bec91269268b98,0x1002110111000,[.raw 2 0x1fd757f 12 0x134020132012f012d020608]⟩,⟨2,0xf83b406147916a0,0x1001210111000,[.raw 2 0x1f7757f 11 0x134021930012c012a1907]⟩,⟨2,0x6a06d273edb3ef8,0x1001110121000,[.raw 2 0x1f5777f 26 0x1340201af30132c0c2b062902ac2332217820780e3c0d04d813]⟩,⟨2,0x1bab5039d11d1c90,0x110201000111,[.raw 2 0x35fdfd5 11 0x1930012c012a1907013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t451.length) := [(0x74537cfc53c8ec74,3,13),(0x58457fe399527f70,3,14),(0xc79f42d29ad4c5e4,3,15),(0x78c00b37bf5807c4,3,16),(0x53ddb51980c61c24,3,26),(0x22b460457c4e0e0,3,31),(0x1651e949346041e4,3,43),(0x4cb7909a42590fbc,12,16),(0x8473cdd2c6b897dc,12,24),(0x13dc1350ef8e6d20,12,43),(0x74c5790ab0604d98,12,46),(0x2a228c310104c9e0,13,14),(0x7d3d7d3b0308590,13,44),(0xc3fac3ab27a79ea,13,45),(0x25fdc1d9fa334e6,13,46),(0xa86fb7dc6891c2d2,13,48),(0xb771256ac16c848,14,16),(0x2f2c9de65b67ac6,14,44),(0x3ffd2d3eb1dafebc,14,52),(0x2a9fbcadf0ed272,15,44),(0xf43afbea54252a,16,44),(0x26f263d97220c6a0,16,47),(0xad1f5ce00521773a,16,48),(0xc12bef61045d55f6,16,51),(0x181d021024ead88,17,44),(0x4c7e55434f9778c4,17,48),(0x3da06bd76d46a2ec,17,52),(0x80cba9eda91272c,19,44),(0x22375353196fef28,19,48),(0x350a81482b51ba6,20,46),(0x3137c8819c1c26f0,20,47),(0x562db874e7f5f8a,24,47),(0xb4e53b9b96dcb74,25,25),(0xdb947ad2437136e8,25,36),(0x6cb33727163735d6,25,51),(0xa15617aac2cb8,26,44),(0x71ac64d9c0496ac,28,44),(0x6dbdc8fa103a62a,28,47),(0x17227da07e3f582e,29,46),(0x948e4e1d85b433c2,29,48),(0x13d1d58bfb8a3c88,29,50),(0x3acdeda8cf4dc9c,30,44),(0x42d585be9a56ed10,30,48),(0x5916164cee2bb7c,31,31),(0x265bc84d212c87de,31,47),(0x10093bdfc442d170,31,48),(0x656baac4be43b918,32,36),(0x58a6637fde051f02,32,51),(0xb68b300da4facc,33,44),(0x57770c91e5d83da6,33,47),(0xa03a15981fdb93c,33,48),(0x28aad71c47257fe80,35,36),(0x80637b2b292a905a,35,51),(0x2c1f3d30be16608,36,43),(0x8cc1f024853bf4,38,38),(0x25d7248dba7646,38,43),(0x3614bc8baa2762,38,44),(0x87076f0030da2f4,38,45),(0x25eb9764b53e847,38,46),(0x5d8e132cd124313,38,48),(0xd096a17893ccf14,38,52),(0xad4d62009484d9f0,40,40),(0x541e3b2d3bf7330,41,51),(0x790666957e84bd0,42,47),(0x382a4f877bfa2ee,42,48),(0x29816801785aa1,43,43),(0x5229937fe743bbd,43,45),(0xdba42ac64cc1b84,43,47),(0xf4229e861c5dae,43,52),(0xc7fcc84268cfde,44,44),(0x1d315e42ac181366,45,45),(0x3b742959a3c79ae,47,47),(0x9a3831d8e8d7942d,49,51),(0x6f42f3e6fbfe7fa3,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t451 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N451

namespace W113Vega13.C12.N452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xf0495b9f82516c30,0x102001010011,[.raw 2 0x37fddf5 8 0x12d020133020a04]⟩,⟨2,0xd5316deaaa17b353a,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x30a458c60abca491a,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xb19c07afb9fdfdf2c,0x201001010011,[.raw 2 0x3f7ddf5 10 0x12d02012f020c020706]⟩,⟨2,0x80d6fb5d20f30f4a,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909012d02]⟩,⟨2,0x508d3f0d59251d788,0x101001021011,[.raw 2 0x377df75 17 0x12d0203041931012b01263224320c190b]⟩,⟨2,0x12a27126ae7c2b26,0x110101021001,[.raw 2 0x35ddf7d 23 0x130020d2c0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x11e4c04c32a8a8ce,0x1010110120100,[.raw 2 0x1dd77df 17 0x1931012b01263224320c190b012d020304]⟩,⟨2,0x1f8b69a3d0431218,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x1ba02344454c26f98,0x110100101200,[.raw 2 0x35df77f 27 0x12f02332c102b032913261e211e1a02de1701be0e01a00d06eb13]⟩,⟨2,0x403ac2a6d9307b852,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0x6d4a6d807e8aef5c,0x100101111200,[.raw 2 0x37dd57f 17 0x192e012c0126322432233203190d013202]⟩,⟨2,0x2a4972657f93b19a,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013402]⟩,⟨2,0x2544eb067abebc3c4,0x110001000211,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x4845061d39b9da7d4,0x1110001000211,[.raw 2 0x15fdff5 27 0x134020c042d311430142f2d2d012b0a1f0a1e021c301808175f15]⟩,⟨2,0x3f6c31f40f90852c,0x1110001001211,[.raw 2 0x15fdf75 34 0x134020c0203067d31322f7d2e032c042b0226192564240a1e14193c18640701c819]⟩,⟨2,0x8957e56ed04a4386e,0x110001000112,[.raw 2 0x35fdfd7 13 0x134021933012b012932031909]⟩,⟨2,0x2ac4a3b60591e10e8,0x1001110111002,[.raw 2 0x1f5757f 13 0x1933012b012932031909013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t452.length) := [(0x22558ffd95268008c,3,18),(0x358623a90c6821910,3,31),(0x31be06978a19851ca,3,42),(0x46bcf4c5b3a94dba,7,38),(0x3168cc805cc2db6a4,11,43),(0x787452b62a34f2860,12,43),(0x34a0bb97d554065c0,13,14),(0x1339420672356b152,13,38),(0xdaf6381b9a87428,13,43),(0x76e1e69b1cd78f952,13,46),(0x2343d5f9a492a52e,14,38),(0x1ab3c6428f7584ce8,14,44),(0x1786f069604899e490,14,48),(0x1143618b7d4b61f88c,15,47),(0x7653284f5a2b9a314,15,48),(0x45ba90ac9415d07a0,16,16),(0x8ef7b99c816778544,16,31),(0xf741236fb4aa5b4ac,16,36),(0x7e279f808aa4a2e32,16,51),(0xa448b4ded620b88e,17,44),(0x1462764f6b858de1a4,18,36),(0x21259bd4fe430ef80,20,20),(0xefae88c7618d244d6,20,40),(0x9bf5891abffe6711c,20,51),(0x624649d76e6ea7f20,23,25),(0x7ce958ffe2ea8438c,25,25),(0x7afa66c7dd408d358,25,36),(0x572817283d54daf16,25,37),(0x43531d16f13fdf250,25,40),(0xc6bede5db05f1d4b2,25,46),(0xd1242c43ef6fb9d24,25,51),(0x9542f1fdf4e884ee,26,47),(0xb6416e6347a84fec0,27,48),(0x5b94ea5f23cc1064c,29,29),(0xd1a47a851a7e32226,29,40),(0x606e75ac8709f164,30,36),(0x3187507c4ee1acbb0,30,52),(0x252cc5e3637ed50b88,31,35),(0x17bf9e2721fbc13d6,31,47),(0x63f4faca48d8d2ebc,31,48),(0x478841024e4086c76,31,52),(0x24f691e6d9d9e8bd8,32,46),(0xdca490969ae910a68,32,51),(0x7a9c566ab7d713d46,33,47),(0xb716c4f1171102060,33,48),(0x3cccb5dea9b1116b8,35,44),(0x3f39167f8337cea4,36,41),(0x1b4bf1b4e6e4c525,37,44),(0x11174a4a5e23134a,38,38),(0x1e5d56d6bb785f37,38,43),(0xf2aefc71773dd30,38,44),(0x40d144280a2765432,38,47),(0xee7a1e2dc37011ab,38,48),(0xd4b134cf8bc1e1a0,38,50),(0x9b27efbdcd57255e,38,51),(0x5a352d361bc22c5df,41,51),(0x49c895738b16accd5,41,52),(0x10503250b46d7a87d,42,48),(0x1b79d5a78c891b13e,42,52),(0xbd58a2d5690f5ca,43,43),(0x32d9ac0c70c5ece,43,45),(0x21e12a4ca9a9f84f4,43,47),(0x6306c5ed614eb35c,43,48),(0x688eaba2971d383,44,44),(0x91b18a776b4114b8,44,45),(0x20ae00eb9d8881282,44,46),(0x85847ea81cdcd992,44,47),(0xb303de5718bb78fd,44,49),(0x1c3332d50f0317502,44,50),(0x21b87a3d247a5e9d6,44,51),(0x1729c0ab20caa63f0,44,52),(0x17ac10072f392b976d,46,49),(0x1d9f1ecb0a590e0411,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N452

namespace W113Vega13.C12.N457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xbbf9616caead51f9d630,0x1002101111000,[.raw 2 0x1fdd57f 12 0x1340201310130012e020a08]⟩,⟨2,0x121a7d205a8bcef93c230,0x1000110121100,[.raw 2 0x1fd775f 17 0x1930012b012632243203190b012d020a04]⟩,⟨2,0x19f581b52aff4fec64da0,0x1001100110200,[.raw 2 0x1f5f5ff 39 0x7d3401af3301fa307d2f01af2e0b2c0e2b062a092601962414180a0e01c80c03901b0131020604]⟩,⟨2,0x20e0a47b376b4c584f2a0,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x26e0682af6f0213f901a0,0x201001010011,[.raw 2 0x3f7ddf5 36 0x12d02323203db3101e13003c22f022b0c2601e12504a62432234617320f07b60c06eb19]⟩,⟨2,0x55aba1c86c42d5527ca0,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x221defbdff3a4400ad6e0,0x1001101211000,[.raw 2 0x1f5dd7f 30 0x134020196316430642f012c092b042a05290126019623281e0a0e01fa17]⟩,⟨2,0x6bd559d9cd315808aef0,0x110210000111,[.raw 2 0x35f7fd5 14 0x1310130012e0224020a0a013402]⟩,⟨2,0xf784d49b08be7c614a60,0x112010000111,[.raw 2 0x35f7fd5 12 0x1310130012e020a08013402]⟩,⟨2,0xebb3fd890521260a8840,0x110101011201,[.raw 2 0x35ddd7d 31 0x3a93403a92f242b012a142601c82101b41f0a160a1201aa0e079d15013002]⟩,⟨2,0xad47cd3d316f06518320,0x1101201010001,[.raw 2 0x177ddfd 8 0x12e020c04012702]⟩,⟨2,0xfc38948d6d1acdc0ba0,0x102101010001,[.raw 2 0x37dddfd 10 0x12e020130020a020306]⟩,⟨2,0x1cc6659231f7bdcc203d0,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x156c60276cc0f96a61900,0x210100101100,[.raw 2 0x3ddf75f 10 0x12f02012d020c020706]⟩,⟨2,0x2b43205450c8f21471c20,0x110100101200,[.raw 2 0x35df77f 27 0x12f02332c102b032913261e211e1a02de1701be0e01a00d06eb13]⟩,⟨2,0x14226ffb01af52fc343e0,0x110010200111,[.raw 2 0x35f7fd5 30 0x196316430642f012c092b042a05290126019623281e0a0e01fa17013402]⟩,⟨2,0x2830d456d51478c1c7e0,0x111001010021,[.raw 2 0x357ddfd 12 0x12d020a0401300224020306]⟩,⟨2,0x13207dcda5c7fc4f834e0,0x210010001111,[.raw 2 0x3df7f55 23 0x1310219341930192f322d012b012619253224320c3213]⟩,⟨2,0x8c576afbd31061516b40,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t457.length) := [(0xdede0a9b1aeadd3a366c0,12,15),(0x772186dc7ee26057b6160,13,14),(0x9b8783a1db1fa7fdfeea,13,43),(0x1dbce50196529b899a7d0,13,47),(0x3c6451fe7f67524ae0be0,13,51),(0x21cdbb59c55b156d0300,14,29),(0x1138dd899530442e204c0,14,32),(0x13e91ff6c0bdfb6789ae0,14,39),(0xc827511d396a24a3b76,14,43),(0x24332ff0df8434c8755c0,14,49),(0xcb119335b7fcb437da70,14,51),(0x6895170da424c151e77e,15,43),(0x6ae9e47d2a287c2186cd0,15,47),(0x674c867d01ffe5c376f90,15,49),(0x13d9ec76e8e15a7532b0,16,43),(0x302b05a5727efc293d0,16,44),(0x2dabd9804ad7803936b00,16,47),(0x7651a16bc5da6b74a1b80,16,49),(0x4fa474a10d9436a266b0,17,44),(0x84f484df8d10241c4d24,18,43),(0x9581bc3b191edfba7d10,19,47),(0x17d224f47e8f6d69ff54,20,43),(0x6ca0eca7c3e349a944b10,21,39),(0x5c564567e7da5035798e0,21,46),(0x3bbf2819dd7ddd6fb8e90,21,48),(0x59ce0e59689c87d42d0,22,38),(0x2de310ae69d463e28f30,22,44),(0x2f4fc93414e98d49d7720,23,25),(0x32f408a1bb85d49423e80,23,39),(0x45218b9cfd0901ea7f40,23,48),(0x418821d12d65bee1e82c0,24,25),(0x113cfc68196d6c6a1fda0,24,32),(0x3a609ba57bcb82096b40,24,38),(0x194537cb3331ad6a2a3e,24,43),(0x161d8795d0a158deab00,24,44),(0x47a9b0be85ff35fed33a0,25,46),(0x3e637b4b99dc2aa86caa0,26,36),(0x77b71cf8a901b06c88c,26,43),(0x4bdb359f6d0af1ea280,26,44),(0xef5d41cddc1d64de4ad0,26,47),(0x2ce05faff6478fe470c0,27,31),(0x31c2bbc8f4c604aa39de,27,43),(0x1ff1501986375994629f0,28,52),(0x26854ef8f52890f31460,29,29),(0x142a3b3e8b7b8c0075f80,29,31),(0x37711930d0ad4b5e900,29,44),(0x4cee2f325eece0faba1d0,29,46),(0x3d6625b3a3143d01adf80,30,31),(0xf87d3c5b3ac7eeb52bc00,30,36),(0x78171cc9f9cc5aaa6c20,31,38),(0x16f92406d64c4409dba10,31,39),(0x569963f10c8acbd7a184,31,43),(0xaaad7c238bc4c071409f0,32,46),(0x11f7870f04c062fc7a3a,33,43),(0x564359959ae8e190a5e0,35,42),(0x397243d9f64f461d9fc0,36,41),(0x8005d19f5406b8af4a0,38,38),(0x2ea333e32dc0bc9f85b,38,43),(0xbedbd8af57bd46f7d08,38,44),(0x48db58010ef1ac4d7298,38,51),(0x127be0c08d52d64cedcd8,38,52),(0x25cb530594c414bafa98,39,42),(0xb3f96ce45d0dd24dde0,41,44),(0x4e35663dad11a6c1d220,41,46),(0x7e23447d923e5f9da010,41,47),(0x73c8432ac0f9ebe7abf8,41,52),(0x1715415d88b50735b88,42,44),(0x8ab9ecf42fd76cae4798,42,49),(0x3c591ded3adad6ec16ed,43,49),(0x860fa236d05d172cc708,44,45),(0x429357db91c299bc7d38,44,47),(0x3e32413e28acdfb349b8,44,48),(0x1c69dedebe42a09592c28,45,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N457

namespace W113Vega13.C12.N458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x13528614490961e6c4,0x1001120111000,[.raw 2 0x1f5f57f 8 0x132020134020604]⟩,⟨2,0x1ddb8ef2d0e1939022,0x1001100110200,[.raw 2 0x1f5f5ff 40 0x1fa3302f73001af2f02c52e0d2c0c2b0a2601fa240a201e171e1503900c320603c21b0131020604]⟩,⟨2,0x3fda9b9f8f05b7df60,0x110020000111,[.raw 2 0x35fffd5 8 0x134020132020604]⟩,⟨2,0x29dd2ef5d9be5ec3a6,0x1110010000112,[.raw 2 0x15f7fd7 8 0x134020c04012802]⟩,⟨2,0xc117621c2eb695fc4,0x110021000111,[.raw 2 0x35fdfd5 8 0x134020604013202]⟩,⟨2,0xe197d72614c1bdcc0,0x1000110121100,[.raw 2 0x1fd775f 17 0x1930012b012632243203190b012d020a04]⟩,⟨2,0x1aa30785c07e6e21d2,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x25484d5a272ccd8b98,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x8596ce82b93a3eaec,0x101001011021,[.raw 2 0x377dd7d 12 0x12d02030401300224020a06]⟩,⟨2,0x6f3d933fb99ea0a0,0x101201011001,[.raw 2 0x377dd7d 12 0x12e02030401300224020a06]⟩,⟨2,0xa136d1949728104ca,0x1101201010001,[.raw 2 0x177ddfd 8 0x12e020c04012702]⟩,⟨2,0x224affda21553bb600,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x11d662abf8ab8d3ba6,0x210100101100,[.raw 2 0x3ddf75f 10 0x12f02012d020c020706]⟩,⟨2,0x973c921046ef81342,0x1101111002,[.raw 2 0x3f5d57f 8 0x128020134020c04]⟩,⟨2,0xc65acb70aba5440ee,0x201001011011,[.raw 2 0x3f7dd75 23 0x12d02030419341930192f012b012619253224320c3211]⟩,⟨2,0x17bf5e3aa2157c6196,0x110100101200,[.raw 2 0x35df77f 27 0x12f02332c102b032913261e211e1a02de1701be0e01a00d06eb13]⟩,⟨2,0x109ed064184768842,0x210101101100,[.raw 2 0x3ddd75f 14 0x12f02060401340132012d020c08]⟩,⟨2,0x1ae3b64637f4b46ac8,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0xad2857db3cd91e2f2,0x110101101200,[.raw 2 0x35dd77f 30 0x12f02060402f732132c152b141f141a3c181414141301be0e280d04bf15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t458.length) := [(0x9305c1850942e157a0,3,15),(0x2096e80786bc94ecf8,3,16),(0x11a96344c272aa24f8,3,19),(0x76b408263bab972620,3,33),(0x27f7fe4b5c01bd698,3,38),(0x1c13d2e608ba6fb98,3,41),(0xf7de94d31100b0996,6,38),(0x1c3c87276fcd44c822,6,41),(0x2588e4de984d8ba3d8,12,15),(0x14c90113ce560b1c1c,12,38),(0x6367d3e4cf50b3d172,12,43),(0x438d3f4c053bd43c20,13,14),(0x7c075642e0f86f900,13,31),(0x2a3c0b086f49fa1cc,13,43),(0x42d4feaff76e8c1f0,13,44),(0x6f74cf0d2c3e4bc96,13,51),(0x119cc5081273c0516,14,38),(0x3b4d0a4b7364144c08,14,49),(0x3a395cb901b611fbc,16,44),(0xb1b12936b4e7dacb04,16,47),(0xbba0d49f655fd8578,17,51),(0x5482460c3e4b14642,19,44),(0x24c4d637a74f54a914,20,51),(0x1abd6e9a8dcfce5c00,21,39),(0x544e9c7efd1fe5003a,21,50),(0x1c91a91ad101f15e2,22,44),(0x777f621289d6291aa,22,51),(0x81b6f054d563ca61e0,23,25),(0x2359182cd9104f9e12,23,37),(0x119ddb5ec256e4ece,23,38),(0xed5b60500c29dfd444,23,39),(0x7d46329a33171036d4,23,51),(0x5d353755a0c93c864a,24,51),(0x473d659704c8c6a36,25,44),(0x4619f76701f4270a38,25,46),(0xb3e78aa589a92d4d4,25,47),(0x79d96281da20d75708,26,36),(0x28ca0554ff5628a9e,26,44),(0x147c4191cfe17519de,26,51),(0xda208ac2df18ba12c,27,36),(0x136c55ce3e5a605d24,29,29),(0x3a64ed6a333cd7d96,29,46),(0x77546752d8279fac06,29,51),(0xf760814fd29030764,30,31),(0xc201c4dda156350b2,30,46),(0x9d970ebfb30963cb5c,30,47),(0x166e9f133373af8bdc,31,32),(0x9000fdef31ec1cfd6c,31,36),(0x1589ebad59bf355b78,32,45),(0xa92976a7e3e921c870,32,46),(0x3699048cdd766f0842,32,49),(0x71ddb1b1f51344abe,35,44),(0x7236d64e798b1d1be,36,43),(0x2e3364371804520d0,37,43),(0xb6fa0724fe041035,38,38),(0x10745be8735281a02,38,43),(0x1e5e1727659d20712,38,44),(0x5b0256090fef2fbb9,38,48),(0xd4b80cbff2aee4fca,38,51),(0x4ee5325a96239d33,39,42),(0x8665e7781f37f3bf4,39,46),(0x86ab653eb530ac8b,41,44),(0x6200df6c548c51a5b,41,46),(0xc6584310382c21fa8,41,47),(0x41a134fa723386b0,42,44),(0x2bad7647e8fc6dfecb,43,45),(0x21d702cf3556b1ce1,43,46),(0x1eab6dd2060e99b2f9,43,47),(0x201e7353d56081defa,43,50),(0xdda9cebfa00989cf0,43,52),(0x7dc5f2d2a40ca427,44,44),(0x70b5d6691e84e7942,44,48),(0x8bba13b0008cd4ef3b,45,51)]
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
theorem conclusion : AffineWireTree.Solves t458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N458

namespace W113Vega13.C12.N460
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t460
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t460.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x5d172674b9e6b84ddbaa0,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x22c58b973f54fb56e2a04,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x4db8e9c6730465875af1c,0x1000110121100,[.raw 2 0x1fd775f 17 0x1930012b012632243203190b012d020a04]⟩,⟨2,0x7637ee90393a21656cf8,0x101001011021,[.raw 2 0x377dd7d 12 0x12d02030401300224020a06]⟩,⟨2,0x9654a512c32f41712498,0x110101011021,[.raw 2 0x35ddd7d 12 0x12d0224020a020308013002]⟩,⟨2,0xad112a0cb27c4a830004,0x1201001010011,[.raw 2 0x1f7ddf5 23 0x12d020c04193319321931322f012b1927012619254b11]⟩,⟨2,0x1a5d12a8950b004e5618c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12e020c04012702]⟩,⟨2,0x10030d9478a250cbbe618,0x111001010021,[.raw 2 0x357ddfd 12 0x12d020a0401300224020306]⟩,⟨2,0x227f6ac6fba508dd5f118,0x101201011001,[.raw 2 0x377dd7d 12 0x12e02030401300224020a06]⟩,⟨2,0x3700ca245ed2ccede22cc,0x110101010201,[.raw 2 0x35dddfd 35 0x1934322f4b2e022c072b042601962414200a1f0a1d14151e0e320a01af1b0130020304]⟩,⟨2,0x2232237a475dca0382c8,0x1201100111000,[.raw 2 0x1f5f57f 14 0x132012f012d020c080133020a04]⟩,⟨2,0xb64bbacbdcee1838b604,0x101001021011,[.raw 2 0x377df75 17 0x12d0203041930012b01263224320a190b]⟩,⟨2,0xabf1e56ee82eaf61331c,0x1000110120100,[.raw 2 0x1fd77df 17 0x1930012b012632241909012d020a020306]⟩,⟨2,0x1d8ef0f4b655cd8bb4b8,0x1010110120100,[.raw 2 0x1dd77df 17 0x1930012b01263224320a190b012d020304]⟩,⟨2,0x246989849db230536da0,0x1002010101110,[.raw 2 0x1ff7757 10 0x130020304012e020a04]⟩,⟨2,0x6f170cee981772077d820,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x6aac5777bc7680a57d7a0,0x110100101200,[.raw 2 0x35df77f 27 0x12f02332c102b032913261e211e1a02de1701be0e01a00d06eb13]⟩,⟨2,0xc59cd89638ff5f36d9a4,0x1001010101210,[.raw 2 0x1f77777 35 0x1300203041934322f4b2e022c072b042601962414200a1f0a1d14151e0e320a01af1b]⟩,⟨2,0x140e360a13ec4852510c0,0x1001120111000,[.raw 2 0x1f5f57f 8 0x132020133020a04]⟩,⟨2,0x376034e8298c0814a5b0,0x110001020111,[.raw 2 0x35fdfd5 36 0x2c53432330293314b2f02ac2d1a2c272b0a2a02f2200a1d018c15028e0d0a9419013202]⟩,⟨2,0xcd4f3f71d7ed6893e5ee0,0x110021000111,[.raw 2 0x35fdfd5 8 0x133020a04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t460.length) := [(0x67d3fedcec94cd0c7e6e0,3,28),(0x10081fd44631b6bf230100,3,30),(0x17f5637343e7a52fd5730,3,33),(0xd3be28aa0daf2cf42880,3,41),(0x55283c7297f540d71c350,6,41),(0x2cdc436bfa38ef522774,12,44),(0x50fe3c08a59172938f658,13,14),(0xcdd300214be4f11bece0,13,43),(0xca0fb2eb1ad5f9db3f438,13,46),(0xb22894599ea5f9a91fa76,13,51),(0x213e3fe347e4df7b5fef4c,13,52),(0xf59939962eabe31ad368,15,43),(0x982aa2431780c0e741580,15,47),(0x5f19425d9fe828bcb894,16,43),(0x106179634118a0f99093f8,16,51),(0xcebfcea2785255b11a064,16,52),(0x3f9d1649979158629e8c,17,43),(0x6b78a8cd299a2218f12cc,17,52),(0xf3c2114a2c20660090b4,18,43),(0x4023009741de35a99d2a2,18,51),(0x417511aebe48a20b4c628,18,52),(0x36a366ecb855754a564a0,20,47),(0x1bf65db32b7062e53f8430,20,50),(0x18df87a0cf2454dddb5d8,21,45),(0x982aa2431780c0e741580,21,50),(0xaf2758c74f1f1181fd0,23,25),(0x15821fb295a17d74b1660,23,30),(0x2a9cc71d23b3d76a4ed8,24,38),(0x10d53ddd385044873a320c,24,50),(0x19192bc07eeaeab926d398,25,40),(0xb694a7a68a104570d7980,25,51),(0x2c79e05ccdd567234518,26,43),(0x58a18cf616b64587f5e8,26,47),(0x43836ea5ca71d322b5880,26,52),(0x17742b9fb947bd06d12f98,28,52),(0x2879876208c40b3b26ba8,29,29),(0x117cc060a73f217b8fbe0c,29,40),(0xd4e0fc691867b8230254,29,46),(0x53127b172124f55a424cc,30,47),(0xf504f70677b5dadd36064,30,51),(0x6fc56aea8684842f97448,30,52),(0x61883198aadfc89d24f0,31,43),(0x122e084e6e33f859eee64,31,45),(0xacd8fcade85672a65ab58,31,47),(0x1f99b05667525bc1bb238,31,49),(0x161f3ac55c27f12b0ec60,32,45),(0x13a4707df551579a7a716c,32,46),(0xc2079a606606620821e3a,32,51),(0x9083300c41605e13df044,32,52),(0xb2250f4eef341cdfe0f24,33,47),(0xd0aab60e30513b56dc5c,36,44),(0x9a911b01abe2fba154c,38,38),(0x131208d551b2e9505832,38,43),(0x10f75358a0fd1ca3755e,38,44),(0x124086e10cc3f1b2473d6,38,47),(0xa24d57a558c50c28cb5e,38,49),(0x94b6861046f8a771daaea,39,46),(0xc45ddff8a16ec7bff91e,41,47),(0x475a92c973a87f3f8d378,43,45),(0x8dd4208de6bb1c53b73a,43,49),(0x3239840f11abc1b005ea0,43,50),(0xb37731a98e4fe6674c59,43,51),(0x8139d204bbce500857c,44,45),(0x1a8ad3a1f54089802c60a,44,46),(0x98d24d0924120a2110d6,44,47),(0x321fa625dfe6c5c080a4c,44,48),(0x1436000909b7bf106e472,44,50),(0x22ab0cd714a2dfaac2dba,44,52),(0x8538c199348014a08d61c,45,52),(0x10a476df418b3bc7642b40,49,52),(0x49a583e7569afe099b5ed,51,51)]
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
theorem conclusion : AffineWireTree.Solves t460 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N460

namespace W113Vega13.C12.N462
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t462
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t462.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4167b3a3495cfdc0,0x1000110121100,[.raw 2 0x1fd775f 17 0x1930012b012632243203190b012d020a04]⟩,⟨2,0x72ed94e57fe6820,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909012d02]⟩,⟨2,0x387ec2794e0f3a20,0x110121100,[.raw 2 0x3fd775f 19 0x1934012c012632243203190b012d020c020a06]⟩,⟨2,0x9e59c709c9f612a0,0x110101021110,[.raw 2 0x35ddf57 30 0x532042c02265a2404211420141d0210140d0a0601be0369170134020c04]⟩,⟨2,0x511244ce4ad441b0,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x14e2cc054df56c0f0,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x65489bbeebc41fa0,0x1001010100120,[.raw 2 0x1f777df 12 0x13002012d0224020a020308]⟩,⟨2,0x48f1917470fe3020,0x100101021110,[.raw 2 0x37ddf57 19 0x192d012c012632243203190b0134020c020a06]⟩,⟨2,0x498d798f17b5ddc0,0x200100101100,[.raw 2 0x3fdf75f 29 0x135020529042628210a1f0a1e281a0a160a141412140e01bc0d03ef17]⟩,⟨2,0x552eeee29dab1330,0x100100201100,[.raw 2 0x37dff5f 28 0x13502012b02290a211e202a190a1714160a1514141e0d3c0a019b17]⟩,⟨2,0x2432a6c2ffcab10,0x1200100101100,[.raw 2 0x1fdf75f 23 0x135020c041934192d012c192701260a1f0a1c1e0d4b11]⟩,⟨2,0x8635844307378630,0x1001120111000,[.raw 2 0x1f5f57f 8 0x132020133020a04]⟩,⟨2,0xa05ed2af217e750,0x1011120111000,[.raw 2 0x1d5f57f 8 0x132020a04013302]⟩,⟨2,0x30f76486dd8fc730,0x100021000111,[.raw 2 0x37fdfd5 8 0x133020132020a04]⟩,⟨2,0x7f306ea0a8bcf720,0x110021000111,[.raw 2 0x35fdfd5 8 0x133020a04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t462.length) := [(0x2a87f12f8f1d80,3,13),(0x6ff6c3cb58dd66f40,3,14),(0x1b84a7b2bfd25de80,3,15),(0x2a24b79faee4f300,3,31),(0x6047ab93fe3e417c0,3,32),(0x4c82a2e9c7edce980,3,33),(0x7448781785f5ec0,3,38),(0x37ea2831b38109a0,3,42),(0x16e14fa53af62c10,3,43),(0x264ea4cea6e7a37c0,6,16),(0x13c67789d132be620,6,25),(0xab1f3d212fb1500,6,28),(0x206497801293ffae0,6,30),(0x1695f82123eed0930,6,41),(0x77e11a06d4fe580,6,44),(0x318efbf2f949fc980,6,45),(0x18be28b105a07480,10,42),(0x507d93db1818932c0,12,13),(0x31c36bd97cd2edba0,12,16),(0x413e939c47d602bc0,12,28),(0x1e749e8cd0f8efec0,12,32),(0xf0cbd4ebf780ac80,12,33),(0x862cc09672051a0a,12,44),(0x2c84dde2646e77b70,12,49),(0x12f24b9c4dc355700,13,13),(0x22a91f0b24be37e0,13,43),(0x2609c21ad22f2a5e,13,44),(0x3611a1029df05ea0,13,47),(0x5bc3c9e5d048d560,14,32),(0x34d76bec78972b240,14,35),(0x7d44dcc5e8993c820,14,36),(0xa4c4162f48cd518,14,44),(0x3470a11af3824f520,15,53),(0x3acec2c0c27e8c0,16,43),(0x2281d5ff1f6b74a50,16,53),(0x28366e141450588,17,44),(0x1b5887138e0fb0d0,18,43),(0x6d64b49db4e029e,18,44),(0x11aaa596fa6728500,20,20),(0x98d660950578e000,21,52),(0xaa0ef7a42a7d24c0,22,36),(0x1444898071d945580,23,50),(0x5fe70c53edb4ee40,23,53),(0x2d11450b97f28c870,25,53),(0x72c10b3bca207660,29,29),(0xedd3531c1f001cc0,29,32),(0x12fb4a89085ec060,29,43),(0x2044cdae60a74d150,31,47),(0x11ccb7d3396098a0,32,43),(0x2083aad771ef47b8,32,44),(0x546d75cf252e1fe0,32,45),(0xfb8d7c4e181a6a0,32,46),(0xa0f6d0f28b1c840,32,47),(0x1abbb8de51868fc10,32,53),(0x174ee6995004890,33,43),(0xb97640cdd9d3e6f0,33,47),(0x978f51b0ce9afd60,35,51),(0xe6a1fa08da796b0,36,38),(0x19b4263e856ed9f0,36,43),(0x2f69fb16af66dcad0,36,46),(0x1720965e16330c600,36,49),(0x12cef66ea3d9a4b50,36,53),(0x33a7678829e490,37,44),(0x20eab18c2a5f048,38,38),(0x1505c06b6564350,38,43),(0xc26ecfedebc7210,38,46),(0x204e8f63b452cfb8,41,47),(0x2953de80971a9bb8,41,53),(0x959032bffe4a2c90,43,50),(0x26c918f037f88218,43,53),(0x2ab5bb2e33a42b3,44,44),(0x11b65dc74f70215,44,45),(0x3fd6259f1d5370f8,44,46),(0x9b6c5d0ae153cf4,44,51),(0x2ed742378567dc98,44,53),(0x30dcfea3ea8ba570,46,50),(0x4429f0047cb086e90,49,51)]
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
theorem conclusion : AffineWireTree.Solves t462 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N462

namespace W113Vega13.C12.N465
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t465
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t465.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x35782b069ac32c97e,0x1101001010021,[.raw 2 0x177ddfd 10 0x1370135012d06012702]⟩,⟨2,0xe3fc79a19b7a9594,0x101001011021,[.raw 2 0x377dd7d 16 0x136012f012d0601350130012f022408]⟩,⟨2,0x81be6153156472be6,0x101001010021,[.raw 2 0x377ddfd 10 0x12d0201370135012706]⟩,⟨2,0x34a07d17a9e386118,0x1000110121100,[.raw 2 0x1fd775f 23 0x193719361930022b192702263224320f0135012f012d06]⟩,⟨2,0x24414e8efa6c6c44,0x1010110121100,[.raw 2 0x1dd775f 15 0x19371935012b19270126190b012d02]⟩,⟨2,0x19da06ce5297660c8,0x1001010100120,[.raw 2 0x1f777df 14 0x1300201360135022f012d02240a]⟩,⟨2,0x106183a4469eed282,0x1001010101120,[.raw 2 0x1f7775f 16 0x1360130012f060135012f012d022408]⟩,⟨2,0x11ff79172a615a,0x201001010011,[.raw 2 0x3f7ddf5 27 0x12d0219370a3505341431052f01260f25282406160210040f3717]⟩,⟨2,0x500d251ab788d9724,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1320201350133012f06]⟩,⟨2,0x6aa4acf814d275ee,0x110101010021,[.raw 2 0x35dddfd 16 0x135012f012d02240801360130012f06]⟩,⟨2,0x80a09e5dc0b8b8920,0x110101021110,[.raw 2 0x35ddf57 33 0x2933601fa2f0b2c062601fa240a213c203c1d0a10320d02ac1501370135013406]⟩,⟨2,0x203f6e6322be15696,0x110101011201,[.raw 2 0x35ddd7d 36 0x1af377d3602ac3503a92f7d2e052c0e2b322809262821461f140e01fa0603901b013002]⟩,⟨2,0x43468c54b6ae9c94e,0x100100121100,[.raw 2 0x37df75f 29 0x7d374b327d2f01af2d032c082b01261420321e2818140f02ac17013502]⟩,⟨2,0x4789d6b7b9dc0fdc0,0x110021000111,[.raw 2 0x35fdfd5 10 0x1350133012f06013202]⟩,⟨2,0xba4fe024995529f6,0x1001011210001,[.raw 2 0x1f75dfd 25 0x1370135013402060814363c2f012c081d021c08190a102d0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t465.length) := [(0x86c0e5bd4187d04e0,3,13),(0x21dd0de5c11820fe60,3,32),(0x4ba67e0659297f66e4,6,13),(0x18c0225dd7e141d6a8,6,30),(0xa74e39d0805d54dc0,6,32),(0xbb5974b979089f17c,6,35),(0xa1095c1c8b6ac047c,6,41),(0x438b7bd09041a901e,6,44),(0x17f196856f5f9a08b4,6,45),(0x2ab7aa53fbcd3e4aa,12,49),(0x1189719f04b2e8e5b0,13,13),(0x17006e61c9e97c502,13,43),(0x195d13f599ab7a818,13,44),(0x2e1d299f8456655f88,13,47),(0xd5efe64957373e646,13,55),(0x77093db95e509c790,14,35),(0x26a8e9fd205aadd500,14,36),(0x4f0ae8f78730e050,14,44),(0x17d34bdbb34a478190,14,54),(0x143d16c3107a0d2248,15,47),(0xf4e0ab04360175da2,15,54),(0x11b2abf551cab76066,15,55),(0x66b316bf9c48c0862,16,54),(0x108a1fcd37aed2a88,20,20),(0x1e185aeddd2ee710,20,44),(0x20891acb89ae2362ee,21,47),(0x2f237fd414dc8cd6,23,43),(0x76cf8630600daa4e6,24,50),(0x15e7e0c4c7af227a94,28,53),(0x10f8d09290c5a169aa,28,55),(0x386a4addb4fba37e8,29,29),(0x53f1f6a429a401488,29,32),(0x1112a599d581d39f0,29,44),(0x71503659b3b2b928c,29,53),(0x79c9c518936b14bc,29,55),(0x2e7aaded14a60556,30,43),(0x6650a3d7ae1b475e4,30,55),(0xd6cbe48b6628b9e,31,44),(0x1a9b6fc1b4f5fb8cf4,31,47),(0x8c16496a27819c6d6,31,53),(0xeccf0607800af0ba,32,43),(0x8b4e1c1f993a7632,32,44),(0x173e4960b1438fe51e,32,46),(0xba344692fdbaafbe2,32,54),(0x8e5b19c2c23e22a58,32,55),(0x2ea2759f53f2f27688,33,47),(0xc881080a1d8b4cfcc,33,54),(0x7e008f40efe3fb834,35,51),(0xa870f3981e21b7cc,36,38),(0x6cfe2a2c20366f96,36,43),(0x205412ba1408d7cba4,36,46),(0x122102c198dd96d814,36,49),(0x690561d6868c9e2,38,38),(0x11abe52700030127,38,44),(0x27ee35107b4f3cd09,38,47),(0x1e90265ad9da8e06,38,55),(0x18cfbe463052645db,41,47),(0x3bd2a7ba05d98e4,43,43),(0x23315bc6b53bd1f1c,43,45),(0x1f075280f13f6ef76,43,46),(0x2a721899605b769ad,43,50),(0x49f999a60f79cf01,43,51),(0x1ba215f9bb5eca5d0,43,54),(0x2fb7a8f0f37abc62b,43,55),(0x19e324d3c91502e2,44,44),(0x345ffae3c8f0b2161,44,47),(0x124af4d84840528e8,44,53),(0xf43fc5e68d81e188,44,54),(0x36da526d06cedc5a5,44,55),(0x3a61cdbfd1ae00dc1,45,53),(0x67ec6f24c28796bb3,45,55),(0x1df053b3f2cfa6f46e,46,50),(0x1396034c2948bba912,46,53),(0xfe6e0a7d8c3cf19a1,49,51),(0xaa11edb3166454b32,49,55),(0xc0c951fabb5234aa0,51,51),(0x27463a0d137968f0fb,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t465 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N465

namespace W113Vega13.C12.N466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1c2ca,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909012d02]⟩,⟨2,0x33e06,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,484,0x1001010100120,[.raw 2 0x1f777df 14 0x1300201360135022f012d02240a]⟩,⟨2,4646,0x10110121100,[.raw 2 0x3dd775f 13 0x12b192701261907012d020c04]⟩,⟨2,36621,0x101001011021,[.raw 2 0x377dd7d 16 0x136012f012d0601350130012f022408]⟩,⟨2,86529,0x110101021110,[.raw 2 0x35ddf57 31 0x2933601fa2f0b2c062601fa240a213c203c1d0a10320d02ac150134020c04]⟩,⟨2,67143,0x1110101021110,[.raw 2 0x15ddf57 32 0x2933601fa2f0b2c062601fa240a213c203c1d0a10320d04d80c02ac17013402]⟩,⟨2,40676,0x110101011021,[.raw 2 0x35ddd7d 14 0x1360135022f012d02240a013002]⟩,⟨2,50042,0x10110120100,[.raw 2 0x3dd77df 23 0x19351934192f012c01263224190d0136012f012d020c08]⟩,⟨2,0x1b750,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1320201350133012f06]⟩,⟨2,0x1cd8b,0x100100121100,[.raw 2 0x37df75f 25 0x32336432642f322d022c032b14200a110a10320c7d15013502]⟩,⟨2,0x25ed8,0x110021000111,[.raw 2 0x35fdfd5 10 0x1350133012f06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t466.length) := [(15546,0,0),(29811,0,1),(29342,0,2),(29348,0,3),(30553,0,4),(29143,0,5),(29321,0,6),(29883,0,7),(28956,0,8),(28922,0,9),(29007,0,10),(29991,0,11),(29356,0,12),(14586,1,1),(29667,1,2),(29505,1,3),(31040,1,4),(29408,1,5),(29595,1,6),(29344,1,7),(29605,1,8),(29707,1,9),(29408,1,10),(29914,1,11),(29613,1,12),(14985,2,2),(29782,2,3),(29509,2,4),(30113,2,5),(29897,2,6),(29651,2,7),(29883,2,8),(29953,2,9),(29835,2,10),(29659,2,11),(29900,2,12),(14977,3,3),(29564,3,4),(29916,3,5),(29911,3,6),(29982,3,7),(29921,3,8),(29906,3,9),(29951,3,10),(29903,3,11),(29916,3,12),(27410,3,21),(0x27933,3,31),(0xdcbfa,3,32),(0x7340d,3,33),(0xaa113,3,53),(14518,4,4),(29761,4,5),(29649,4,6),(29106,4,7),(30124,4,8),(30045,4,9),(29982,4,10),(28890,4,11),(29561,4,12),(14680,5,5),(29813,5,6),(30684,5,7),(29257,5,8),(29259,5,9),(29898,5,10),(30704,5,11),(29863,5,12),(14898,6,6),(29975,6,7),(29816,6,8),(29854,6,9),(29821,6,10),(29907,6,11),(29864,6,12),(0x1f977d,6,13),(0xe1767,6,25),(0xa977c,6,29),(0x4ddd9,6,30),(0x1cadd,6,32),(0x1cb768,6,37),(11058,6,44),(0xf1003,6,45),(0x1ce58f,6,50),(14927,7,7),(29943,7,8),(29865,7,9),(29526,7,10),(29414,7,11),(29942,7,12),(0x407afe,7,47),(14848,8,8),(29758,8,9),(29888,8,10),(30516,8,11),(29842,8,12),(14906,9,9),(29988,9,10),(30444,9,11),(29854,9,12),(14624,10,10),(30164,10,11),(29891,10,12),(0xfa137,10,51),(14266,11,11),(29866,11,12),(14939,12,12),(0x6da60,12,15),(0x2cfdb,12,17),(0x689b5,12,24),(13430,12,38),(79463,12,43),(15653,12,44),(0x368cba,12,45),(0x138977,12,49),(0x5394f,12,51),(0x37a22,13,51),(0x4712e,13,54),(0x35773,14,35),(0xee163,14,36),(11118,14,44),(0x72553,14,47),(0x36db5,14,54),(0x30fa3,15,47),(0x3c00e,16,54),(4981,17,44),(0x7015a,17,47),(12971,18,44),(11736,20,20),(5007,21,44),(12652,22,38),(64031,23,47),(0x28411,23,50),(76938,25,47),(0x42859,27,47),(1038,29,44),(15148,30,44),(0x48a46,31,35),(7020,31,44),(0x90fdd,32,36),(11619,32,44),(0x65972,32,46),(0x484f9,32,47),(0xb5a0d,33,47),(0x5712b,35,46),(10888,36,38),(0x13b74c,36,40),(57845,36,43),(4861,36,44),(0x100f24,36,46),(0xc3045,36,47),(0x5d19c,36,49),(0x2d710,36,51),(10269,37,43),(13717,37,44),(1241,38,43),(0x96422,40,50),(0x1c05b,43,45),(11585,43,46),(58168,43,47),(75130,43,50),(71873,43,54),(1246,44,44),(0xb50e8,45,45),(0x1085e2,46,55),(0x11df0f,47,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(925,![19,9,-6,0,-22,27,3,-18,20,17,6,-40,0]),(1044,![30,-18,8,0,-31,29,-1,40,-28,-34,-20,-3,0]),(1077,![28,31,-24,0,-17,0,36,-37,-3,-27,2,40,0]),(4035,![6,10,2,0,-11,-14,3,20,1,-3,40,-4,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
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
theorem conclusion : AffineWireTree.Solves t466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N466

namespace W113Vega13.C12.N468
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t468
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t468.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x1af048838e50218c0920a,0x101001010021,[.raw 2 0x377ddfd 10 0x12d0201370130012706]⟩,⟨2,0x48385a4ffe2815c33a5fa,0x101001020011,[.raw 2 0x377dff5 15 0x12d0219371930012b19270126190b]⟩,⟨2,0x10250e7d611937d5bc974,0x1101001020011,[.raw 2 0x177dff5 15 0x1370130012d06012b192701261907]⟩,⟨2,0x32ce14a30e611f933da9c,0x1110101000112,[.raw 2 0x15ddfd7 13 0x1937012c012a19070134020304]⟩,⟨2,0x872371085098916c525c,0x1110101001112,[.raw 2 0x15ddf57 13 0x1937012c012a32031909013402]⟩,⟨2,0x18fb92c56ef30da0a9cb4,0x201001010011,[.raw 2 0x3f7ddf5 27 0x12d021e370a360534193123300f2f012605251424061706103217]⟩,⟨2,0x109445fc086c6201af26c,0x110101010021,[.raw 2 0x35dddfd 19 0x13701360135022d01270224020d0130020304]⟩,⟨2,0x120d1489df191e67ac554,0x1110201011001,[.raw 2 0x15fdd7d 10 0x137020130012e012706]⟩,⟨2,0x241d5895864a21b2925d0,0x110100200110,[.raw 2 0x35dffd7 19 0x192f012c01291907013701340130020602030a]⟩,⟨2,0x2110d88067404a5d7e41c,0x1000110121100,[.raw 2 0x1fd775f 19 0x1930012b012632243203190b0135012f012d06]⟩,⟨2,0x272ec68d7f7af718df1c,0x1010110121100,[.raw 2 0x1dd775f 15 0x19371930012b19270126190b012d02]⟩,⟨2,0x1169be1d3d8f19b286684,0x101201011001,[.raw 2 0x377dd7d 19 0x12e020304013701360135023001270224020d]⟩,⟨2,0x1165a93de444597ee343c,0x1110100020110,[.raw 2 0x15dffd7 29 0x32372d362832042c021d021802140213040f140d371501340206020306]⟩,⟨2,0x13f90d4dbf4a0defc3d20,0x1110100021110,[.raw 2 0x15dff57 38 0x7cf3706eb32323106872f4e2c022b141d281c281428112810280f02f20d08811b0134020604]⟩,⟨2,0x1415872bb01ab3c7afc2c,0x1210110101100,[.raw 2 0x1dd775f 27 0x1e370a360534193123300f2f012605251424061706103217012d02]⟩,⟨2,0x83f3b06259cd695acd44,0x110101010201,[.raw 2 0x35dddfd 41 0x6d23704bf364b3303f42e302c4c2b132a41260196246e2002b61f01aa1d01e61510821b0130020304]⟩,⟨2,0xefd3049de1fdb96be514,0x110101011201,[.raw 2 0x35ddd7d 35 0x6873702932f302c302b032a029328302602d41f01c81c1e161e116e0e0c8e19013002]⟩,⟨2,0x12141fe1ddbd19265029c,0x1210101011001,[.raw 2 0x1dddd7d 36 0x137022836018c3455337332733103a93001e12f039f2d06260a25261e1a1b301003f41b]⟩,⟨2,0x23bb74700b47f0721ff30,0x1001010210001,[.raw 2 0x1f77dfd 31 0x13701340130061437232f0f2d012c0a230a1e021d06190814021228062d17]⟩,⟨2,0x384d59e2ef6acbd7671dc,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1320201350133012f06]⟩,⟨2,0x156402ae8415b08d102c8,0x110200100100,[.raw 2 0x35ff7df 14 0x1360201350130012e022404030a]⟩,⟨2,0x54f43be553346e088b6c4,0x100100121100,[.raw 2 0x37df75f 39 0x1c8376436048d3308cc3207b62f03db2d242c132b01c8230196205a1228116e0f0aad1b013502]⟩,⟨2,0x1ae29a827be3c341fa978,0x110100200100,[.raw 2 0x35dffdf 29 0x1360201261421141e141a5c190a170a160a141412140d02e80301ff17]⟩,⟨2,0xe0391ddcccac775058c0,0x210110101100,[.raw 2 0x3dd775f 31 0x1434053305320a311e2f0527012605250a24061f0610371701370130012d06]⟩,⟨2,0x27657b8e227fc68c62198,0x210010001111,[.raw 2 0x3df7f55 16 0x131020137013601320130012d02060c]⟩,⟨2,0x2b98e83a30bcd818a61c,0x110001020111,[.raw 2 0x35fdfd5 36 0x4f1374b36323304bf3104d82d482c2f2b132a05bc200a1d02841503e00d12f919013202]⟩,⟨2,0x2fe61b6ca0b5369584714,0x110021000111,[.raw 2 0x35fdfd5 10 0x1350133012f06013202]⟩,⟨2,0x8a4aab41a90f630c4634,0x110000020111,[.raw 2 0x35fffd5 26 0x2f72f152c132b281c1410140f140e01aa0d03db110132020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t468.length) := [(0x39c3286730f0eb964b1b0,3,41),(0x55010fb358476a12ffb60,6,41),(0x884edbfa7a9676f064d4,6,42),(0x49e1dee53f42ad628e5b8,13,14),(0x45a30c33aa4c2011f3fc,13,44),(0x54dda24c01e85256f07a4,13,51),(0x1cbbb02659759331b3f50,13,55),(0x13431335c7954bdb44520,14,16),(0x95f83769f6333ded3208,14,44),(0x726b123cbfdca0540af38,15,47),(0x72d430794fe073061bb8,15,51),(0x6a49092dfd81d29de7b74,15,55),(0x12bf1ab0cd9559afd1df4,16,44),(0x42db65aee5d1c2bc3002,17,38),(0x1c7e2d7a4107bc1ad2ae4,17,44),(0x11a0d69cbf42a12f3a70e4,17,55),(0x3e1c58e7a6519fef6a0,18,38),(0x533ecb05cbdbfa97d4d4,20,38),(0x267200cf47e74e938808,20,44),(0xa126cb9a8a6f86e47eb74,20,54),(0x558b2ab035bb7ee1562a4,21,50),(0x216efe466b03d8714f28,23,23),(0xdbf2822a6c212716a9d8,23,25),(0x5bbcd53314b735918b48,23,38),(0x29cc3ebfc4d87ca389e48,24,24),(0x1f8508cb9d8646d484514,25,40),(0x4c175dabc12b5468fc614,25,46),(0x223df93c148fe1e7bb2bc,26,54),(0x150ce8960e79d190ce27c,28,55),(0x93addb181ea583cf63cd0,29,29),(0x78f019c76750d4e15a24,29,44),(0x98e3d466128526bc12cdc,30,51),(0x226b075899804ce531e00,31,31),(0xa65122cb7bd1d2a777ee,31,38),(0xac103f28051a61796ef28,31,47),(0x80493f6231f1b8bbafef8,31,54),(0xedb2a192e8a5b0dd42008,32,46),(0xd3ae9eb768e59e519b7c8,33,47),(0xa93657f517c39dd697aa,36,38),(0x4e3f5b84715e6c56aa5,37,38),(0x49212d61b68d57b81ae,38,44),(0xcf094f089b966bd99b9e,38,46),(0x4c86cc6fe161ef6d6ccfa,38,47),(0x19923c5c9f5c18565b104,38,50),(0x91d30a95b18653eb614c8,40,40),(0x76aa623b54f60bdce3d4,41,46),(0x295e0167aee96b47afefc,41,47),(0x4ff107f91a51dc30d0a6,42,47),(0xe8c0a8ca2116b4f027ac,42,54),(0x10c2e4964898e1038c0d7,43,45),(0xcabbfc731749ed66aef0,43,46),(0xdf2e3121cd7013e295e4,43,47),(0x3959ed789fe3117f6ae02,43,48),(0x2e8aea186c8bf4dc516fa,43,50),(0x18ff451c69770e562a9cc,43,51),(0x1e97692f0645dd47828c0,43,54),(0x42a15ecd3fd10686ada72,43,55),(0x6e8ea97c22a087fc38,44,44),(0x14e20293e08d72957aa46,44,45),(0x33af7082896d75e33b120,44,47),(0x314959720886651d8d3ae,45,55),(0xb1d9fa556c35a44efd33e,49,49),(0x187ae57d2e04c00a9d0178,49,55),(0x1e9c8b1e8b98110b6e4de,51,51)]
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
theorem conclusion : AffineWireTree.Solves t468 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N468

namespace W113Vega13.C12.N469
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t469
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t469.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x208c0,0x1010110120100,[.raw 2 0x1dd77df 23 0x193619351930022b192702263224320c3211012d020304]⟩,⟨2,22957,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909012d02]⟩,⟨2,13821,0x10110121100,[.raw 2 0x3dd775f 13 0x12b192701261907012d020c04]⟩,⟨2,0x3988d,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,13446,0x101001011021,[.raw 2 0x377dd7d 19 0x12d02030401360135013001270224020c020d]⟩,⟨2,484,0x1001010100120,[.raw 2 0x1f777df 14 0x130020135012f012d022402030a]⟩,⟨2,25175,0x110101010021,[.raw 2 0x35dddfd 14 0x135012f012d0224080130020304]⟩,⟨2,15500,0x110101011021,[.raw 2 0x35ddd7d 14 0x135012f012d022402030a013002]⟩,⟨2,0x25848,0x110101021110,[.raw 2 0x35ddf57 30 0x532042c02265a2404211420141d0210140d0a0601be0369170134020c04]⟩,⟨2,0x1b750,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1320201350133012f06]⟩,⟨2,0x1cd8b,0x100100120100,[.raw 2 0x37df7df 31 0x323614332832192d012c012b0a24062002190411040f140c37190135020304]⟩,⟨2,0x25ed8,0x110021000111,[.raw 2 0x35fdfd5 10 0x1350133012f06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t469.length) := [(15505,0,0),(29992,0,1),(29538,0,2),(29308,0,3),(30536,0,4),(29112,0,5),(29256,0,6),(29749,0,7),(28919,0,8),(28894,0,9),(28918,0,10),(29919,0,11),(29293,0,12),(14508,1,1),(29432,1,2),(29579,1,3),(30936,1,4),(29346,1,5),(29693,1,6),(29673,1,7),(29689,1,8),(29690,1,9),(29536,1,10),(30011,1,11),(29613,1,12),(14826,2,2),(29939,2,3),(29416,2,4),(30074,2,5),(30020,2,6),(30011,2,7),(29982,2,8),(29965,2,9),(29998,2,10),(29777,2,11),(29960,2,12),(14958,3,3),(29620,3,4),(29912,3,5),(29848,3,6),(29871,3,7),(29840,3,8),(29871,3,9),(29869,3,10),(29851,3,11),(29887,3,12),(0x35e07,3,18),(0x38469,3,33),(35550,3,41),(15455,3,43),(0x3cece,3,51),(14542,4,4),(29846,4,5),(29649,4,6),(29087,4,7),(30085,4,8),(30140,4,9),(30004,4,10),(28879,4,11),(29638,4,12),(14705,5,5),(29809,5,6),(30617,5,7),(29296,5,8),(29283,5,9),(29890,5,10),(30701,5,11),(29891,5,12),(14874,6,6),(29858,6,7),(29760,6,8),(29839,6,9),(29759,6,10),(29862,6,11),(29841,6,12),(0x1f977d,6,13),(0xe1767,6,25),(0xa977c,6,29),(0x4ddd9,6,30),(0x1cadd,6,32),(0x1cb768,6,37),(3305,6,44),(0xf1003,6,45),(0x1ce58f,6,50),(14834,7,7),(29872,7,8),(29783,7,9),(29399,7,10),(29306,7,11),(29859,7,12),(14820,8,8),(29770,8,9),(29832,8,10),(30461,8,11),(29852,8,12),(14917,9,9),(29953,9,10),(30428,9,11),(29867,9,12),(0x6c5a4,9,54),(14596,10,10),(30115,10,11),(29852,10,12),(0x22c65,10,46),(0xfa137,10,51),(14243,11,11),(29845,11,12),(14940,12,12),(0xe6153,12,15),(71986,12,24),(35868,12,38),(40835,12,43),(0x243d39,12,45),(0xa306a,12,49),(0x1cf8c,12,50),(0x17219f,12,51),(0x66dce,13,47),(0x37a22,13,51),(0x7212d,14,35),(0xfad1d,14,36),(12310,14,44),(0x36374,14,47),(2820,17,44),(12801,17,54),(12864,18,44),(1971,19,47),(11736,20,20),(5836,21,44),(78945,21,47),(12652,22,38),(0x52bb0,23,47),(0x28411,23,50),(0x9db1e,24,54),(0x57586,27,54),(15915,30,44),(0x2b1ac,30,54),(49293,31,35),(4597,31,44),(0x87fa1,32,36),(13464,32,44),(0x65972,32,46),(0xab9ff,32,47),(0x92389,33,47),(0x5712b,35,46),(22946,36,38),(0x1934fc,36,40),(66753,36,43),(0xbc513,36,45),(0x174de8,36,47),(0x2bb29,36,49),(0x72122,36,51),(0x2e17d,36,52),(10269,37,43),(16467,37,44),(1241,38,43),(0x96422,40,50),(0x1c05b,43,45),(11585,43,46),(75130,43,50),(1460,44,44),(7532,44,46),(211,44,51),(0xb50e8,45,45),(0xf6faf,46,53),(0xa0969,47,51),(0x90896,47,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(925,![19,9,-6,0,-22,27,3,-18,20,17,6,-40,0]),(1044,![30,-18,8,0,-31,29,-1,40,-28,-34,-20,-3,0]),(1077,![28,31,-24,0,-17,0,36,-37,-3,-27,2,40,0]),(4035,![6,10,2,0,-11,-14,3,20,1,-3,40,-4,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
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
theorem conclusion : AffineWireTree.Solves t469 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N469

namespace W113Vega13.C12.N470
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t470.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x37836c1ffb7f6218,0x1000110121100,[.raw 2 0x1fd775f 17 0x1930012b012632243203190b012d020a04]⟩,⟨2,0x2b115fe027c7cb46,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xb6fb58e907c9adc8,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xceb254a72819906,0x111001021011,[.raw 2 0x357df75 17 0x12d020a0203061930012b012632241909]⟩,⟨2,0x4903108f75d93ab2,0x201001010011,[.raw 2 0x3f7ddf5 10 0x12d02012f020c020706]⟩,⟨2,0x2a35fe24854ac876,0x101001021011,[.raw 2 0x377df75 17 0x12d0203041930012b01263224320a190b]⟩,⟨2,0x57ebffa8b9798a6a,0x1210110101100,[.raw 2 0x1dd775f 10 0x12f020c020706012d02]⟩,⟨2,0x10aaca34c986411e,0x1210100101100,[.raw 2 0x1ddf75f 10 0x12f020c04012d020704]⟩,⟨2,0x27c6d83bce41f7a,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04012d02]⟩,⟨2,0x1006a613865aedf84,0x110100201100,[.raw 2 0x35dff5f 23 0x12f0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x3f5aa7873b621944,0x110101011021,[.raw 2 0x35ddd7d 12 0x12d0224020a020308013002]⟩,⟨2,0x40e3493a45be4d0c,0x1110001001211,[.raw 2 0x15fdf75 19 0x132020c0203061930192e012b19270126190b]⟩,⟨2,0xedd7a2d9dec265f2,0x110001001211,[.raw 2 0x35fdf75 21 0x132020304032c032b022a02290226192532187d0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t470.length) := [(0x1c0ea50119b75b710,3,13),(0x5125e354fea106c8,3,18),(0x400d1406cadec3e4,3,28),(0xe6554c70401754b0,3,33),(0xa61b48ec6530fdac,3,38),(0x18d82848cc3ea6f6,3,41),(0x6b1c7501bc84bccc,3,42),(0x629102ec6162e4f6,3,43),(0x1cc43c57012419e26,10,46),(0x1ee3acd68f84c384,12,22),(0x95ab9ca7f7fcb764,12,27),(0x77744d4edb1a3674,12,31),(0x12a39b129727787e0,12,43),(0x7473147b8a22d5f6,12,44),(0xc2b78c64c75f8eac,13,24),(0x957a83910c62d0a,13,38),(0x443a0946a9e89aa,13,43),(0x19b84016ad6a75252,13,46),(0xdf973f9946a42a0e,13,50),(0x95e2d96df80b032,15,38),(0x161bcbbd843369790,15,47),(0x63d6dce16af261c,15,49),(0x27c700b0f1990cdc0,16,36),(0xcd1cc7091407a66,16,38),(0x11d5acc9f18ada6ae,16,47),(0x220b7dd0708fa6f38,17,36),(0x7598cfb16c4d1de4,17,47),(0x4f4f59a148f9f038,18,36),(0x25a27f53ef4698aa,18,50),(0xf1f00bd7f7d18a68,20,20),(0x62a65902b869f6dc,20,29),(0x415dcb7525583be4,20,46),(0x1ad440e5e7336c0e,20,50),(0x1a79638647c2820c8,21,50),(0x1b3c7ae80e811549c,22,50),(0x12566740edff063e4,23,25),(0x6fc76f98a4e81938,23,29),(0x13aa71a53ff2cbd02,23,47),(0xf1523515f525fb0,24,38),(0xec71ea3848b9554,24,43),(0xbef8a8218423da06,24,47),(0x1af7509da5e85e568,24,48),(0x3e9abac3cfbd877c8,25,36),(0x7598cfb16c4d1de4,25,46),(0x2baf57cef03752a7a,25,48),(0x49c2469c7946dac6,25,50),(0x9d7a271968899156,26,47),(0x4631f5e87e245034,28,50),(0x2849f0ced4b7313f4,29,46),(0x183d0dc8d53cae622,29,50),(0x87e17f4a35fc96a4,30,36),(0x28e24c2671ea29ec6,30,50),(0x1f8518959abb129a0,31,35),(0x2dd87300509b9e880,32,46),(0x377553b66811a89a,33,50),(0x12b40bce07d24db0,35,44),(0x724781023be63b6,36,38),(0x4ccd8d61d6e93966,36,42),(0x1f7b6c150b5ea767c,36,48),(0xb75c83af9d8c6ef52,36,49),(0x70c393f01dbd5a8,38,39),(0x7aad8727a7ca7e,38,43),(0x10cb406c00b6e11,38,44),(0x1782d4b3b94a2069,38,49),(0x45e8feaa8e6603c3d,39,46),(0x369b53cb9f271137,41,50),(0x928087abb4f1f7,43,44),(0x2db42a68fe592ae5,43,45),(0x1499edf21a5d96b3,43,46),(0x111620c062e44ec6,43,47),(0xdb396197628a0aa,43,49),(0x295dd8b5a6459929,44,45),(0x373fcce8075f8ab5,44,46),(0x1280ffbb2da18d28,44,47),(0x1414c2a90e008b6d,44,48),(0x1ebb5ac03f2c52381,48,48),(0x220bec4085eead745,49,49),(0xa6301912e939e982,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t470 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N470

namespace W113Vega13.C12.N472
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t472.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x100348063566741d80,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13202032c032b022a022902261925321f7d0f]⟩,⟨2,0xda760899e75d317a8,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13202492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x6694ba731c26eb8a0,0x210100101100,[.raw 2 0x3ddf75f 10 0x12f02012d020c020706]⟩,⟨2,0x270426f09a1fcfdd38,0x110100201100,[.raw 2 0x35dff5f 23 0x12f0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x2a7913383609c87034,0x1001201110000,[.raw 2 0x1f7d5ff 29 0x13102283228302d2f052e052d022b261f0218021602140410120d3719]⟩,⟨2,0x3477aaeef303c1c,0x1101001210001,[.raw 2 0x177ddfd 10 0x12e0223020c06012702]⟩,⟨2,0x29bfd0ae6d3963f4c,0x1000110120100,[.raw 2 0x1fd77df 17 0x1930012b012632241909012d020a020306]⟩,⟨2,0xa4f8cf569eace83a0,0x201001010011,[.raw 2 0x3f7ddf5 10 0x12d02012f020c020706]⟩,⟨2,0xca8ae8b273001734,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xaa608a35fff5e41cc,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xa36d11ab5968f4774,0x110210001111,[.raw 2 0x35f7f55 29 0x283228302d2f052e052d022b261f0218021602140410120d3719013102]⟩,⟨2,0xda15826492abdb8c,0x110101010021,[.raw 2 0x35dddfd 12 0x12d0224020a060130020304]⟩,⟨2,0x1136ad5b8e57fd6c00,0x110101010201,[.raw 2 0x35dddfd 35 0x1963101962f032c112b022a082601962414211e203c1f1e1d5a0e02de190130020304]⟩,⟨2,0x1c1e7888240ea63c0,0x1001010101210,[.raw 2 0x1f77777 35 0x13002030401963101962f032c112b022a082601962414211e203c1f1e1d5a0e02de19]⟩,⟨2,0xb5cdfcb435149aff0,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013202]⟩,⟨2,0x1410f1d2840f1ab414,0x110200101100,[.raw 2 0x35ff75f 27 0x12f024b324b314b30192e022c032b32243c1f14170a14320d7d17]⟩,⟨2,0x82ff2fbb6a468278,0x100101210001,[.raw 2 0x37dddfd 14 0x12e02240223060130020a020306]⟩,⟨2,0x626374e4660c4b104,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0x1cad8bdba9ce82038,0x110010200111,[.raw 2 0x35f7fd5 31 0x1c83001c82f092b012a032901c8233222501f0a1e320d01e1150131020304]⟩,⟨2,0xc0fd6e1d11e1f6864,0x1001010010211,[.raw 2 0x1f77df5 34 0x4b324b30192e062c092b1e1f0a1a32180a170a140a10320e320d01fa1b012f020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t472.length) := [(0x47e52f9be97451a580,3,15),(0x2bb7c9e48f8b0be738,3,16),(0x64de332bffba6458,3,19),(0x4313c089c83030914,3,41),(0x22e440109f222eef0,3,42),(0x1d97ae65b87fcc1798,6,29),(0x3d991679c00762e5c,7,42),(0x2d8e0af15dbc5fcae,10,38),(0x1eb3531cdecc82e7d0,12,15),(0x3086e6d242784af648,13,14),(0xf548b02b8164eab00,13,17),(0x6dc4b4797de1f9ac8,13,18),(0x1440035d0689e49000,13,31),(0x63a1ed0f473cc8548,13,33),(0x3595738473c5472ec,13,43),(0x7aa3d37b13e8423b0,14,29),(0x1767e0e75231e42300,14,32),(0x36ce2128a9aee46b4,14,38),(0x76fe3c1d732aadb58,15,15),(0x2c280846ef6798194,15,43),(0x1fefc7f0e5c6371d0,15,44),(0x80ef058414e794a084,15,47),(0x70b58bcd013a4ca58,16,16),(0x19515d164e6002e68,16,18),(0x3039c2d4090a917a8,16,24),(0x14f1d1cf7d16cb5e4,16,44),(0x26e7e1a6f0983c3474,16,47),(0xb1ccd9b1bd080d3c,17,44),(0x192d104f63974d36a4,17,50),(0x32c8f4108d020c76c,18,43),(0x76a736f2a6c8fe54,19,44),(0x131894082e0f60252,20,38),(0x29f615413bf51b8e4,21,39),(0x327b3dec9873f7be38,23,35),(0xc979655bc3add1c70,23,39),(0x534047f701e6cc3908,24,25),(0xd8fa7619728b790c,24,43),(0x673a2d05bdfc1a98,24,44),(0x7168a61f6425456b8,25,46),(0x228557c3bb9f70bd40,25,50),(0x34951d9554f92225c,26,43),(0x1ef63cdefa79045fc,26,44),(0x12017a17c161beda8,27,43),(0x20608746143bc3b98,28,44),(0x489fbf8c53fdfd9c8,29,31),(0x42b7422157fc3604,29,38),(0x1f9e236b04f005d23c,29,49),(0x75d7258e2bb2171018,30,31),(0x4a1633bbf41402b86,31,38),(0x17b8ef8ad44d744ae8,31,39),(0xf2f0a740b38f65f4,31,41),(0xcf589c3b13b8469f8,31,43),(0x6f57a43ebb9f3cb054,32,46),(0x1651328250724f8f6,33,38),(0x1d89b51aaf26c92b0,33,43),(0x25ed4ce8833f085c4,36,38),(0x79552617f58d6452,38,38),(0x523c0a05957a44e0,38,43),(0x5dd2c4036c91784b,38,44),(0x16b417cd30ecc0803d,38,50),(0x6eb84e1d07e09b184,39,42),(0x88b43f20856e879a,41,43),(0x786bf114057e7360,41,46),(0x3daabec1cbcd538,42,43),(0x546557598b17e0e,42,44),(0x5845342d3c82eb8ee,42,45),(0x59424c31d950f9982,42,48),(0x140f8c820b47409a0,42,50),(0x1ac44b191202a6ea,44,44),(0x31f7f5a0d090f67ea,44,45),(0x109feff3c07b05e22,44,47),(0x1e34d99056e9235e90,45,49)]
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
theorem conclusion : AffineWireTree.Solves t472 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N472

namespace W113Vega13.C12.N473
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t473.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x9eb4b0792e185733ade0,0x110101010201,[.raw 2 0x35dddfd 35 0x1963101962f032c112b022a082601962414211e203c1f1e1d5a0e02de190130020304]⟩,⟨2,0xfb772acd17a213538742,0x1101201010001,[.raw 2 0x177ddfd 8 0x12e020c04012702]⟩,⟨2,0x3a480df675c3922101ea,0x110101010021,[.raw 2 0x35dddfd 12 0x12d0224020a060130020304]⟩,⟨2,0x240f448f4d5f6e34c764,0x1101001210001,[.raw 2 0x177ddfd 10 0x12e0223020c06012702]⟩,⟨2,0x181649a228ecc4bba785a,0x201001010011,[.raw 2 0x3f7ddf5 10 0x12d02012f020c020706]⟩,⟨2,0x1bd5746716252fd5db4c2,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x30984ff975e984573c58,0x1001101211000,[.raw 2 0x1f5dd7f 10 0x1310203040132022204]⟩,⟨2,0x2ebd96f4f340c95c446e8,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x131020132020304]⟩,⟨2,0x2a7c473928791a47d64,0x1001102111000,[.raw 2 0x1f5f57f 8 0x131020304013202]⟩,⟨2,0xde8e21272a7d7e64c004,0x1000110121100,[.raw 2 0x1fd775f 17 0x1930012b012632243203190b012d020a04]⟩,⟨2,0x187869b3c721b3cf911d0,0x1001100110200,[.raw 2 0x1f5f5ff 37 0x3db317d3003902f0b2c132b321d01a0181e141e121e106e0e1e0d640c04d81b0132020304]⟩,⟨2,0xb2cbc7c79d4508995a86,0x1001010100210,[.raw 2 0x1f777f7 26 0x130027d3101962f0b2b06264621321f0a173c0e01fa0302ac13]⟩,⟨2,0x3381d4b1e78613c69564,0x1001010121100,[.raw 2 0x1f7775f 17 0x1930012b012632031909012d0224020a06]⟩,⟨2,0x3857e6984cfa3a9e696de,0x110100201100,[.raw 2 0x35dff5f 23 0x12f0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xc41c4f26d5058efe8570,0x110100101200,[.raw 2 0x35df77f 27 0x12f02332c102b032a13261e211e1a02de1701a00e01be0d06eb13]⟩,⟨2,0x9e728c5025d46e89002a,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0xb7dbde5a64ab2c28fe52,0x111001010021,[.raw 2 0x357ddfd 12 0x12d020a0401300224020306]⟩,⟨2,0x18affb3b7ac26a2a1293c,0x110010200111,[.raw 2 0x35f7fd5 10 0x1320222040131020304]⟩,⟨2,0x5ff55fd6daed66fae,0x111001020011,[.raw 2 0x357dff5 17 0x12d020a041930012b012632243203190b]⟩,⟨2,0x241fea41989c6b94d986,0x111001021011,[.raw 2 0x357df75 17 0x12d020a0203061930012b012632241909]⟩,⟨2,0x1565006e862d535883746,0x110011000211,[.raw 2 0x35f5ff5 37 0x1320202c53102c52f4b2e4b2d0d2c0a2b0326461d01c81864162811058a0c058a0305ee1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t473.length) := [(0x2361ccc1707f3b0efaa72,3,38),(0x7ce52f2f8f97f1b605c4,3,42),(0x1e01fed2e44b6adc301e8,12,13),(0xc29106b77645fa5ddb6ac,12,15),(0xa2f188ff01277fc43c58,12,38),(0x340d405396589d5d5850c,13,14),(0xd559fbd4017a1a58f8,13,18),(0x6efa3b27958675ee94d0,13,43),(0x1cbd61071d3c5d0a10c0,13,44),(0xd526a22405df4de90c10,14,29),(0x6d06f9a1c527c1a9dcfc,14,32),(0x276009db7f9b2d3a3a90,14,43),(0x7b683088ad74a52dc28a,15,43),(0x2a5893fecb74cf04a94e,15,44),(0xb895d9448e5d5ad8c36e6,15,47),(0x942c51fa0985764898f8,16,16),(0x64fdbb68a470472f03e,16,43),(0x172b3a334d749ed48d09c,16,47),(0x28ddef3f5cedd127e080,17,43),(0x10ded9005abb5f8f9016,17,44),(0x1c9bcbfe7cd307dcc446,18,44),(0x88d9f79102d023408260,18,45),(0x4b77d6fdd7c15de8bf76,19,43),(0x27a1a8255e51c4f4a5e0,20,38),(0x2038b4f89b7425955626,20,44),(0x708989396e90d2c28b78,20,45),(0x2573df825f0afb9cdf32,21,39),(0x8a883f0ae91a1e54ca80,21,47),(0x2f699d2dd3078ac53924,22,22),(0x1cc58e970653f51d468c4,23,25),(0x5591450060e81e0581b8,23,35),(0x3fcc7b59dbdf0c80a33a8,23,39),(0x3fd7246886f1dcc148fa,23,43),(0x392e84b3576a0a3700008,23,48),(0x461947ab9c58dd39f414c,24,25),(0x3c6770e069477bc5c904,24,32),(0x32d54683ee3b084bb288,24,38),(0x17f038e5f92c0c50a626,24,43),(0x6a95b458a9ecdb2f938,24,44),(0x397b3561533e1a552485a,25,46),(0x4449392f2f120a50a4312,25,48),(0x7e29a1510cf91a3922ce2,25,49),(0xcd0dfe4d8271d49664ec,27,39),(0x18923aa1a0ef1893ad616,28,49),(0x523184ad0c878250670cc,30,31),(0x44af47b04a1edbda656e8,30,36),(0x45b666cbeee9018a55310,30,49),(0x4387e6f887aff52869442,31,39),(0x95fd47b8eaf727a504a2,31,43),(0x60ff71cae5301baa5b9aa,31,50),(0x964c5dfb9c5c7be080fe8,32,46),(0x61668fc069fd15f84da,33,43),(0x4727f14f2f5fbf24b43d0,33,45),(0xf73aae6a8ae73fc515aa,33,47),(0x6fffd4afa93bb26e88fa,35,42),(0x99e08a8625d215385a52,36,38),(0x673cb4b38b229f08c56a,36,41),(0x66fc4ec6aacfb2a3db4,38,38),(0x4f80bd2c65caa5a2d0b,38,44),(0x4a28aacb2cc4b7b9b699,38,47),(0x7ef1489528a28e37065c,38,49),(0x258b57e2262cfce2b6c,41,44),(0xedc8cc4d63c38dd40af,41,46),(0xed180c6a70b9c57ced38,41,47),(0x3fd6dcb37a164643e8b0,41,49),(0x7ae97a2d0b25c8f014,42,43),(0x56a5dcd4ca5e9cbedf7,42,49),(0x5749511326c98f529917,43,49),(0xb99ecdff8b6ec91569ab,44,47),(0xe2c998ecbb6298e05f77,44,48),(0x4a236c1cbfcbda796b73,44,49)]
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
theorem conclusion : AffineWireTree.Solves t473 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N473

namespace W113Vega13.C12
open QuadraticCertificate FlatCases
theorem solve473 : AffineWireTree.Solves t473 goal := N473.conclusion
theorem solve472 : AffineWireTree.Solves t472 goal := N472.conclusion
theorem solve471 : AffineWireTree.Solves t471 goal := AffineWireTree.combine t471 l471 goal solve472 solve473
theorem solve470 : AffineWireTree.Solves t470 goal := N470.conclusion
theorem solve469 : AffineWireTree.Solves t469 goal := N469.conclusion
theorem solve468 : AffineWireTree.Solves t468 goal := N468.conclusion
theorem solve467 : AffineWireTree.Solves t467 goal := AffineWireTree.combine t467 l467 goal solve468 solve469
theorem solve466 : AffineWireTree.Solves t466 goal := N466.conclusion
theorem solve465 : AffineWireTree.Solves t465 goal := N465.conclusion
theorem solve464 : AffineWireTree.Solves t464 goal := AffineWireTree.combine t464 l464 goal solve465 solve466
theorem solve463 : AffineWireTree.Solves t463 goal := AffineWireTree.combine t463 l463 goal solve464 solve467
theorem solve462 : AffineWireTree.Solves t462 goal := N462.conclusion
theorem solve461 : AffineWireTree.Solves t461 goal := AffineWireTree.combine t461 l461 goal solve462 solve463
theorem solve460 : AffineWireTree.Solves t460 goal := N460.conclusion
theorem solve459 : AffineWireTree.Solves t459 goal := AffineWireTree.combine t459 l459 goal solve460 solve461
theorem solve458 : AffineWireTree.Solves t458 goal := N458.conclusion
theorem solve457 : AffineWireTree.Solves t457 goal := N457.conclusion
theorem solve456 : AffineWireTree.Solves t456 goal := AffineWireTree.combine t456 l456 goal solve457 solve458
theorem solve455 : AffineWireTree.Solves t455 goal := AffineWireTree.combine t455 l455 goal solve456 solve459
theorem solve454 : AffineWireTree.Solves t454 goal := AffineWireTree.combine t454 l454 goal solve455 solve470
theorem solve453 : AffineWireTree.Solves t453 goal := AffineWireTree.combine t453 l453 goal solve454 solve471
theorem solve452 : AffineWireTree.Solves t452 goal := N452.conclusion
theorem solve451 : AffineWireTree.Solves t451 goal := N451.conclusion
theorem solve450 : AffineWireTree.Solves t450 goal := AffineWireTree.combine t450 l450 goal solve451 solve452
theorem solve449 : AffineWireTree.Solves t449 goal := N449.conclusion
theorem solve448 : AffineWireTree.Solves t448 goal := N448.conclusion
theorem solve447 : AffineWireTree.Solves t447 goal := AffineWireTree.combine t447 l447 goal solve448 solve449
theorem solve446 : AffineWireTree.Solves t446 goal := AffineWireTree.combine t446 l446 goal solve447 solve450
theorem solve445 : AffineWireTree.Solves t445 goal := N445.conclusion
theorem solve444 : AffineWireTree.Solves t444 goal := AffineWireTree.combine t444 l444 goal solve445 solve446
theorem solve443 : AffineWireTree.Solves t443 goal := N443.conclusion
theorem solve442 : AffineWireTree.Solves t442 goal := N442.conclusion
theorem solve441 : AffineWireTree.Solves t441 goal := AffineWireTree.combine t441 l441 goal solve442 solve443
theorem solve440 : AffineWireTree.Solves t440 goal := N440.conclusion
theorem solve439 : AffineWireTree.Solves t439 goal := AffineWireTree.combine t439 l439 goal solve440 solve441
theorem solve438 : AffineWireTree.Solves t438 goal := N438.conclusion
theorem solve437 : AffineWireTree.Solves t437 goal := AffineWireTree.combine t437 l437 goal solve438 solve439
theorem solve436 : AffineWireTree.Solves t436 goal := AffineWireTree.combine t436 l436 goal solve437 solve444
theorem solve435 : AffineWireTree.Solves t435 goal := AffineWireTree.combine t435 l435 goal solve436 solve453
theorem solve434 : AffineWireTree.Solves t434 goal := N434.conclusion
theorem solve433 : AffineWireTree.Solves t433 goal := N433.conclusion
theorem solve432 : AffineWireTree.Solves t432 goal := N432.conclusion
theorem solve431 : AffineWireTree.Solves t431 goal := N431.conclusion
theorem solve430 : AffineWireTree.Solves t430 goal := AffineWireTree.combine t430 l430 goal solve431 solve432
theorem solve429 : AffineWireTree.Solves t429 goal := N429.conclusion
theorem solve428 : AffineWireTree.Solves t428 goal := AffineWireTree.combine t428 l428 goal solve429 solve430
theorem solve427 : AffineWireTree.Solves t427 goal := AffineWireTree.combine t427 l427 goal solve428 solve433
theorem solve426 : AffineWireTree.Solves t426 goal := N426.conclusion
theorem solve425 : AffineWireTree.Solves t425 goal := N425.conclusion
theorem solve424 : AffineWireTree.Solves t424 goal := AffineWireTree.combine t424 l424 goal solve425 solve426
theorem solve423 : AffineWireTree.Solves t423 goal := N423.conclusion
theorem solve422 : AffineWireTree.Solves t422 goal := AffineWireTree.combine t422 l422 goal solve423 solve424
theorem solve421 : AffineWireTree.Solves t421 goal := N421.conclusion
theorem solve420 : AffineWireTree.Solves t420 goal := N420.conclusion
theorem solve419 : AffineWireTree.Solves t419 goal := AffineWireTree.combine t419 l419 goal solve420 solve421
theorem solve418 : AffineWireTree.Solves t418 goal := AffineWireTree.combine t418 l418 goal solve419 solve422
theorem solve417 : AffineWireTree.Solves t417 goal := AffineWireTree.combine t417 l417 goal solve418 solve427
theorem solve416 : AffineWireTree.Solves t416 goal := N416.conclusion
theorem solve415 : AffineWireTree.Solves t415 goal := N415.conclusion
theorem solve414 : AffineWireTree.Solves t414 goal := AffineWireTree.combine t414 l414 goal solve415 solve416
theorem solve413 : AffineWireTree.Solves t413 goal := N413.conclusion
theorem solve412 : AffineWireTree.Solves t412 goal := AffineWireTree.combine t412 l412 goal solve413 solve414
theorem solve411 : AffineWireTree.Solves t411 goal := N411.conclusion
theorem solve410 : AffineWireTree.Solves t410 goal := N410.conclusion
theorem solve409 : AffineWireTree.Solves t409 goal := N409.conclusion
theorem solve408 : AffineWireTree.Solves t408 goal := AffineWireTree.combine t408 l408 goal solve409 solve410
theorem solve407 : AffineWireTree.Solves t407 goal := N407.conclusion
theorem solve406 : AffineWireTree.Solves t406 goal := N406.conclusion
theorem solve405 : AffineWireTree.Solves t405 goal := AffineWireTree.combine t405 l405 goal solve406 solve407
theorem solve404 : AffineWireTree.Solves t404 goal := AffineWireTree.combine t404 l404 goal solve405 solve408
theorem solve403 : AffineWireTree.Solves t403 goal := AffineWireTree.combine t403 l403 goal solve404 solve411
theorem solve402 : AffineWireTree.Solves t402 goal := AffineWireTree.combine t402 l402 goal solve403 solve412
theorem solve401 : AffineWireTree.Solves t401 goal := AffineWireTree.combine t401 l401 goal solve402 solve417
theorem solve400 : AffineWireTree.Solves t400 goal := N400.conclusion
theorem solve399 : AffineWireTree.Solves t399 goal := N399.conclusion
theorem solve398 : AffineWireTree.Solves t398 goal := AffineWireTree.combine t398 l398 goal solve399 solve400
theorem solve397 : AffineWireTree.Solves t397 goal := N397.conclusion
theorem solve396 : AffineWireTree.Solves t396 goal := N396.conclusion
theorem solve395 : AffineWireTree.Solves t395 goal := AffineWireTree.combine t395 l395 goal solve396 solve397
theorem solve394 : AffineWireTree.Solves t394 goal := AffineWireTree.combine t394 l394 goal solve395 solve398
theorem solve393 : AffineWireTree.Solves t393 goal := N393.conclusion
theorem solve392 : AffineWireTree.Solves t392 goal := N392.conclusion
theorem solve391 : AffineWireTree.Solves t391 goal := AffineWireTree.combine t391 l391 goal solve392 solve393
theorem solve390 : AffineWireTree.Solves t390 goal := N390.conclusion
theorem solve389 : AffineWireTree.Solves t389 goal := N389.conclusion
theorem solve388 : AffineWireTree.Solves t388 goal := AffineWireTree.combine t388 l388 goal solve389 solve390
theorem solve387 : AffineWireTree.Solves t387 goal := AffineWireTree.combine t387 l387 goal solve388 solve391
theorem solve386 : AffineWireTree.Solves t386 goal := AffineWireTree.combine t386 l386 goal solve387 solve394
theorem solve385 : AffineWireTree.Solves t385 goal := AffineWireTree.combine t385 l385 goal solve386 solve401
theorem solve384 : AffineWireTree.Solves t384 goal := AffineWireTree.combine t384 l384 goal solve385 solve434
theorem solve383 : AffineWireTree.Solves t383 goal := N383.conclusion
theorem solve382 : AffineWireTree.Solves t382 goal := N382.conclusion
theorem solve381 : AffineWireTree.Solves t381 goal := N381.conclusion
theorem solve380 : AffineWireTree.Solves t380 goal := AffineWireTree.combine t380 l380 goal solve381 solve382
theorem solve379 : AffineWireTree.Solves t379 goal := N379.conclusion
theorem solve378 : AffineWireTree.Solves t378 goal := AffineWireTree.combine t378 l378 goal solve379 solve380
theorem solve377 : AffineWireTree.Solves t377 goal := N377.conclusion
theorem solve376 : AffineWireTree.Solves t376 goal := N376.conclusion
theorem solve375 : AffineWireTree.Solves t375 goal := AffineWireTree.combine t375 l375 goal solve376 solve377
theorem solve374 : AffineWireTree.Solves t374 goal := N374.conclusion
theorem solve373 : AffineWireTree.Solves t373 goal := N373.conclusion
theorem solve372 : AffineWireTree.Solves t372 goal := AffineWireTree.combine t372 l372 goal solve373 solve374
theorem solve371 : AffineWireTree.Solves t371 goal := AffineWireTree.combine t371 l371 goal solve372 solve375
theorem solve370 : AffineWireTree.Solves t370 goal := AffineWireTree.combine t370 l370 goal solve371 solve378
theorem solve369 : AffineWireTree.Solves t369 goal := AffineWireTree.combine t369 l369 goal solve370 solve383
theorem solve368 : AffineWireTree.Solves t368 goal := N368.conclusion
theorem solve367 : AffineWireTree.Solves t367 goal := AffineWireTree.combine t367 l367 goal solve368 solve369
theorem solve366 : AffineWireTree.Solves t366 goal := N366.conclusion
theorem solve365 : AffineWireTree.Solves t365 goal := N365.conclusion
theorem solve364 : AffineWireTree.Solves t364 goal := N364.conclusion
theorem solve363 : AffineWireTree.Solves t363 goal := N363.conclusion
theorem solve362 : AffineWireTree.Solves t362 goal := AffineWireTree.combine t362 l362 goal solve363 solve364
theorem solve361 : AffineWireTree.Solves t361 goal := AffineWireTree.combine t361 l361 goal solve362 solve365
theorem solve360 : AffineWireTree.Solves t360 goal := AffineWireTree.combine t360 l360 goal solve361 solve366
theorem solve359 : AffineWireTree.Solves t359 goal := AffineWireTree.combine t359 l359 goal solve360 solve367
theorem solve358 : AffineWireTree.Solves t358 goal := N358.conclusion
theorem solve357 : AffineWireTree.Solves t357 goal := N357.conclusion
theorem solve356 : AffineWireTree.Solves t356 goal := AffineWireTree.combine t356 l356 goal solve357 solve358
theorem solve355 : AffineWireTree.Solves t355 goal := AffineWireTree.combine t355 l355 goal solve356 solve359
theorem solve354 : AffineWireTree.Solves t354 goal := AffineWireTree.combine t354 l354 goal solve355 solve384
theorem solve353 : AffineWireTree.Solves t353 goal := AffineWireTree.combine t353 l353 goal solve354 solve435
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
    have v352 : Valid t352 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 5548 (by decide))
    have e352 : evalLinear l352 x = signedMass w 2897 := eval_mask w 2897 l352 (by decide +kernel)
    have v353 : Valid t353 x := by
      refine push_valid 38 t352 ⟨l352, false⟩ x v352 ?_
      change 0 ≤ evalLinear l352 x
      rw [e352]
      exact hpos 2897 (by decide)
    exact solve353 x (fun j => hw.nonneg _) (weights_mass w hw) v353
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := W113Vega13.PhysicalCase.solution
