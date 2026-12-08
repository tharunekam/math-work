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
def t474 := AffineClosure.negative t352 l352
def l474 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t475 := AffineClosure.positive t474 l474
def l475 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t476 := AffineClosure.positive t475 l475
def l476 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t477 := AffineClosure.positive t476 l476
def l477 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t478 := AffineClosure.positive t477 l477
def l478 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t479 := AffineClosure.positive t478 l478
def t480 := AffineClosure.negative t478 l478
def t481 := AffineClosure.negative t477 l477
def t482 := AffineClosure.negative t476 l476
def t483 := AffineClosure.negative t475 l475
def l483 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t484 := AffineClosure.positive t483 l483
def l484 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t485 := AffineClosure.positive t484 l484
def t486 := AffineClosure.negative t484 l484
def l486 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,1,-1,-1,-1,1]
def t487 := AffineClosure.positive t486 l486
def t488 := AffineClosure.negative t486 l486
def t489 := AffineClosure.negative t483 l483
def t490 := AffineClosure.negative t474 l474
def l490 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t491 := AffineClosure.positive t490 l490
def l491 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t492 := AffineClosure.positive t491 l491
def l492 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t493 := AffineClosure.positive t492 l492
def l493 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t494 := AffineClosure.positive t493 l493
def l494 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t495 := AffineClosure.positive t494 l494
def l495 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t496 := AffineClosure.positive t495 l495
def t497 := AffineClosure.negative t495 l495
def l497 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t498 := AffineClosure.positive t497 l497
def t499 := AffineClosure.negative t497 l497
def l499 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t500 := AffineClosure.positive t499 l499
def t501 := AffineClosure.negative t499 l499
def t502 := AffineClosure.negative t494 l494
def t503 := AffineClosure.negative t493 l493
def l503 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t504 := AffineClosure.positive t503 l503
def t505 := AffineClosure.negative t503 l503
def t506 := AffineClosure.negative t492 l492
def l506 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t507 := AffineClosure.positive t506 l506
def l507 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t508 := AffineClosure.positive t507 l507
def l508 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t509 := AffineClosure.positive t508 l508
def t510 := AffineClosure.negative t508 l508
def t511 := AffineClosure.negative t507 l507
def l511 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t512 := AffineClosure.positive t511 l511
def t513 := AffineClosure.negative t511 l511
def l513 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t514 := AffineClosure.positive t513 l513
def t515 := AffineClosure.negative t513 l513
def l515 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t516 := AffineClosure.positive t515 l515
def t517 := AffineClosure.negative t515 l515
def t518 := AffineClosure.negative t506 l506
def t519 := AffineClosure.negative t491 l491
def l519 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t520 := AffineClosure.positive t519 l519
def t521 := AffineClosure.negative t519 l519
def l521 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t522 := AffineClosure.positive t521 l521
def t523 := AffineClosure.negative t521 l521
def t524 := AffineClosure.negative t490 l490
def l524 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t525 := AffineClosure.positive t524 l524
def l525 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t526 := AffineClosure.positive t525 l525
def l526 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t527 := AffineClosure.positive t526 l526
def t528 := AffineClosure.negative t526 l526
def t529 := AffineClosure.negative t525 l525
def l529 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t530 := AffineClosure.positive t529 l529
def t531 := AffineClosure.negative t529 l529
def l531 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t532 := AffineClosure.positive t531 l531
def l532 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,1,-1]
def t533 := AffineClosure.positive t532 l532
def t534 := AffineClosure.negative t532 l532
def t535 := AffineClosure.negative t531 l531
def t536 := AffineClosure.negative t524 l524
def l536 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t537 := AffineClosure.positive t536 l536
def l537 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t538 := AffineClosure.positive t537 l537
def l538 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t539 := AffineClosure.positive t538 l538
def t540 := AffineClosure.negative t538 l538
def t541 := AffineClosure.negative t537 l537
def l541 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t542 := AffineClosure.positive t541 l541
def t543 := AffineClosure.negative t541 l541
def l543 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t544 := AffineClosure.positive t543 l543
def t545 := AffineClosure.negative t543 l543
def t546 := AffineClosure.negative t536 l536
def l546 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t547 := AffineClosure.positive t546 l546
def t548 := AffineClosure.negative t546 l546
end W113Vega13.C12

namespace W113Vega13.C12.N479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa40e3b570a50227e4084,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x2f24cfaf1f89ac778bb6,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0xe5013e28a0563f5d697e,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x519cf6c6d95bc2a5deb4,0x110210000110,[.raw 2 0x35f7fd7 8 0x130020128020c04]⟩,⟨2,0x96459499c8a5737d4f6,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0xb54e6597785070f8130,0x101001010021,[.raw 2 0x377ddfd 28 0x12d0201962e012c012901fa24142114170a15461414100a0f02de15]⟩,⟨2,0xb04c40f849be8de0972,0x1010110101120,[.raw 2 0x1dd775f 28 0x1962e012c012901fa24142114170a15461414100a0f02de15012d02]⟩,⟨2,0x266476d13c3c5646ab9e,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1300223020c06012802]⟩,⟨2,0x10bdde265635b58ea274,0x110001000211,[.raw 2 0x35fdff5 24 0x13302012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x6b17fdc783a9157a640,0x110001001211,[.raw 2 0x35fdf75 21 0x133020304032c032b022a02290226192532187d0f]⟩,⟨2,0x3998094c7f02ef7b10e,0x1010010101120,[.raw 2 0x1df775f 23 0x12e0219301e2d012c021f0c1d02180a1702130a123c13]⟩,⟨2,0xaa5cc7ba4e8b651d038,0x1101111002,[.raw 2 0x3f5d57f 8 0x12802012f020c04]⟩,⟨2,0x134c2994025ff861db32,0x1201111001,[.raw 2 0x3f7d57d 8 0x128020130020c04]⟩,⟨2,0x32ac8d7d8692841e54b0,0x1010110121100,[.raw 2 0x1dd775f 30 0x1962e012c0c2b01290c2601fa24142114170a1546141e0f02de17012d02]⟩,⟨2,0xbc54ddd69a53802e138,0x1110111200,[.raw 2 0x3f5757f 27 0x19323230192d012b3228012632230a1e2818320364150133020c04]⟩,⟨2,0x206525a74e41dde6888,0x1001110110200,[.raw 2 0x1f575ff 21 0x32c032b022a02290226192532187d0f0133020304]⟩,⟨2,0x12aa0b679496334d6c04,0x100101010021,[.raw 2 0x37dddfd 10 0x12d022404012e020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t479.length) := [(0x1085851af7169a2b51424,3,32),(0x205d9dfd87e0f74805e8,3,41),(0x1b9778d7220ca78d22c2,3,44),(0x5b8580af5b75c9900ba4,6,38),(0x13448753102f8f8bafa,11,44),(0x298a77f11e2084b195e34,12,24),(0x85a46c59451e328877fc,12,43),(0xe6239189a1b653530928,12,44),(0x1b965850c8b40a33f66c,13,14),(0x123d5fdf2f1803e7aff8,13,23),(0x3f39139f60856051e84,13,43),(0xdae7fef1a2420ee8aeda,13,45),(0x79aaa95b31b1a68fcb2e,13,50),(0x1e4f6f1b1f51a4e6f782,13,51),(0x1536796267ba4036cc64,14,29),(0x1551af05f827f202ed5a,14,43),(0x7da892192b58b4c6c50,16,16),(0x1889b31a79a3ec61b27c,16,34),(0xa6136dc709f49b074846,16,51),(0xfea0958096ffd92ef24,18,18),(0x54779cc2f07c9bc20c48,18,29),(0xf9230f2cb97f63e2ee84,18,32),(0x86db4341f97d641c623c,18,34),(0x95810ec3e49ccf89924,18,43),(0x1e2c8fa46a008b87982,18,44),(0x3e4a24363115fc9856ea,18,46),(0x7589791d10e0b14cb386,20,50),(0x9f41599f777c6539476,21,45),(0xa84a6ccaa0f1ac478970,21,50),(0x40060d7b9a3bf1fa2da0,23,23),(0x8f0248662a321b5c000,23,29),(0xb969dbdab4351e61e950,23,37),(0xaafafceeaf4a5ed45a,23,38),(0x95b88afc2e6bbba7f96,24,44),(0x8672de7e0a76ad3bc7be,24,46),(0x25f11f04dc3e72ff38be,24,49),(0x5564199fb7b721180558,24,51),(0x6ea75f609536f8f70644,25,45),(0x10838e0a6ceec5e309b1a,26,46),(0x538d8cd5a4c411c15e90,26,51),(0xc7df339ba3210df53f0,28,28),(0x39af3b969cf14dfcfb34,28,37),(0x3c923d52c7d446c3ef10,29,31),(0xe6cfe40d03b2de321a8,29,38),(0x3cd0af974454f6159652,29,45),(0x2ba96ebb9781f574b720,29,50),(0x4a7ced411bc3835d8ede,30,37),(0x17a54fa77e18747244cce,30,51),(0x25e9c11b04618885cef4,31,31),(0x18f1d20cb7ed2f90f64ca,31,46),(0x1117f57c29c3efdff7e48,31,50),(0x1dee6ed9b47060239c93a,32,45),(0x1f946cf4870e51a740e5e,32,47),(0x1619ee0139bfd6bf86b06,32,48),(0x26c64a26e9a310e5a7b8,36,38),(0x6b45eb802d819828f37,37,41),(0x26fd6a6681f0c7a5ef7c,37,44),(0x2b3dbc06dc2210e157a,38,38),(0x2d5b25a1feb061c7980,38,43),(0x17f5c5297af113c60a1,38,44),(0x46014bf74532282748bb,38,46),(0x27bec69dc1cc9a7d5627,38,50),(0x2b09627db6d946dbef3,41,45),(0xb74f041bf7ae6aedb61,41,50),(0x3ca7421c21fdb7afc1c,41,51),(0x1720606d17ac60928ed8,42,46),(0x1150803af256b7381b35,42,48),(0x15ca4444d40866bbe84,43,43),(0x24d664e6ee7626ffc5e5,43,45),(0x65220d0ddacb5e686c7,43,47),(0x138ceda831937f0392f4,43,48),(0x3e223146f0e7265662d4,44,45),(0x3683eaa8f266ca6a8378,44,47),(0x11aaf322a9774c72ad2d,44,48),(0x11fc77f9aaa840d9bcf92,46,47)]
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
theorem conclusion : AffineWireTree.Solves t479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N479

namespace W113Vega13.C12.N480
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t480.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xda91db53043aea338,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x1d1db2b4e439843b58,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x11789cd7b50e4eed02,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x31c31dd9c39e7d2f0,0x110210000110,[.raw 2 0x35f7fd7 8 0x130020128020c04]⟩,⟨2,0x4ca0b54a258ada042,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04012f02]⟩,⟨2,0x1fe8b5c0ce858ae8a,0x1001201111001,[.raw 2 0x1f7d57d 8 0x128020c04013002]⟩,⟨2,0xd3dd2834ffdde9926,0x1010010101120,[.raw 2 0x1df775f 23 0x12e0219301e2d012c021f0c1d02180a1702130a123c13]⟩,⟨2,0x5ea01c4d3d89df8f2,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t480.length) := [(0x1815c2d45f112df98,3,10),(0xbbc12d53b5948e7f4,3,21),(0x218a218500f11a2b94,3,29),(0x7c09206fbe83cf4a84,3,32),(0xee626e6473549c22,3,43),(0x107f9a31363ffcc26,3,44),(0x38b47fcab01406a26a,3,46),(0x23a47d4d5f14a96e00,3,49),(0x7f4e680525660a6e98,6,13),(0x4f5b891d3e9c6861a0,6,23),(0x26c3a854ed7facea0,6,25),(0x3a64e69ced6de4bba,6,38),(0x7d8762648e6fd1d2a,6,44),(0x1317b5e816d242a21e,6,48),(0x96a423d094efb4d13e,6,51),(0x1c063f70a52b7373bc,10,24),(0x5115f5483da56ce3a0,10,31),(0xb6bde007606f48a9a,10,38),(0x1241c2fc68f7a48f6c,12,17),(0x6cb6152b622e630f8,12,18),(0x99d913995734dd6d68,12,24),(0x15a100ace4fda5b32e,12,43),(0x1b4a178d6df9e63d06,12,44),(0x9a9d89d1d8ab831892,12,45),(0xb3c6ac6fa98395eb6,12,47),(0x230bff261f300200,13,43),(0x329325503445a1a0cc,13,50),(0x1397f43357a980772,14,43),(0x299b02fad43c990c,14,44),(0x12876dd756549d3c6,14,45),(0xbaa9fc776982ec616,14,47),(0x169cda670bc8d618c,18,18),(0x66eefc1356899dcd4,18,29),(0x150746cbbab001268,18,32),(0x32f21bcebeb1eba6c,18,34),(0x12dbf32d9eb01c91bc,18,35),(0x2bfd463c56c5f96b6e,18,46),(0xecbabf0e1e23131e4,21,48),(0x2d557573bc479885e0,22,46),(0x1f3dac3b6abe24d4d0,23,36),(0x30aac76e7162db420c,23,46),(0x2f8511f32e3f9a7c4e,23,50),(0x1e2ca3cac3292220a4,24,46),(0x6177a37fa6815e14,25,38),(0x59ad97cedd57d7d8c,29,29),(0xf0e982276aa589f0,29,38),(0xf9355c76a2f911474,29,40),(0xf93b7241d08bb8b38,29,45),(0xf6f0a8739931ead34,31,36),(0xff3b992f12ea40f8c,31,46),(0x427bc5a5abc024870,31,50),(0x2f67fedb0b1ce2d180,32,35),(0x29869de440abd9b868,32,45),(0x68b14ace98198a86c8,32,47),(0x28f75deb9e5d52aade,32,48),(0x3aac5e2a28be6c87c4,35,35),(0x403a93c686bf4c794c,36,36),(0x133e1b4d698d3e57a,37,38),(0x30a0fc3e1c571c9c63,37,40),(0x458d818f910beec20,37,44),(0xf4032cdb6294d790,37,50),(0x2e0fa17e163faf37,38,38),(0x338c54319ab015e5,38,43),(0x846fb7eb6e3fc0e8,38,44),(0x7b6b8c6e7b9a335d4,40,46),(0x37b0abbcf0b2dfae87,40,48),(0x1ff4175b862167301c,40,51),(0x10a54650a2495c02,43,43),(0x8443aee4c5631eb43,43,45),(0xbe103d6e68dee940,43,47),(0x8adbf3068d5bbd08,43,48),(0x472e2af9977b6fbe2,43,51),(0x2c83861e714f5120,44,44),(0x6a04c5e61938cc058,44,45),(0x42317620dc9f261e8,44,46),(0xb0276105cceead68e,44,47),(0x46ef6a122fc3bb314,44,48),(0x5deb247496cf3814f7,45,49),(0x3ed5fffaa34a1a769f,46,50),(0x7a4e4fdc35f4d31921,47,49),(0x5cddc4b0b30b61e4e1,48,49),(0x1f788d904e7f8a6c53,49,51),(0x12e3691f35269c3a90,50,50)]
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
theorem conclusion : AffineWireTree.Solves t480 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N480

namespace W113Vega13.C12.N481
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t481.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x46706831ca4449661e,0x110010000112,[.raw 2 0x35f7fd7 10 0x12f0201320131012806]⟩,⟨2,0xa23e8179dcd29301670,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1320131012f06012802]⟩,⟨2,0x905a01dadaae16bb66e,0x210010000111,[.raw 2 0x3df7fd5 8 0x12f020132020904]⟩,⟨2,0x3e7a4f57736b68f6116,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13201310130022308012802]⟩,⟨2,0x76f2afdd06fc8252310,0x1101001010021,[.raw 2 0x177ddfd 10 0x1320131012d06012702]⟩,⟨2,0x153ed559328c118d5c0,0x1001101111200,[.raw 2 0x1f5d57f 15 0x19321931012c19280126190b012f02]⟩,⟨2,0x117eb32b78f867f2ff2,0x101101010021,[.raw 2 0x375ddfd 23 0x19301e2d012c021f0c1d02180a1702130a123c13012e02]⟩,⟨2,0x3bbd54cc597f9c3db0a,0x100101111200,[.raw 2 0x37dd57f 15 0x1932192f012c19280126190b013102]⟩,⟨2,0x1220a61d75dc7c0e3c,0x1011010000211,[.raw 2 0x1d77ff5 15 0x131021932192f012c19280126190b]⟩,⟨2,0x1c591bf384ba0348d02,0x1011010000112,[.raw 2 0x1d77fd7 10 0x131020132012f012806]⟩,⟨2,0x290bfaac6fac7d21780,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13102013202]⟩,⟨2,0x1976a59d6a0ef23f154,0x110210000110,[.raw 2 0x35f7fd7 10 0x1300201320131012806]⟩,⟨2,0x4147273e64a8c18ed5c,0x101001010021,[.raw 2 0x377ddfd 28 0x12d0201962e012c012901fa24142114170a15461414100a0f02de15]⟩,⟨2,0x2165d13abbc2f14a940,0x1010010101120,[.raw 2 0x1df775f 23 0x12e0219301e2d012c021f0c1d02180a1702130a123c13]⟩,⟨2,0x61d29bf2bb856685f10,0x1000110121100,[.raw 2 0x1fd775f 29 0x6432642f642e052c042b042601c824501832170a0f02c515012d020a04]⟩,⟨2,0x6ef99618f5ca76ae6c,0x10110101120,[.raw 2 0x3dd775f 10 0x1270201320131012d06]⟩,⟨2,0x19197af49de06fbac7c,0x1011010101120,[.raw 2 0x1d7775f 10 0x12e020904012d022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t481.length) := [(0x1046d1a2409d6f8772c,3,13),(0x2ea799adc1a6b54930,3,18),(0xd4528585c1334dae154,3,21),(0x32deb0a177fff90d2d0,3,28),(0x1591fd7483672ac56ccc,3,32),(0x102566fbf6b8daefe9f4,3,33),(0x154fcbe9faecadea560,3,41),(0x75cce59c020093d8ae,3,43),(0x488a95f418a11f08814,6,23),(0x2fbc79aa421e52b39440,6,25),(0x582994c08dcf9402ad0,6,31),(0x71ae4e1736c00211232,6,38),(0x1725694d3b5149ee660,13,31),(0xaadfe0c15a03940680,13,43),(0x1521ffb89c7ea4f1aa,13,44),(0x7b6071313e939f94a8,14,43),(0x20c8ff6d8f4ad1383e,14,44),(0x41a9e8d907f37197ada,14,45),(0x114006fdc6a656d664f6,14,48),(0x8b0f25f4f03ff8710ce,17,46),(0x19990b1dd4b246e2d436,17,50),(0xecba66f8570e5bbac8,18,29),(0xe7cbd73619a77dfe830,18,46),(0x4dcd507b860e9aee92e,18,50),(0x5e5ada71b39f0203174,21,39),(0xa1bbb84909ba79c8a90,21,48),(0xb1c87d3f8120cf8bf8,22,40),(0xab1b7231250adf6a49a,22,46),(0x40e022f9aa8516e3908,23,23),(0xa10fac51458b3e7356,23,43),(0xa5b1da80a3c12e02d8c,23,49),(0xee6e96a7b7504e28838,24,36),(0x6a8fbf648fbe72e964,24,43),(0xcf9a098554dd160b68,24,44),(0x127f2566577a11c20682,24,49),(0x64b36408e844ba82764,25,49),(0x11523cadb974d536b068,26,46),(0xa5053ad3ded0e21b33c,27,36),(0x5508d6d6a4001f5c84a,27,46),(0xddf32c31eb94ed5cd8,28,28),(0x74e5e228adcc6752840,28,29),(0x14ed427896a504b68c6,28,46),(0xf7eff522d71d6d65d76,28,50),(0x17f7438fc23c31403e06,29,45),(0x62fd0f06cd0a5f4a3d8,29,47),(0x338c58091f81d595596,30,46),(0x216b9c2ed3c7485e2a0,31,31),(0x109bc9191677941ac8c6,31,46),(0x116283c8b750beedd2d6,31,48),(0x12e8729197cf3eae93fa,32,45),(0xc2c45722f6b212bfa6a,32,47),(0x1a5b794052beb45f700e,32,48),(0xf6722088727aba26d40,37,40),(0xa22c5e6f3eae41cea2,37,43),(0xceab8c9922d7bf3219,37,44),(0x1a1fbe32e1757e6eca,38,38),(0x1f1e69d07f25604f79,38,43),(0x241640ebf6e80722b1,38,44),(0x1b952360a33bf98e154,38,46),(0x2474ac51349c51191f,38,48),(0x3f9e1a5723a524102c,40,41),(0xeb10d5224dcc8ef171,42,46),(0x12c57297be0dc3ec989,42,48),(0x2046926b49ce1eae4a3,43,45),(0x30c799849e4217fe6a1,43,47),(0xaaa247fefdcedf93e0,43,48),(0x4419ca1ebc77e58ccac,43,50),(0x3744cfa9554db55480b,44,45),(0x123fd0e506e53948b16,44,47),(0x1de669fbd4b43819d36,44,48),(0x63ad53c0b2687edfba1,44,49),(0x91c2d05c6990cbc04f3,44,50),(0x466c632b030b964532ed,45,49),(0x2aceca39214bfde3568b,45,50),(0x4f810e949d1b25b5057b,46,47)]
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
theorem conclusion : AffineWireTree.Solves t481 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N481

namespace W113Vega13.C12.N482
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t482.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xae3ad05c778a234a98,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x5cb3a43be1d1bf3648,0x210010000111,[.raw 2 0x3df7fd5 10 0x12f020131020c020906]⟩,⟨2,0x1a3b1b4cf77cacefc8,0x1210010000111,[.raw 2 0x1df7fd5 10 0x12f020c040131020904]⟩,⟨2,0x2ffb068cf39659e938,0x101101210001,[.raw 2 0x375ddfd 13 0x1931012b012a32091909012e02]⟩,⟨2,0x3862ef1b2fc3ed6af0,0x200101111000,[.raw 2 0x3fdd57f 10 0x13102012f020c020906]⟩,⟨2,0x4e4fd88d98e2de8dc8,0x100101210001,[.raw 2 0x37dddfd 13 0x1931012b012a1907012e020904]⟩,⟨2,0x5a3d6679946e4a68,0x1200101111000,[.raw 2 0x1fdd57f 10 0x131020c04012f020904]⟩,⟨2,0x9a715336dc5c675790,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x301857fc47c59cd2c8,0x1101111200,[.raw 2 0x3f5d57f 13 0x12c192801261907012f020c04]⟩,⟨2,0x1b2d2c349f58ddc48,0x211010000111,[.raw 2 0x3d77fd5 10 0x12f0209040131020c04]⟩,⟨2,0x80eca33d4482a2d9c8,0x1011010200111,[.raw 2 0x1d77fd5 19 0x32c032b022a02290226192532167d0f013102]⟩,⟨2,0x21dae9bd17c15b6e50,0x1211010000111,[.raw 2 0x1d77fd5 10 0x12f020c020906013102]⟩,⟨2,0x2ea64cc0329f45da68,0x110210000110,[.raw 2 0x35f7fd7 8 0x130020128020c04]⟩,⟨2,0x5a57c2f44e43a66ee0,0x100101010021,[.raw 2 0x37dddfd 10 0x12d022404012e020904]⟩,⟨2,0x2ac2f6a81a6015de50,0x101001010021,[.raw 2 0x377ddfd 28 0x12d0201962e012c012901fa24142114170a15461414100a0f02de15]⟩,⟨2,0x599782ceecd0b43480,0x1000110121100,[.raw 2 0x1fd775f 27 0x6431642e012c042b01c82450180a170a0f280e01e113012d020a04]⟩,⟨2,0x4a69c25ef1dae6f4a0,0x1010110121100,[.raw 2 0x1dd775f 30 0x1962e012c0c2b01290c2601fa24142114170a1546141e0f02de17012d02]⟩,⟨2,0x315a8e04bd22e7a10,0x1101111002,[.raw 2 0x3f5d57f 8 0x12802012f020c04]⟩,⟨2,0x3982e43b4e2a12ab48,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04012f02]⟩,⟨2,0x43ece2666d0ce7e710,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t482.length) := [(0xbf1720e6ad09eee50,3,18),(0x50dbd81a15dd777d80,3,28),(0xfcb4baababda674500,3,29),(0x16d906353b455617aa0,3,32),(0xb492a77340c4c3890,3,41),(0x128407378398a933d70,6,13),(0x176040857c41e361a10,6,27),(0x22e2354dbeb9f1dd30,6,31),(0x74056118cf80ce2118,6,38),(0x254face4ce0440b90,10,22),(0x50b5d080a12c87deb0,10,28),(0xd6c8d166638163d0f0,10,31),(0x3419408f7a448e7c550,12,18),(0x18760b28e2461784010,12,24),(0x2e045f4e75b1598790,12,43),(0x16455247810f6cdf268,12,44),(0xfc71eb9d5b96611e00,12,45),(0xb74c5077e62309dc80,13,14),(0x2024c17ebf2e895d4c,13,43),(0x3fc5d93b80e377a0,14,29),(0x238bd7a50795c8dac0,14,31),(0x1d3568bccf1f2ddae6,14,43),(0xa485ba166992d2e28,14,44),(0x90fc3fad901821a570,14,48),(0x103593335988f3dcc8,15,43),(0xfc8df2b021ffcf202,17,43),(0x291bdd949d3fccfae0,17,49),(0x5459d64c7198ba40c,18,43),(0x335bc59916d1e9e9830,18,49),(0x3588ff555dbe9f0fb8,20,40),(0x65e4ee712be649b490,21,23),(0x13ce6834326eb5e7430,21,48),(0xde2d5ac88d3fa5220,22,29),(0x8a12fd2db6d072110,22,40),(0x31023a3049d633dc230,22,46),(0x3c723559f834dcb8f0,23,23),(0xf5150734c91794260,23,38),(0x4f162ff04f5065f52,23,43),(0x186485811f84e4aadf0,24,36),(0x475bb89d14d443788,24,44),(0x23e8a4156eaa785fee0,24,46),(0x978661b4b3838e8058,25,40),(0xed08652ab13f4b8e,25,43),(0x7a11bee938a1b20a8,25,44),(0x1896f1319f693ae43a8,27,46),(0x6698735d5aca0a1d20,29,29),(0x23951b30f1a4f9f8f18,29,40),(0x169254ee6818987120,31,31),(0x1a6dce4c7caffe4b7d0,31,36),(0x9b1499caa7c104e66,31,43),(0x15984bbc150bb9ce998,31,46),(0xe9cb2ced6185151768,31,48),(0x4f4185e3f806099a90,32,47),(0x28cb87e67fdb0b00910,32,48),(0x1df2ab3f0180da42b88,32,49),(0x38fae97b85e1878778,36,38),(0x13b2c2dfe34f465910,36,44),(0x435277de46ce2961740,36,47),(0x130918b6d5eb3a2bc0,37,44),(0x2410f97061b030088,38,38),(0x3b1216e497288275c,38,44),(0x7fefafcd2df2ba038,38,46),(0x233a3d44493d297c4,42,48),(0x1a79ae0af48b8117f4,42,49),(0xdec6213d387c2312,43,43),(0x1f3e4f40c8167631,43,44),(0x18f8237edd462e6310,43,46),(0x343ffec5f59476e545,43,49),(0xeb7e20d4d4218d68,44,44),(0x2e1489a9072b836b3c,44,45),(0x22719654c0b5d7bf28,44,48),(0x4019f8c05b1dbe21d0,44,49)]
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
theorem conclusion : AffineWireTree.Solves t482 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N482

namespace W113Vega13.C12.N485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xc99a5c40f4ef24564,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x3b80ec9687f7e26bc,0x110010000211,[.raw 2 0x35f7ff5 25 0x12f0219314b30042c1928042664240a1d0a170a1414117d15]⟩,⟨2,0x9bed05d0a0a806704,0x110010000112,[.raw 2 0x35f7fd7 23 0x12f0205310f3005281424021d02170214021202111913]⟩,⟨2,0x1011ec8ed4f6fbee48,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x37fa2cfe27159556c,0x1010110101120,[.raw 2 0x1dd775f 28 0x1962e012c012901fa24142114170a15461414100a0f02de15012d02]⟩,⟨2,0x12e67240e9d886a24,0x1010010101120,[.raw 2 0x1df775f 23 0x12e0219324b2d012c012a3224141d0a180a170a126413]⟩,⟨2,0xbf1875ac349dd284,0x101001010021,[.raw 2 0x377ddfd 28 0x12d0201962e012c012901fa24142114170a15461414100a0f02de15]⟩,⟨2,0x999aedaa45d6e0b8,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0x6fb44472d01f97ed0,0x1010110121100,[.raw 2 0x1dd775f 30 0x1962e012c0c2b01290c2601fa24142114170a1546141e0f02de17012d02]⟩,⟨2,0x663ce8468dbe7544,0x1101111002,[.raw 2 0x3f5d57f 8 0x12802012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t485.length) := [(0xe53721d93c583cb98,3,28),(0xeeacbd6a73ba488e,3,43),(0x19f0e250403e5f5760,6,25),(0xe2d5f3830bf23d7d8,6,37),(0x8139becc18813b080,6,38),(0x96e3e0e5aa79a86b54,7,49),(0x532fe0ad889198730,10,38),(0x64ee68ab17d3bad7c,12,43),(0xb61740f48f01fc9ac,12,44),(0xb75242bc00ee7581c,12,45),(0x1b33e7dfa20bd9058,13,40),(0x10429884b651e372,13,43),(0x62c46e322cc1c0b60,14,39),(0x1b629c074a0a8308e,14,43),(0x171d3def29daa94bc8,14,45),(0x1600173210cb07680,16,44),(0x6be9e4ecc1df6476c,16,47),(0xd41c4ff092812f518,16,48),(0xd99e0bf8566f7228,17,46),(0xa6da7f008cb1ec498,18,32),(0x18279ee8f92d47b1f0,18,34),(0x9b4534e2738d59d00,18,35),(0x3907a6291192ec870,18,36),(0x2a3ca597282edeb6c,22,46),(0xf4888a6fd89b52e4,22,50),(0x67407a1cf91761f4,23,43),(0x1ab17ef6fd43a4bf64,23,48),(0x28308ee89b8a18a2e0,24,36),(0x3013eb25167b12ae04,24,46),(0xaae658fcd6aaaa448,25,48),(0x1c3d6e95bff42c08,28,48),(0x127a87e1e518fa458,29,31),(0x1b239b2c43f164ef70,29,40),(0xa04ceba907fab1b00,29,45),(0x158f3634a6182d8aac,29,50),(0x1064b4911c9f8b9b8,30,47),(0x3e7270372fe927cd8,31,31),(0x90f2da0a927e8e250,31,37),(0x2084399b007fb707fc,31,39),(0x1d68df7ca1e883d418,31,46),(0x88c891fbfd4467e0,31,47),(0x55e0f4526479e4b50,32,35),(0xffa277baa2dd488f0,32,45),(0x3549645c10f9ed6b58,32,47),(0x1b2163128507e3cb30,32,50),(0x5401ddd3c068f6a9c,33,50),(0x71255ad8691381baa0,34,36),(0x11004267636ae78dc,34,44),(0x4e02ab6a1f8edf0c,35,44),(0x2bd759a4c16f81c2d4,36,45),(0x2fbc3ca39333a61660,36,47),(0x31c0c8d90476b6eb80,36,50),(0x605639bb2cfaa58372,37,39),(0xde6f0264aa1207cd0,37,40),(0x787619387d26dd4d,37,43),(0x16150f51d1b8da56e,37,44),(0x29d8c2b53a148400,38,38),(0x2882f8de6a2e36a7,38,43),(0x3b64eb3ae670cb68,38,44),(0xb45fd466ae2100e0,38,46),(0x1fcca915d58242678,38,49),(0x1caa1134b32f06d404,39,49),(0x413ec9d8d25b738ca0,40,46),(0x316e9b9007d241230,41,48),(0x159052ee6932abc84,42,47),(0x98482d51d5e879a4,42,50),(0x1a7688fc2f4b8b96,43,43),(0x3a804af1accd99414,43,45),(0xf859b65735617a52,43,50),(0xe21f5531595069e,44,44),(0x433d705fc493b6910,44,45),(0x2294b6bab97f0b534,44,46),(0x28929a49ee1e66c50,44,47),(0x18aaea95defc788d9e,45,48),(0x67b5d9a158c7d08712,46,47),(0x5567627424a25c28e4,46,48),(0xdac4837187015476e,47,47),(0x7b413db3cad88b3ba6,48,50),(0x362155834dfa6badfa,49,49),(0x3213995edf149bf006,49,50)]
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
theorem conclusion : AffineWireTree.Solves t485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N485

namespace W113Vega13.C12.N487
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t487.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x8420e25975c896e4ac4,0x110010000211,[.raw 2 0x35f7ff5 28 0x12f027d3319327d30062c052b06260a21321d0a173c143c1102ac17]⟩,⟨2,0x201ef3f4c5e97bb4cce,0x110010000112,[.raw 2 0x35f7fd7 23 0x12f02193305321930012b02210a1d02170c140c123c13]⟩,⟨2,0x6db22ccaa00576aec80,0x110010001112,[.raw 2 0x35f7f57 25 0x12f02030419334b32012b012a3224141d0a180a140a126413]⟩,⟨2,0x1ca32f3e85035706b9b0,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x4d53b2ab9fb2ae7b5fc,0x1010010101120,[.raw 2 0x1df775f 19 0x12e020a2d0a24011d011b0118011401120a0f]⟩,⟨2,0x5164d745b6fc33b2570,0x110010001211,[.raw 2 0x35f7f75 29 0x12f02030419334b32032c012b012a03263224141d0a180a140a116417]⟩,⟨2,0x2441dd77e0eea23dcf52,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x7586eb20568690f7ff6,0x111001020011,[.raw 2 0x357dff5 27 0x12d020a0414330f2e0f2d012b1e24022010180410040f020d3715]⟩,⟨2,0x250f4636d58c98cf99b8,0x1000110121100,[.raw 2 0x1fd775f 27 0x14330f2e0f2d012b1e24022010180410040f020d3715012d020a04]⟩,⟨2,0x933e33b3f19a940e5e,0x110110200110,[.raw 2 0x35d7fd7 21 0x192f192d012c192701261925322432223211013002]⟩,⟨2,0x13a6df566fd8b35cdf8c,0x1101001210001,[.raw 2 0x177ddfd 8 0x132020b04012702]⟩,⟨2,0x41a826230212d4882e,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0x2e2b79fc030df44fbe4,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x13202052f052d0527021e021c021804100f0f]⟩,⟨2,0x2548b82322420f9d992,0x100101010021,[.raw 2 0x37dddfd 10 0x12d022404012e020904]⟩,⟨2,0x28683b4bbd735742546,0x1101111002,[.raw 2 0x3f5d57f 8 0x12802012f020c04]⟩,⟨2,0x7f5ff246fec6de7850c,0x100101111200,[.raw 2 0x37dd57f 39 0x2de3301af2f048d2d042c012b01962401962201fa200a1e6e185012281001960305d51b013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t487.length) := [(0x10bb240fb6da703fccc0,3,22),(0x1d4127ace2ac636fa32c,3,28),(0x18b5f4cdd673c47a3b0,3,32),(0x31861d5101e70b4bedac,3,33),(0x8dc72f13c8382be6758,3,38),(0x328e61d059790c01d66,3,43),(0x3a0b9c64f71792f39e1c,11,32),(0x9219b44dd09e9d7d090,11,43),(0x7e96ae5290a62feda0e,11,44),(0x6988c09242cc59347120,12,24),(0x1d0c52211405541e445c,12,43),(0x17e2a9d66a0c466a4c3a,12,44),(0x380b188355afd13d2d8,13,24),(0x56783bec1384cf2c217c,13,48),(0x1623fe2f6d01819c0c78,13,50),(0x3b6aff9205a224a09b88,14,47),(0x19c3da61b2cc9f7ababa,15,47),(0x125ded89ce8b07237790,16,18),(0xe528a78f3d317bce41c,16,32),(0x17e337a65cb4e0f3fb4,16,44),(0x307f18fa353d9d0252ec,16,47),(0x3b7ff1fbfbb548b3324a,16,48),(0xf982103817a03d19816,16,50),(0x1329fa511e571f33909c,18,32),(0x2eb06dea9663c4dd0ea,18,43),(0xc681a2fc2af54f5c7a4,18,46),(0x1129b57abcc3a9edeba0,19,45),(0x15f70a51f110c48e8620,20,20),(0x9a1f92577e9a57a0e2e,20,49),(0x15f0267e6b7130c33f4a,22,46),(0x668bdce6370736ad668,23,23),(0x43c501d5e908865ac730,23,48),(0x316bb9eeb47e5879f06,24,43),(0x1bf29903698a907fa6a,24,44),(0x1d010850cba586bca4a8,24,46),(0x29e16c4bacfc6f6d0a34,24,49),(0x65a0cb033e66cdb67f14,24,51),(0x6a8a0a6fd837bbd2cbe,25,49),(0xf00138c8eaf468ce0be,25,51),(0x213f5a6fae3d257d862a,27,46),(0x1e4f4540b2aa09d591d0,27,51),(0xe24c2bb7f6ef548df0c,28,29),(0x1502eb4a9a6fe797d4b8,28,36),(0x12d9a220bfc3600da1dc,29,29),(0x19ea1bf776947cf6b820,29,37),(0x15fa612882106cf221f8,29,45),(0x114c130eec109f1ac14a,30,51),(0x3ccd9262825ea6a8c10,31,51),(0x2c187ba5ad7ffaeb5b8,32,32),(0x10b666bfe58f1dc6e4c0,32,45),(0x399cc8cedc5b60d77f02,33,45),(0x2c5db041b1bcbd130e78,33,47),(0x8b2e758010d322ce4a4,36,38),(0x5e5064d52182ab268ee,36,44),(0x2e85d3d01c03c88fdf3c,37,39),(0x3ff962001e613874485e,37,40),(0x2b32c18c03feb304a5e,37,43),(0x24a91622f921cc66308,37,44),(0x663ffe3c6583efb4dc,38,38),(0x50481a1b125cc34d38,38,43),(0x391459d2cd4971d084,38,44),(0x7d3686431a051d086a1,38,45),(0x3a28aa3f6a8f4b03f20,38,46),(0x6c826bb9ae4960d5d29,38,51),(0xdea177891484b72e50,41,45),(0xf3a988ae816b24dd91,41,50),(0x197853cb70215c31c1,42,47),(0x638f5bda47de493ef56,43,45),(0x95ee5efea6a843fa6c1,43,47),(0x4f8cce9feb310c26ef3,44,45),(0x55be882f3087eae083c3,45,50),(0x4bffb3ef9cd5cdec74bf,45,51),(0x453557676e5b46f7a1b3,46,47),(0xc9a407d3f83eb67287d3,47,51),(0x118c93e329d60988886c,49,49)]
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
theorem conclusion : AffineWireTree.Solves t487 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N487

namespace W113Vega13.C12.N488
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t488.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x9a8e7ef0272889fc,0x110010000112,[.raw 2 0x35f7fd7 23 0x12f0205310f3005281424021d02170214021202111913]⟩,⟨2,0x8900184b6530238c,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x126ed0d219f35a88,0x110010001112,[.raw 2 0x35f7f57 21 0x12f0203040a320a24011d011b0118011401120a0f]⟩,⟨2,0x20ee17ac38e9903e,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x132020533052f0527041e0218021202100f0f]⟩,⟨2,0x29d9847f8839ddf4,0x1001001211001,[.raw 2 0x1f7dd7d 21 0x13002192f192d012c192701261925322432223211]⟩,⟨2,0x249425c56de56c06,0x110010001211,[.raw 2 0x35f7f75 25 0x12f0203046432032c032664240a1d0a1b0a180a140a116413]⟩,⟨2,0x13b1e36301ce86156,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xe063c1636e52760,0x101001010021,[.raw 2 0x377ddfd 28 0x12d0201962e012c012901fa24142114170a15461414100a0f02de15]⟩,⟨2,0x1fd0b694e9352c92,0x1010110101120,[.raw 2 0x1dd775f 28 0x1962e012c012901fa24142114170a15461414100a0f02de15012d02]⟩,⟨2,0x3ee0b1e94899d9f2,0x1010110121100,[.raw 2 0x1dd775f 30 0x1962e012c0c2b01290c2601fa24142114170a1546141e0f02de17012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t488.length) := [(0x103d398a88a62c1ec,3,20),(0x322f90288ef7b48c,3,22),(0x53a54a4a72c05c9c,3,28),(0x1d73ad7b97495bdc0,3,32),(0x5043506fc003e9fe,3,43),(0xe3a770d16dfb2f58,6,23),(0xd5ab6ac87446bb34,6,31),(0xa244a855a31e8e5c,7,31),(0x3ab8ee0a8ab7a7764,7,48),(0x3c94d35dcfb196716,7,49),(0x37836730c3fbc195a,7,50),(0x3e1215d3096c30ee,10,38),(0x23456b13a9ecf5a28,11,32),(0x29dfe9534599d012c,12,24),(0xad32d1a752a9ec2c,12,43),(0x3c125d14a3f53c9c,12,44),(0x4433668e7bcbb686a,12,47),(0xd92929bb569edf2,13,38),(0xc7f776b7bfa19eda,13,40),(0x3b5eb149c35ceba,13,43),(0x19358f4e44a2e40d0,13,45),(0x1bfd4623f40d6d716,13,49),(0x19db3b11dc8824ee,13,50),(0xa017c36dcb33e9ec,14,39),(0xd982bdb4a18d098,14,43),(0x1e52fc50843e2a96,14,45),(0xaa47a8b81be169a,14,46),(0x172f0c7c6df4da26,16,44),(0x5985b9cdb2985710,16,50),(0x216aaf73e607090,17,51),(0x3a5c271638d592c20,18,36),(0x1e22552e27cf6132c,18,46),(0x246483afc2dd02dbc,18,51),(0x3605474459ff91b2,19,45),(0x7084b225a5568d4,20,20),(0x44bb94f9346b820e,22,46),(0x44ddb0ebb80973e8,23,48),(0x404318b28c1e502,23,49),(0x14f7e5cadda314b84,24,36),(0x13769d73756dd34,24,44),(0xf4b899a76cf05612,24,46),(0x3733462203ad9a82,24,48),(0x1267adcca85f0345c,24,50),(0x22880ff1ed6ba1e,25,48),(0x47355f8d37c9216,29,38),(0x9820bf5aa55b3786,29,40),(0xcb40c0ba8835376,29,45),(0x12272799d15072e5e,30,48),(0xb7f02867ad2c6d8,31,38),(0x21792b09601d6deec,31,39),(0x1450ee8033421967e,31,45),(0x87bf98c62e75c7c,31,49),(0xc2f60c93888cdeda,32,37),(0x17d056a23320681c6,32,45),(0x2beb741120dfdea2a,32,47),(0x1dfb07343a1dd420,33,45),(0x2a3af28b7b5928048,34,36),(0x109cd97dc581ecb8,35,36),(0x423b4398bc268da72,36,47),(0x33827f8ff8558b6ec,36,51),(0x44f0e94d9bdba23df,37,39),(0x1e57f537f02bc725e,37,40),(0x104d46c28239e37c,37,44),(0x2682f7e0003f879,38,38),(0x2e4713bc91a015e,38,43),(0x45f364251444cb2,38,44),(0x3495245f5201bb9e,39,48),(0x3a1f67394f9260bbd,39,49),(0x7a042ca9755b0df,41,45),(0x93768690cf9ad44,41,50),(0xee9e48ba608c4b,43,43),(0x328afd1874f9ce22,43,45),(0x1d3bc3772b9c8c4,43,47),(0x16e923d9e54cc8d,44,44),(0x2b3c2b630929f983,44,45),(0x2b08e94cdab2f234,44,47),(0x1654125cde90cda3,44,51),(0x44cf4b0bebc0aa53e,45,50),(0x1a6982e5d0a555ea3,46,47),(0x2b86ca6d44a0d4cdc,47,47),(0x2c6898f54b222c7f5,49,49)]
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
theorem conclusion : AffineWireTree.Solves t488 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N488

namespace W113Vega13.C12.N489
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t489.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x24053d402277f687259e,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x8626692c8d4bac411e6,0x1110010000211,[.raw 2 0x15f7ff5 13 0x12f020c04012c192801261907]⟩,⟨2,0xb1ed7932fcd8e62279c,0x210010000111,[.raw 2 0x3df7fd5 10 0x12f020131020c020906]⟩,⟨2,0xb2552871eb3d9edb2fe,0x101101210001,[.raw 2 0x375ddfd 13 0x1931012b012a32091909012e02]⟩,⟨2,0x407d01c2f952988fd34,0x200101111000,[.raw 2 0x3fdd57f 10 0x13102012f020c020906]⟩,⟨2,0xbe896eb54074923c92,0x100101211000,[.raw 2 0x37ddd7f 19 0x13102032c032b022a02290226192532167d0f]⟩,⟨2,0x10979ef4558274dab38,0x1200101111000,[.raw 2 0x1fdd57f 10 0x131020c04012f020904]⟩,⟨2,0x306daefcad64fd7d6320,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xa539b455340b45a36ac,0x1010010201110,[.raw 2 0x1df7f57 13 0x12e021931012b012a32091909]⟩,⟨2,0xdc98693c89bc442df64,0x100101210001,[.raw 2 0x37dddfd 13 0x1931012b012a1907012e020904]⟩,⟨2,0x64435e247b2d4d9ba12,0x1010110121100,[.raw 2 0x1dd775f 30 0x1962e012c0c2b01290c2601fa24142114170a1546141e0f02de17012d02]⟩,⟨2,0x2470911a1079efd76ce8,0x1000110121100,[.raw 2 0x1fd775f 27 0x6431642e012c042b01c82450180a170a0f280e01e113012d020a04]⟩,⟨2,0x7c9cf60f9cb958654a,0x110110200110,[.raw 2 0x35d7fd7 30 0x3231642f032c012a02293227322532220a200a1d14180a10019619013002]⟩,⟨2,0xbfd6125a259274fc74,0x1000101111200,[.raw 2 0x1fdd57f 15 0x1930012c012632241909012f020904]⟩,⟨2,0x8db04ba5097ee5285b8,0x100101010021,[.raw 2 0x37dddfd 10 0x12d022404012e020904]⟩,⟨2,0xffeee3c21a307fc81cc,0x1101111002,[.raw 2 0x3f5d57f 8 0x12802012f020c04]⟩,⟨2,0x6a72aab656cfe2ac476,0x211010000111,[.raw 2 0x3d77fd5 10 0x12f0209040131020c04]⟩,⟨2,0xf5ddb11e9f07edaacc,0x10110121100,[.raw 2 0x3dd775f 13 0x12b192701261907012d020c04]⟩,⟨2,0x7b74dff2ebee6e00300,0x1011010200111,[.raw 2 0x1d77fd5 19 0x32c032b022a02290226192532167d0f013102]⟩,⟨2,0x135452d073be6948f28,0x1001001211001,[.raw 2 0x1f7dd7d 30 0x130023231642f032c012a02293227322532220a200a1d14180a10019619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t489.length) := [(0x86d7da41c759a80a5e8,3,16),(0x4464981548c1fa29d12c,3,32),(0x1cfe1fd768b5d3e2546,3,42),(0x7c867eda54d30bd8628,3,43),(0xb07181d30650f15d290,6,24),(0x93618d66e1b4b8eb162,7,38),(0x3573573d688eec9535e6,12,43),(0x36ae1b6c5d2e372ad1b6,12,44),(0xed3828d9e8b51434870,13,14),(0x3ee03abf2ac814a4c70,13,43),(0x74cb838b8853ef64e4,13,44),(0x79577fc1db507451ecc8,13,48),(0x11a1bdeea9e3a7b16c84,14,23),(0x19f663e431a2bec2c50,14,25),(0x35a301182b713c57362,14,38),(0x5df4c8722c9adec521e,14,43),(0x489ea77d2cf0194099c,14,44),(0x16299e2dd276cc247ea,16,44),(0x440a5375d3f5d7b1a22,16,49),(0x7df2725c20ab84c781e,17,49),(0x3dd1adcd318869ee112,18,43),(0xcd551dd1a67be0c705a,18,48),(0x9cf637db8f9fa8022f46,18,49),(0x97c676449ba2b472324,20,22),(0x49cea6c0f4d9bb016d3c,20,46),(0x4a466f3db5016ef75b0e,20,48),(0x252a00e0c82b5c3b954,21,23),(0x1057a46ea48e567460b8,21,24),(0x79f2b55666dd1abc904,21,45),(0x3fe12765b0b203238b24,21,47),(0x1c1e13524f5a7d0e6020,23,23),(0x6e872f940d13a06dffe,23,37),(0x216616a2fc538ebbe5bc,24,36),(0x297a4bb9656d2d93ff0,24,38),(0x449f0d3d5ed285dc2e6,24,43),(0x5e65a621cb41117a14e,24,44),(0x2f8f35352abc15263476,24,46),(0x3c198c24674276c64aa0,24,48),(0x33cf07739a3de9af16b4,26,36),(0x498fcd6943a1b0293588,27,36),(0x32fb01b087d8c2d41842,27,37),(0x306019bf1a085354bd82,27,46),(0x57398210641ed510934,28,29),(0x1d1bafd5bfd44ae0bff4,28,46),(0x274f76c0cb57754f707c,29,29),(0x28cf421a4587bb131668,29,40),(0x2174c0e5dc32b2c7455e,29,48),(0xf8cf360a8b0125af360,29,49),(0xdfd70c87882a9824c84,31,31),(0xff83593790c13cd9ce,31,38),(0x1095e148df1318099cc,31,41),(0x1cabee435b800f91d90,31,44),(0x1204b38975208290c872,31,46),(0x330bd588964a45171aca,31,47),(0x2b59ca6c47663191c248,32,45),(0x304b33b50f7513a11098,32,47),(0x3f10f15789bcac7345e8,32,49),(0x2407e113a750729ddad4,33,49),(0x1c63ad2c4baf9ebc9c68,36,38),(0x14266a7a7594d18cbba8,36,44),(0x6946057d716b9a0ff01,37,44),(0x64f70ce966f5b674c0,38,38),(0x6d85e38e3081516ab,38,43),(0x568b0e34e8e5afad08,38,44),(0xc3e02933ec25593c9d,38,47),(0x27f11bb597f61240a4e,41,48),(0x97192ed7cefaaeb039f,42,49),(0x10a89141088b01692434,43,47),(0x128d5697fa72de32b539,43,49),(0xd1ea5b324471c502a4c,44,45),(0x233f70d5d24f360ee97,44,47),(0x299a69a346a6425a2b2,44,49)]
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
theorem conclusion : AffineWireTree.Solves t489 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N489

namespace W113Vega13.C12.N496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1f2d7a91456f844e3e,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13102012802]⟩,⟨2,0x22cef8b06d0162b93a,0x1101001010021,[.raw 2 0x177ddfd 10 0x131012f012d06012702]⟩,⟨2,0x2eca6b464785a92d2,0x111001020011,[.raw 2 0x357dff5 15 0x12d020a041933012c012632241909]⟩,⟨2,0x39f67b88a65565a7e,0x1000110121100,[.raw 2 0x1fd775f 15 0x1933012c012632241909012d020a04]⟩,⟨2,0x731be1ef918159092,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013402]⟩,⟨2,0x6205f053f89299d2c,0x1010110121100,[.raw 2 0x1dd775f 32 0x4b35322f192e012c042b0129322704260a210a2014171414280f01c81b012d02]⟩,⟨2,0x1d5807f874857f296,0x110012000111,[.raw 2 0x35f7fd5 6 0x13402012f02]⟩,⟨2,0x1a99c4e31be072d14,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012f02]⟩,⟨2,0x3fbf89d014852bc44,0x110010001112,[.raw 2 0x35f7f57 11 0x13202192f012b012a1907]⟩,⟨2,0xabf8a08ba27862d68,0x1001001010021,[.raw 2 0x1f7ddfd 21 0x135012f012d0605320a22041e021d021802100f0d]⟩,⟨2,0x32def8143402bb248,0x101001020011,[.raw 2 0x377dff5 32 0x12d024b35322f192e012c042b0129322704260a210a2014171414280f01c81b]⟩,⟨2,0x3a2787b23d0a52ff2,0x2010010000111,[.raw 2 0x3df7fd5 8 0x13502012f020b04]⟩,⟨2,0xd6508782afd8cce20,0x1010010000211,[.raw 2 0x1df7ff5 30 0x1350232324b2d022c012a32280126192514200a1e0a1c1e181e11019619]⟩,⟨2,0x126c9216eed17c014,0x1010010101120,[.raw 2 0x1df775f 19 0x12e020a2d0a24011d011b0118011401120a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t496.length) := [(0x6309eeb24bed2df18,7,38),(0x10a1a0ec0e83745100,13,14),(0x876751894a9c258ec8,13,40),(0x34105fc417b643273c,13,45),(0x662844b3e7ba8bbc2,13,51),(0x58884c7694ea17e418,13,53),(0x794f1f03cabee9a88,14,24),(0x72949f980704483b6e,14,39),(0x2f366ee44d2b7cce88,14,45),(0x193855e1571f92fe60,14,46),(0x2854918ad765f96fc0,14,53),(0xa3bd4b91fa3a6c5c,15,50),(0x9a07bafd0f31903b8,16,18),(0x2ad635ef965a4a218c,16,35),(0x3910cedb578fbc5b8,16,40),(0x3ef0067048ddf31f8,16,44),(0xbf04e737d988e4062,16,50),(0x6ab7765d49a259574,17,24),(0x18d65b8b0de594e94,17,36),(0x5c0d07999b3dad2748,17,45),(0x19962df0657765d9fc,18,24),(0x423eb3f72d310e8dd4,18,36),(0x10879c90a09cf75e2,18,43),(0x33c38e888496cfcfd2,18,46),(0x15edae4796bf2bb2dc,20,50),(0xd5c8b0e90dc54866e,21,37),(0x2f30300a0cd1740fa,21,45),(0xb823e557e7bd2d6cc,21,50),(0x58777a33da0e2b4b0,22,47),(0xe9f4185f659c4de1a,23,51),(0x877520d54f696da,24,38),(0x2d6ec1097c8a0a342c,24,46),(0x70c3392fa15a5f8348,24,47),(0xaf5f01b95fca07b0fe,24,53),(0xb2633713fe7c7cd4a,25,45),(0x1710ec1eff7f877b0,27,37),(0x135b3a50877d11172,27,46),(0xd564607f609e2ed4c,27,53),(0x73ecf7114caacb4fc,28,29),(0x12f45cd897add48254,28,37),(0x12c5255c726962e230,28,47),(0x8134b6e906641b498,29,35),(0x51bce2ef9c33c4b84,30,37),(0x1b12aac08dd9079216,31,39),(0x12118e57f4091bfdb2,31,50),(0x3b61cb5148303c2ee0,32,50),(0x1070d549868a18fd52,33,45),(0x55b2fed9015be0f0a,36,38),(0x2e36e1e5c72e74578,36,42),(0x1e84c93cdd95a0e8,36,43),(0x5b2ef42274c9290b6,37,38),(0x3f130abe923a81af5f,37,39),(0x32df41e39137761312,37,40),(0x6efd2ad11750f0cb,37,43),(0x5483f87e1dd184d99,37,44),(0xab9db5056395f4d6,38,38),(0x7224e537c034ac96,38,43),(0xac0d6b2ac7e2ffbe,38,44),(0x7b3018390d11d0a55,38,45),(0x382f31f8287425921,38,50),(0x2c38737e8097a4dd5,38,53),(0xc6db820c6293502dab,39,40),(0x63e1eca5af50ed76f,40,47),(0x3759a22147a5290,43,43),(0xac945472cb339fbdf,43,45),(0x56189d07d3bc8f4f0,43,47),(0xde1749f2f917db63f,43,49),(0x20942e951c78577b,44,44),(0x5c94142416e501fd4,44,45),(0x261717f6c8eb7499b,44,47),(0x3884e7fb11c5c5356,44,49),(0x5338f91baa1d62ea9,44,53),(0x6ff9eb9267b2b1af79,45,47),(0x1cab5e9bb34229cbc1,46,48),(0x259b4fd2e8bed7d013,46,51),(0x28506fe9d00ddf83a6,47,51),(0x2a086ef7880a879d5a,50,53)]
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
theorem conclusion : AffineWireTree.Solves t496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N496

namespace W113Vega13.C12.N498
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t498.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x83207113d772b8c4d738,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13102012c192801261907]⟩,⟨2,0x3773876b6acfa207d134,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102012f02]⟩,⟨2,0x5b959875c1c22105b92e,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13102013502]⟩,⟨2,0x679f43e210777ef8fe5c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013402]⟩,⟨2,0x7f799d2bb93478b34e8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13402012f02]⟩,⟨2,0x2088c57956793a7b5ce0,0x1001010101120,[.raw 2 0x1f7775f 14 0x1360135013006012d0224020a06]⟩,⟨2,0x8a8f263dff6d6c9b008,0x2001101111000,[.raw 2 0x3f5d57f 6 0x12f02013102]⟩,⟨2,0xcfe7eef9837a8b7119a,0x1001101110002,[.raw 2 0x1f5d5ff 11 0x192f012b012a1907013202]⟩,⟨2,0xe09ab66ddd40d4b3128e,0x1101001010021,[.raw 2 0x177ddfd 10 0x131012f012d06012702]⟩,⟨2,0x1ba1fd73686fbb8be8ec,0x101101210001,[.raw 2 0x375ddfd 11 0x1935012b012a1907012e02]⟩,⟨2,0x372de2e3656a1987823c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012f02]⟩,⟨2,0x7636e007e260128d8d00,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013502]⟩,⟨2,0xf24db37f9fcf73c5b6,0x1001010121001,[.raw 2 0x1f7777d 23 0x133020d2c0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0xb48942c8dd52fc2a6dba,0x1000010201110,[.raw 2 0x1ff7f57 19 0x13602032c032b022a022902261925321c7d0f]⟩,⟨2,0x934d5b3e5affd66f1110,0x1000010101120,[.raw 2 0x1ff775f 26 0x13602012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x6531a82680e240124acc,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013102]⟩,⟨2,0xc611d01e4b1d3882a278,0x1000110121100,[.raw 2 0x1fd775f 25 0x6436052c042b042601c82428183217320f02c511012d020a04]⟩,⟨2,0x53e748c6a9d12677e64c,0x111001020011,[.raw 2 0x357dff5 25 0x12d020a046436052c042b042601c82428183217320f02c511]⟩,⟨2,0x9dc23a161e4d8c69214,0x111001010021,[.raw 2 0x357ddfd 21 0x12d020a040a360a24011d011b0118011401120a0f]⟩,⟨2,0xaeac06e7cea8bd3a5e2,0x10110101120,[.raw 2 0x3dd775f 10 0x127020131012f012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t498.length) := [(0x1d9e4d3e0330bdf8bd5ac,13,14),(0x32e71d0e74de9b8b294e,13,43),(0x11c16f3007dbfeb3d54,13,44),(0xdd94487f63780106fb1e,13,47),(0x326c84ba00081c278bc8,14,24),(0x1a6d04b3300266b04c832,14,39),(0x3a2b2037115733d7822,14,41),(0xe68bf237d66083e6e2c,14,44),(0x6f89da0057a35269d6a8,15,18),(0x1a00955b612a42dc41ae,15,43),(0x31102a5091b21037a0f4,16,18),(0x9159c9f35daf9ebc8be,16,43),(0x2918a3b553d25efcfae4e,16,54),(0x3ca321ab532cab5ac7d8,17,47),(0x6f92f5c6b9b6c7f987a,17,54),(0x80d2b8f1f2e337ae66c,18,32),(0x28f1047c64da70f45462,18,43),(0x4e70ff537e99cd835034,18,53),(0x18b316b224cf6d2410896,18,54),(0x8a2111349c236d0ae88,20,43),(0xe882b034d2b8e754ae0c,21,24),(0x76910cba096a4540ed4,21,37),(0x9093b4c6db84d9a13086,21,48),(0x131b63a14303827797c66,22,46),(0x8038f39e958cf1a30278,23,23),(0x5d52b5a93f385b8f4dc8,24,32),(0xcac6aa6e655d8816ecc,24,38),(0xa7b49b1b9517f70fdf4,24,43),(0x2e057bac14fb109f13f04,24,47),(0x24175f5ced182b3ad6bb6,24,54),(0x27a7c971add81a751552,25,48),(0x8d268621fd8f9ea9f628,26,36),(0x209a59f15f87af7825048,26,54),(0x18f3c8210e8b6956620d0,27,36),(0x196c1d0806c17a7cb269c,27,37),(0x19c6c9e97dd389635e34,27,43),(0x26b9b94c28ad0120a00fa,28,37),(0x5b4bed46752f1be90378,29,32),(0x9b367430ffbb3722038,29,42),(0x92b98c7e52150c222f20,30,37),(0x4ce5047d119079e54cf4,31,31),(0xdf4afbfee1d706fbfa4c,31,36),(0x1c52655bec3b818eeecc,31,38),(0x13112a7a3fd20047cf81a,31,39),(0x694d1cb8da2848bb41e,31,43),(0x4d67f259a8111325648,31,46),(0x16443bd9da93ce8cea392,31,54),(0xb8d9f3fd4f525b279b20,32,50),(0x1c90fa3f22a0b94a2d3cc,32,53),(0x45341fb26cfed4443730,36,38),(0xf58c7dd3b1af4f6d492e,36,44),(0x994f5cd7f8e74f0003f,37,42),(0x1879e9d4a4b0eb15d9f7,37,43),(0x1ccedcae6458f4e2c471,37,44),(0x45a128c8053215f5d50,38,38),(0x23770dc28d6f1f197ef,38,42),(0x2b993554b33d4eaf1b2,38,43),(0x555de850be9076ff2dc,38,44),(0x13dea473fd292088b7a,38,47),(0x2698d24e0e179597a19f,38,48),(0x6593e927c051a6d06fb1,38,54),(0x65e488fb2e8e036ac6e,39,42),(0x1f5437d10cd4c8bb34936,39,48),(0x164ef774f7d6bf0dcaaf,41,47),(0x170cac56217f69163291,42,50),(0x32af595b95688fdd45b8,42,54),(0x229dbc05bc0578862c32,43,49),(0x24114335a2192198db10,43,50),(0x831e33b75b09aa0c30be,44,45),(0x47ff0e0173f6f3b056df,44,48),(0x31f44f9eefd6a593424,44,49),(0x520bf825ab9ce5e45e68f,45,47)]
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
theorem conclusion : AffineWireTree.Solves t498 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N498

namespace W113Vega13.C12.N500
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t500
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t500.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7203c8e0c0f0fc,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102012f02]⟩,⟨2,0x1fa6dd9782ea80e,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13102012c192801261907]⟩,⟨2,0x16a91fe900ed920c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13102012802]⟩,⟨2,0x8f012c75cae3b0a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013402]⟩,⟨2,0x319c5cfa365f13a,0x101101012001,[.raw 2 0x375ddfd 6 0x13702012e02]⟩,⟨2,0xe932a8569edb858,0x1101001010021,[.raw 2 0x177ddfd 10 0x131012f012d06012702]⟩,⟨2,0xd0985b8a682a99c,0x101001010021,[.raw 2 0x377ddfd 28 0x12d0201962e012c012901fa24142114170a15461414100a0f02de15]⟩,⟨2,0x51979fe6364fcf4,0x1010010201110,[.raw 2 0x1df7f57 11 0x12e021935012b012a1907]⟩,⟨2,0x39bc14b1a51947c,0x100101111200,[.raw 2 0x37dd57f 15 0x1937012c012632243223190b013002]⟩,⟨2,0x12288a0e585f4f8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012f02]⟩,⟨2,0x25ac1a1f526d3a0,0x1000110121100,[.raw 2 0x1fd775f 17 0x1933012c0126322419090136012e012d06]⟩,⟨2,0xcf6c3c7faa1ab6,0x1010110121100,[.raw 2 0x1dd775f 30 0x1962e012c0c2b01290c2601fa24142114170a1546141e0f02de17012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t500.length) := [(0x5159ded5fedab4bc,6,45),(0x644a0b45722a5cd0,7,48),(0xf596d7b35c6d5b72,7,52),(0x9c6eb29db882cb2,12,44),(0x1e2a1403ef2e308e,13,47),(0x1401d2018cdd4120,13,52),(0x2acf5cab0d8af2a,13,55),(0x740b2c867e89368,14,24),(0x10110c8c1f26006,14,38),(0x29bc5f600c72d4c,14,45),(0x1257c6d94054110,16,32),(0x4568d0186aeab324,16,35),(0x1efaa1afa156340,16,47),(0x4c8773e605009be,16,55),(0x165f8d0d8206cf24,18,36),(0xc107b183d3c95f0,18,50),(0x42edb6faa1c7852,20,47),(0x35bf600d5694a76,21,51),(0x157472659b955ee6,22,46),(0x4637dadc5368a,24,44),(0x473fa443e313b544,24,47),(0x1745061cc35d11c2,24,49),(0x189fae3954f97902,24,52),(0xb54e73043dd4a0e,25,48),(0x646ba64cc7ca122,28,46),(0x15bfbdf18fdfedd2,28,50),(0x1fcda4e25f590366,29,40),(0x23812be25d5309de,29,52),(0xb5810e3d17fcea6,29,54),(0x1aa5231a7ae69c,29,55),(0x50526471417f2ba,31,37),(0x378f0d1cf8092ac,31,39),(0x2be2e8c9b42164,32,32),(0x1d1c32241f8f314,32,38),(0x1e16e046217d68c0,32,45),(0x4562610ef87576e,32,50),(0xc7d04e31e4b6b96,32,53),(0x6d7f85f6a31f39e,34,46),(0x18548ad462f9aec54,35,36),(0x316101b9b001d30,35,43),(0xdcab9f0dd0ecf22e,35,45),(0x134fbd8a370ffcc6,35,53),(0x14db0161c95a9ed38,36,36),(0x75a60e5eb90af22,36,44),(0x48e274aea2152188,36,46),(0x74d995c2d8cd425c,36,47),(0x15e693bb0d690e76,36,53),(0x15c0cdb345d435c0c,36,55),(0x4dd8281dc6a9937c,37,40),(0x1dd03c0dbce32b7,37,43),(0x47f214f9dc6ee3,38,43),(0x332610de59a0e6,38,44),(0xc3039c033d2361,38,52),(0x3124b37601f8c3f9,39,48),(0x217f255e80789327,40,46),(0x1d6dace5b674873,40,51),(0x7161531b30311c,41,47),(0x1aebae802b65fe9,42,46),(0x6ead066f88a4343,43,45),(0x35cf7dc70a1537,43,47),(0xab6bf2038df64d3,43,49),(0x5f909d8119c9fa4,43,51),(0x286a93a2c1530bd,43,53),(0x3be0acebea5958e,43,55),(0x6a9c00956033e53,44,45),(0x19e1cfb0a988282,44,46),(0x853b65548941380,44,49),(0xaf8ba326d0859,44,51),(0xa45886c786706b0c,45,47),(0x1de412d4d8fb45d4,45,48),(0x4722462305e499e5,45,54),(0x723a2b5ec2f7dd3b,45,55),(0x7870aa6808bc88c0,46,55),(0xd24041c8a4473e59,47,51),(0x731fe4a2e0e67ee,48,48),(0xef9d5b9dd4cbaa6,48,51),(0x808e8add29d8d29,49,55),(0xa6858926aa13c6e,50,50),(0x224871f479aa263,50,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t500 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N500

namespace W113Vega13.C12.N501
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t501
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t501.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,50751,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13102012802]⟩,⟨2,0x20bd9,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102012f02]⟩,⟨2,5781,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012f02]⟩,⟨2,0x3381c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013402]⟩,⟨2,94567,0x1101001010021,[.raw 2 0x177ddfd 10 0x131012f012d06012702]⟩,⟨2,49151,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13102013502]⟩,⟨2,4161,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013502]⟩,⟨2,0x3ba03,0x101001010021,[.raw 2 0x377ddfd 19 0x12d020537052e0a240221021704140210140f]⟩,⟨2,42702,0x1000110121100,[.raw 2 0x1fd775f 17 0x1933012c0126322419090136012e012d06]⟩,⟨2,52742,0x1110010200110,[.raw 2 0x15f7fd7 8 0x137020b04012802]⟩,⟨2,0x1b0f8,0x1010010201110,[.raw 2 0x1df7f57 11 0x12e021935012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t501.length) := [(29183,0,0),(58228,0,1),(57880,0,2),(57421,0,3),(57535,0,4),(57535,0,5),(57600,0,6),(57608,0,7),(58206,0,8),(56536,0,9),(56596,0,10),(57630,0,11),(56734,0,12),(28315,1,1),(56376,1,2),(57887,1,3),(57749,1,4),(58203,1,5),(57848,1,6),(57732,1,7),(58498,1,8),(57284,1,9),(57966,1,10),(57930,1,11),(57468,1,12),(28269,2,2),(58016,2,3),(58032,2,4),(57758,2,5),(57970,2,6),(58052,2,7),(57713,2,8),(58242,2,9),(58334,2,10),(57586,2,11),(58344,2,12),(28767,3,3),(57604,3,4),(57554,3,5),(57593,3,6),(57553,3,7),(57549,3,8),(57606,3,9),(57585,3,10),(57587,3,11),(57588,3,12),(0x1fe7c8,3,49),(29000,4,4),(56862,4,5),(58029,4,6),(57389,4,7),(57462,4,8),(57777,4,9),(57983,4,10),(57791,4,11),(57344,4,12),(29176,5,5),(57251,5,6),(57979,5,7),(57732,5,8),(57661,5,9),(57533,5,10),(56973,5,11),(57562,5,12),(28724,6,6),(57200,6,7),(57154,6,8),(57608,6,9),(56956,6,10),(58326,6,11),(57984,6,12),(0x2d49b,6,37),(29073,7,7),(57894,7,8),(56792,7,9),(56536,7,10),(57538,7,11),(58124,7,12),(0xeda7d,7,14),(28389,8,8),(58176,8,9),(56512,8,10),(57120,8,11),(57952,8,12),(28414,9,9),(58178,9,10),(58894,9,11),(57625,9,12),(28881,10,10),(58624,10,11),(58586,10,12),(0x4a541,10,50),(28605,11,11),(57018,11,12),(13644,11,43),(28797,12,12),(0x1b8866,12,47),(8699,13,44),(32421,14,24),(98695,14,39),(0xcda48,14,45),(86590,14,46),(5228,14,50),(0x3e059,14,55),(0x1c158,16,35),(0x4abbc,18,46),(0x377a3,18,47),(90091,18,53),(0x3443e,18,55),(55900,21,24),(0x1eba2,22,50),(28104,24,32),(0x451e0,24,35),(0x1f7b5,24,40),(12018,24,43),(648,24,44),(0x4a112,24,47),(0x2a913,24,48),(0x87ca7,24,52),(0x2866e,28,50),(0x622fa,29,35),(0x6d75d,29,52),(0x52965,31,36),(87668,31,50),(62098,32,37),(6265,32,38),(0x764a7,32,45),(63301,32,50),(81863,32,53),(10382,34,43),(0xf993e,35,36),(0x9b32a,35,53),(0x11fd94,36,40),(61386,36,44),(0x4b207,37,40),(45240,37,43),(0x23858,37,52),(0x4310f,37,55),(643,38,38),(2868,38,43),(2166,38,44),(184,38,48),(34584,38,52),(4626,38,54),(50939,40,51),(8997,42,55),(0x1d769,43,45),(60517,43,49),(29005,43,50),(52743,43,51),(4026,43,54),(177,44,44),(29144,44,45),(76760,44,47),(0xd14fb,45,47),(0xc8dae,45,48),(0x1dffb,45,54),(0x142019,45,55),(0x1ea58,46,48),(0x4688c,46,50),(0x326a1e,47,51),(0x22048,48,51),(0xfe66e,48,55),(0x7451b,49,50),(0x18a90c,50,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b806,![1,0,-1,0,-1,-1,3,2,0,3,3,-4,-2]),(360,![7,1,-8,0,-9,-9,27,23,4,28,34,-40,-25]),(156,![3,19,-30,0,-23,40,-21,-31,2,15,21,12,-20]),(390,![33,6,-18,0,-19,22,-6,30,22,-22,-40,-22,-8]),(245,![16,19,-4,0,5,-4,-13,1,-40,34,-21,-13,17]),(3573,![40,-3,-28,0,30,-29,24,-23,3,4,-15,27,-35])]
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
theorem conclusion : AffineWireTree.Solves t501 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N501

namespace W113Vega13.C12.N502
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t502
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t502.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x10158c8c7a230700608,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13402032c032b022a022902261925321f7d0f]⟩,⟨2,0x244b33cb12f73df748a,0x2001100111000,[.raw 2 0x3f5f57f 8 0x134020131020604]⟩,⟨2,0x28930809498fd9a5bc0,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x134020132020604]⟩,⟨2,0x332f6c8849935331e48,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13102012802]⟩,⟨2,0x242834df8b84801716,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13102012c192801261907]⟩,⟨2,0xfb40ee42081be521c2,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13402492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0xb34a43dd68a7058780,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102012f02]⟩,⟨2,0xdc87893e1c6379152,0x110211000111,[.raw 2 0x35f5fd5 19 0x32c032b022a022902261925321f7d0f013402]⟩,⟨2,0xfab27ed0e8e546168c,0x110011020111,[.raw 2 0x35f5fd5 27 0x102c332b032913261e2102de1e1e1a01be0e01a00d06eb13013402]⟩,⟨2,0xc52a78a080f681392e,0x110011002111,[.raw 2 0x35f5fd5 8 0x132020604013402]⟩,⟨2,0x21423913fbc42850116,0x1101000010021,[.raw 2 0x177fdfd 12 0x1340131012d060127020604]⟩,⟨2,0x32e0622e6a32c210d3a,0x1101001010021,[.raw 2 0x177ddfd 10 0x131012f012d06012702]⟩,⟨2,0x158b2d74c3580c989e4,0x1000110121100,[.raw 2 0x1fd775f 15 0x1933012c012632241909012d020a04]⟩,⟨2,0x166ea88a82e2cf7c,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013102]⟩,⟨2,0x77f07a9fc17a54ac9a,0x110011001112,[.raw 2 0x35f5f57 13 0x1320206041934012b012a1907]⟩,⟨2,0x14ed9053b9b304627e4,0x10110101120,[.raw 2 0x3dd775f 10 0x127020131012f012d06]⟩,⟨2,0x90fd56746fba202b40,0x101011020011,[.raw 2 0x3775ff5 37 0x12d020704048d3401fa31048d3002932f02932e0b2b012a03f4240a2102b6200a0f06a017]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t502.length) := [(0x499bd02b0fef0977090,13,14),(0x670a0a11b3986e388,13,28),(0x7c80b428610e8cf1998,13,35),(0xdb43ef69b6680e18c4,13,43),(0x2226825b25c97b6fc6c,14,25),(0x183a1211a4bbbb7cc4,14,38),(0x368c1927616d8647a6,14,43),(0x5fe429e402f38639ade,14,45),(0x933995754a37cba6bec,14,46),(0xf374f246fd64ca99ec,15,35),(0x332a1894f21cef00ce,15,43),(0x30f6b42a5e8aba83dd4,16,32),(0x85f81e841b8df90974,16,35),(0x4b66801d7e0be7a436,16,43),(0x207766bd2a6dec60f8c,16,50),(0x8f6eb644b17517befdc,17,35),(0x43180f8210098d7060,17,43),(0x1a62247663b0a5223a0,18,30),(0x1ddff75ac0705e7cd10,18,32),(0x80d3797dcc5a0e8586,18,43),(0x1184ea7e81207fea7c0,18,46),(0x15aeea2b7444f9e79a,21,38),(0x1184ea7e81207fea7c0,22,46),(0x96cb8fccf4f4ef08c8,23,25),(0x671193fefda10cf0ee,24,43),(0x2ccbbf91bac6ac8080,24,44),(0x5ea1a7046412992fd8,24,46),(0x4405cf7539602eb3a64,25,52),(0xc33f24248f477ceb480,26,46),(0x57bd728ac514db210bc,27,37),(0x8540f02fa7e18f47f0,27,43),(0x2d4f2b0462ea2a0d840,27,46),(0x283ae1aeedb5b014194,28,37),(0x121faace8df74405680,29,29),(0x56f70f79f1f9faab00,29,32),(0x42632769e5136d324,29,43),(0x6dbc474a7f4366dd5ec,30,31),(0x430a17f5eb9a619d98,30,49),(0x4f3794962e5e41607a,31,43),(0xc8d597af72ac188c650,31,46),(0x1c3a30f518412a96000,32,32),(0x14017af1e1a579b66c,32,38),(0x9cfafc0d8381398a4dc,32,45),(0x527999ec5d2e9bad150,32,49),(0x7f46205356cc72cbe0c,32,50),(0xbee76f39dbbe4495f0,33,35),(0x482b98b2d6244796ab8,33,45),(0x20de8f3bfece8b1f86,35,38),(0x1d939577b052bc5ab4a,35,41),(0x11216ff79b657db3e8,35,42),(0x320fe77b7d01b1940,35,44),(0xd37f33efc21a434830,37,38),(0x584c4532d0d75771ae,37,42),(0x4e1cfc8d6664d60492,37,44),(0x704bc91f96f9dfcb7,38,38),(0x23b4fa61d925fb31a,38,43),(0x19a5f0fef5425c17de,38,44),(0x53544b9ca90b1a7a63,38,46),(0xbd4a14d624156df1bf,38,48),(0xf9b41e91283b5d75e3,38,52),(0x145a0adb608089688d0,39,42),(0xfd280244afdbe31e33,40,41),(0x6adf7af4923810cbdb,41,45),(0x43d33ddf77cd526538,41,50),(0x6a68941baf1b06c046,41,52),(0xe2e1521968c66061f,42,44),(0x4191f1fa87cb477bc0,42,45),(0xc4229b604a65929176,42,50),(0x150252eb83936ae97b,42,52),(0xdf506779e005ca3559,43,50),(0x1acbb12491b12b4c917,44,45),(0x194e246f65ba8fa9768,44,49),(0x146a2c4a8b1db541d4,44,50),(0xcb802953857cd844cc,44,52)]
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
theorem conclusion : AffineWireTree.Solves t502 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N502

namespace W113Vega13.C12.N504
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t504.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4497cb0001395503930,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13102012802]⟩,⟨2,0x98982b7f8721626158,0x2001101111000,[.raw 2 0x3f5d57f 6 0x12f02013102]⟩,⟨2,0x3d5d39e52cc99e5e710,0x1101001010021,[.raw 2 0x177ddfd 10 0x131012f012d06012702]⟩,⟨2,0x13bc0cd4d165552abd8,0x101001010021,[.raw 2 0x377ddfd 28 0x12d0201962e012c012901fa24142114170a15461414100a0f02de15]⟩,⟨2,0x2b1f2121846567fdb0,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102012f02]⟩,⟨2,0x13797d43c59087e3a0,0x110010001211,[.raw 2 0x35f7f75 15 0x13202192f012c012b012a0126190b]⟩,⟨2,0xbc2e746101f59a853c,0x110101000210,[.raw 2 0x35ddff7 34 0x1330202c5321a2b022a042604a623281a01dc180182170182160182116e0e07cf17]⟩,⟨2,0xc4cfb374c96887b7cc,0x101101012001,[.raw 2 0x375ddfd 6 0x13402012e02]⟩,⟨2,0x3f87b231a689396374,0x100101111200,[.raw 2 0x37dd57f 15 0x1934012c012632243223190b013002]⟩,⟨2,0x25cab47d95caf09dbc,0x1001010111201,[.raw 2 0x1f7757d 34 0x2c5321a2b022a042604a623281a01dc180182170182160182116e0e07cf17013302]⟩,⟨2,0x310a3b3c952293ae6c,0x1010110121100,[.raw 2 0x1dd775f 33 0x4f133058a2e012c342b01291b261421028e170a15028e1402980f0ac617012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t504.length) := [(0x6173732e0d90de44f50,6,13),(0x8868d6a5fc2a0f72440,7,14),(0xee785ea4e560b2ea70,13,23),(0x205f661e064cd8a637c,13,40),(0x49c3809b9f8a65cc48,13,43),(0x4f18c0185a6973ece88,13,48),(0x1e60883498a37a26394,13,52),(0x204c1a6bbdf1ba67000,14,24),(0x1e627cd862e900c8c4,14,38),(0x5d114856be4102fd188,14,39),(0x8f402412b516ae12a18,14,45),(0x775bcbc924ef8692344,15,35),(0x16f1047762ecea62da,15,43),(0x219cb57ed8acd17b5ae,15,51),(0x1da58243577a758d0c,15,52),(0x66188cb5c761be35edc,16,35),(0xdb0bebc8969e41584,16,43),(0x1a670f141c0d6e51310,16,50),(0x37ece942805db61ed9a,16,51),(0x4d59b614a57b170a38,16,52),(0x6c7b15a8711ba966248,18,36),(0x5f65751922ac134080,18,43),(0x194cb3c4d0c1b3cccf8,18,46),(0x1b5b13308aff9bf2eec,19,51),(0x97f296ae580ea6fac8,21,29),(0x2b7042bc665e996c1f8,21,37),(0x12ee6b6234026674958,21,45),(0x38826cb6627691dcd0,22,39),(0x61c504fb16d6969b8c,22,46),(0x1eb640fe966b490ec7c,22,50),(0xe1f928de97c08b22f8,23,29),(0x433f3f17815749b4d48,23,39),(0x41e793710ed8e84634,23,46),(0x1f6217907bcf299b80,24,38),(0x5e15d8e969a193275e,24,43),(0x327ae95ab4815bbba8a,24,46),(0x10837bd7023e23874ed0,24,47),(0x85f937bc78372d46640,24,49),(0x22c238de378cb0ec818,25,47),(0x2082db2cfb75e0a67d2,26,46),(0x10fa1c2f4f302241bc0,28,35),(0x1a414bcc2c07c2df200,28,50),(0x47b516b19623561f098,29,35),(0x3821e14fe58243e80cc,29,40),(0x205b1730cbf203ba818,30,52),(0x229ceb9b1269422e028,31,36),(0x109bcdb318b09361f88,31,37),(0xb7e5acb3a6119f70328,32,45),(0x870467dd904e47d71a8,32,50),(0x61e8c2d62ab1947c20,33,50),(0x14a8535077b07e20f88,33,52),(0xcf492daf33edb6a8c,34,43),(0x967e77d119962525a2,35,38),(0x10fe1f4b1f5d6300f24,35,41),(0x8d90245741af125fff4,37,39),(0x20ef57e16a60dffc488,37,40),(0x9ba883ad18b6c6e1a9,37,43),(0x4e6487fd22a421a4a,38,38),(0x1310c3a7143495562,38,42),(0xeca3c9c232f0282f1,38,43),(0x1a92e2b82780ebcff4,38,48),(0x1723a30d19189c4bdc1,38,51),(0x7ba7ad8d7aab82c984,41,51),(0xddb64e646e2dad8c2e,41,52),(0x8d8b51242ade2d8e89,42,46),(0x15a30ad9498b94b30eb,43,45),(0x80af6c9950072a318,43,47),(0x16628167534c0cc1405,43,49),(0x4e753ae93585e804c0,44,45),(0xce4ca3ac008972156,44,47),(0x1a451cb0314e3116724,44,49),(0x78b4bac9b6333462a,44,51),(0xb81391fb0e7b214e6c0,45,45),(0x70d164603b62960cbfd,45,46),(0x1126ac60a3a95229b8ee,45,47),(0x291cbbe193fe2d06921,46,52),(0x5ea330abe65ed875d86,48,48),(0x1a1ced667e4638b278c,49,51),(0x584553f6f3473659a8e,51,51)]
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
theorem conclusion : AffineWireTree.Solves t504 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N504

namespace W113Vega13.C12.N505
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t505
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t505.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2945b8cab980df8209e,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13102012802]⟩,⟨2,0x25575445a1a92bc5de6,0x1101001010021,[.raw 2 0x177ddfd 10 0x131012f012d06012702]⟩,⟨2,0x73c97138b0a6e58d30,0x110101000210,[.raw 2 0x35ddff7 34 0x1330202c5321a2b022a042604a623281a01dc180182170182160182116e0e07cf17]⟩,⟨2,0xa5616936b0a640d6f4,0x1110010200110,[.raw 2 0x15f7fd7 8 0x134020b04012802]⟩,⟨2,0x2f74a0e4c00210c7c8,0x101101211001,[.raw 2 0x375dd7d 32 0x143346324b2d012b5f282d2532220a200c1e021c021b14182a1201b41b013402]⟩,⟨2,0x25bc29cadb83269c12,0x110010001211,[.raw 2 0x35f7f75 15 0x13202192f012c012b012a0126190b]⟩,⟨2,0x64317d12fa937c426a,0x101001010021,[.raw 2 0x377ddfd 19 0x12d020534052e0a240221021704140210140f]⟩,⟨2,0x35a0d692da90e964c,0x1001010111201,[.raw 2 0x1f7757d 34 0x2c5321a2b022a042604a623281a01dc180182170182160182116e0e07cf17013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t505.length) := [(0x285408705a7db92881c,6,29),(0x88759d996a6a15b580,7,14),(0x20dee5416596330c80,7,21),(0x78fa6bfd2e04224fe1c,7,48),(0xaca7aab02d976ea75c,12,44),(0x202b501594cf034c5c8,13,14),(0x2438f9a6070bff666c,13,23),(0x38b921721209dd52796,13,40),(0x1f82bba21d55f49f44,13,43),(0x27df65ac06b9d1077c4,13,45),(0x19347e4e86472dea8de,13,48),(0x124504127e9a500748c,14,24),(0x4d8c1f38b1c98e41bfa,14,39),(0x326f9d253dce1387f18,14,45),(0x1a9dcef08849514061a,14,52),(0x31c7dc7a2a2584b9f2c,15,35),(0xbba0b217d7a5de0fa,15,43),(0x4169642e23b36abbac,15,51),(0x62aa1b2c0da684f7a8,16,18),(0x30dc40d772c816688c8,16,35),(0x4d5d301147ee504a2,16,43),(0x2e1e1adfb5e9f1842d8,16,51),(0x3c2463fe7770d453fa,17,51),(0x3b7f72f8496431fb68,18,43),(0xe96a8121b152907716,18,50),(0x291f73fbf828645ba1c,18,51),(0x28565d8dec0b987428,18,52),(0x287309e809322fd37fa,20,50),(0x3128a4dfc972482b18,22,50),(0x78f866a6883b07a0d4,23,23),(0x110056e066813acd40,23,31),(0x6fa1cf8f3abd9a44e,23,39),(0xced529675393bb083e,23,46),(0x12655c09ed82224173e,23,50),(0x995a35557369ec17b4,24,35),(0x13c0c8f9d9bc5342ce,24,38),(0x2949b80da4b7ad6008,24,43),(0xa40e717674184d0a4a,24,46),(0xbe5e7c2091440e6a822,24,47),(0x227298ef4c5faacb674,24,48),(0x5f22ee4f89238a833d2,24,49),(0x12e6d00a05493931212,24,51),(0x332cfce0ff6cdd537f0,25,47),(0xcd5fd930ae8f382352,26,50),(0x153379f207ec8d0f75e,27,52),(0x31c1c5b42eba1843c6,28,50),(0xb1e090956cdb81ad0c,29,35),(0xc1035f3b33b7e52280,29,40),(0x5d5dcd40ad5439c93c,31,31),(0x11ded86d2c2ee5f03e,31,37),(0x23bdb0da585dcbe07c,32,34),(0xf7f55ec2b8739be53e,32,37),(0x8daa9e7a6f3bfae1428,32,45),(0x5c733a5a74845b5603c,32,50),(0x25005ae5e0df63fda,33,50),(0x58a6468e52398cae2a4,34,35),(0x1f87b9837de3bf7e72,35,38),(0x2d974db522a7d0d068,36,43),(0xe1e2b0b6aca447720,37,38),(0x2061ed4cba877a54ba0,37,39),(0xbb32a4ec3ff19e4d69e,37,40),(0x28752637a8adf6c457,37,43),(0x38cb151eec3282460,38,38),(0x8a46cd5420fedad43,38,43),(0x4952063d3f5676f31c,38,50),(0xf4b646e93c4c7a7f56,38,51),(0x5c4ed7e687ba6e3650,38,52),(0x1a1e5b960532465cdda,39,40),(0xf003dab21a31a1299,41,50),(0x14843eff83b7e10016,41,51),(0x25e399c4f9ec665186,42,46),(0x2468e253148cfc82e5,42,50),(0x3439422fe5d5d58e24,42,51),(0xf70df6ce95a3ccc28,42,52),(0x7dbeb5b18273fa5c4b,43,45),(0xa772b07a48ff9c66b0,43,49),(0x4a43e4982ddd7dbe8a,44,45),(0xba0299ef777e55642d,44,49),(0x26ab2e638c16735694f,45,45),(0xfd30467b85bce7d524,45,46),(0x19bbe2d87ae6d543b1c,45,47),(0x148872550f28c814f7d,48,48),(0x295110ca74baaf9fb3a,49,51)]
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
theorem conclusion : AffineWireTree.Solves t505 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N505

namespace W113Vega13.C12.N509
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t509
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t509.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xa6abfe047a67dac,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13102012c192801261907]⟩,⟨2,0x53a398a7477d2494,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13102012802]⟩,⟨2,0x6aec15e6bbf0a2ee,0x1101001010021,[.raw 2 0x177ddfd 10 0x131012f012d06012702]⟩,⟨2,0x380d871ac48f8b2,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x132020133020304]⟩,⟨2,0x74d65c335d1cc5e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013302]⟩,⟨2,0xbdc33e5ee1a993e,0x2001101111000,[.raw 2 0x3f5d57f 6 0x12f02013102]⟩,⟨2,0x71619593721b544,0x1010010000112,[.raw 2 0x1df7fd7 8 0x134020128020b04]⟩,⟨2,0x34954dd8690e7316,0x1010010000211,[.raw 2 0x1df7ff5 19 0x134020535052d05280220021e021804110f0f]⟩,⟨2,0x39ed7a5bb60dbef8,0x1001001010021,[.raw 2 0x1f7ddfd 12 0x134012f012d060127020b04]⟩,⟨2,0x105691ec9efb8866,0x1010110121100,[.raw 2 0x1dd775f 25 0x19341932192e022b192702260a210a170a14140f6415012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t509.length) := [(0x15c51b831fe5c700,3,20),(0x1ebc12f1af3d66b4,3,22),(0x4340cc4d841b2dcc,3,23),(0x10946975c9b94b30,3,25),(0x1b8a9080dbf647e8,3,28),(0x3256626e4771a85c2,3,40),(0x1ebf751b0e2dced2,3,43),(0x6c805d16f0ebc52,7,38),(0x1406a8a16900e02e,7,40),(0x1efbef2cd3c68a2c,13,14),(0x166eb58c0fbffe0c,13,24),(0x203857dcc94176d8,13,35),(0x180a80419c91bb492,13,40),(0xde6da51d39be23da,13,45),(0x13cc99fc490022352,13,52),(0x71cb636c83c3d58,14,16),(0x20dc8c4423fa1f4,14,24),(0x2e920d2bd03f4c0,14,29),(0x1d508506733321ecc,14,39),(0x121ee66bab21718f0,14,45),(0x19ebc2dd64bc769a,14,46),(0xcc4fdef8c7723498,14,52),(0x3191d9f73b563f90,16,18),(0x2125c61413364f00,16,35),(0x30a99a62bba4a78,16,44),(0x3744ab647fa4977c,16,53),(0x174a0d9a8a8450d8,17,24),(0x13cc6ec9209c5cfce,17,45),(0x67a45a76dd3eb588,18,24),(0x681b9d2c5577ec8,18,29),(0x7067f07b5ffebe94,18,36),(0xc081593deacb458,18,43),(0x821f35a10d790312,18,46),(0xb116ae9bbb30f78c,18,52),(0xa0894fe354b4b0c,20,35),(0x109812ac6f7ffd74,22,46),(0x12fec297afac225c,23,47),(0x244f8c7448ddbc76,24,45),(0xb3f9c5eaa5535170,24,46),(0x19e4548966925b764,24,47),(0x101d5e4b0f5ee954,24,49),(0x73fdd97258adf244,24,50),(0x2736a21931aa02964,24,52),(0x2245c2432eacefe,25,37),(0x109812ac6f7ffd74,29,35),(0x42de209cab6ee446,29,40),(0x431338eaa93fde,29,45),(0x965c781d6db7fc,30,31),(0x32d7a2e5c5de1fe,31,38),(0x4385ba5aa9bf48fc,31,39),(0x76525e0b4cd97a64,35,37),(0xa658003dd3668a4,36,38),(0x75783dd6fdb7bce,36,53),(0x1f24ba465b7edf9d,37,39),(0x24fd37b68f90a4a58,37,40),(0x82e15c3d57bc3bd,37,43),(0x36d6039eb114b3,37,44),(0x57ea2ed2e323867,37,51),(0x24ba97d17a71a58,38,38),(0x12d41ce3c5e9f83,38,43),(0x8a78be172071df,38,44),(0x2464ed66337edf0a,38,45),(0x3502e0dbb85f4e,38,51),(0x12aef8cc624d0a7e,38,52),(0x1133465753fa4e59,38,53),(0x2031e115e469f7c33,39,40),(0x6f19f8a08a2132,41,53),(0x55445af45a871c,43,43),(0x3704e612a48b82ff,43,45),(0x64594ddf4b75950,43,49),(0x23317818d2c6de7f,43,52),(0x1201fbcb33858d2,44,45),(0x11066d0c252493ab,44,49),(0x2e12948e40bbf4ad8,45,47),(0x2dba639986b1f849,45,50),(0x322312a91be9b4c6,46,53),(0x8ad35c8989c29a61,48,52),(0x18277f7d1bb69309,49,52),(0x20409afc50970179,50,52),(0x25680a3c55fd5515,50,53)]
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
theorem conclusion : AffineWireTree.Solves t509 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N509

namespace W113Vega13.C12.N510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2f9e89b1e9df8254ad6c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13102012802]⟩,⟨2,0x252cd963be8b14a0068a,0x1000110121100,[.raw 2 0x1fd775f 24 0x64356433012c042b50180a1728100a0f01e111012d020a04]⟩,⟨2,0x30d9859e54a1577bae82,0x1101001010021,[.raw 2 0x177ddfd 10 0x131012f012d06012702]⟩,⟨2,0x1cbfdaa0dbde7c2a8d0,0x101101010021,[.raw 2 0x375ddfd 19 0xa2d0a24011d011b0118011401120a0f012e02]⟩,⟨2,0x5145edefbb18f7c91c2,0x1010010000112,[.raw 2 0x1df7fd7 8 0x134020128020b04]⟩,⟨2,0x14e92d62acd8b1f2da54,0x2010010000111,[.raw 2 0x3df7fd5 8 0x13402012f020b04]⟩,⟨2,0x913285670410f560ca6,0x2010010001111,[.raw 2 0x3df7f55 10 0x1340203040132020b04]⟩,⟨2,0x89db0e3034d8887e5c,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020304013202]⟩,⟨2,0x1ea4024e2003311a9bec,0x1010010000211,[.raw 2 0x1df7ff5 13 0x13402012c19280126320b1909]⟩,⟨2,0x77619bf7448f3830714,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x132020133020304]⟩,⟨2,0x1111fea629a3d98d2160,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013302]⟩,⟨2,0xa12b447ea132b98a7e2,0x111001020011,[.raw 2 0x357dff5 24 0x12d020a0464356433012c042b50180a1728100a0f01e111]⟩,⟨2,0x28e288a07f6aa2922334,0x1001001010021,[.raw 2 0x1f7ddfd 12 0x1350130012d060127020b04]⟩,⟨2,0x12470acfc81f55ba0228,0x1111011000021,[.raw 2 0x1575ffd 33 0x134012d01250203083235322d042c012b3227322464220a200a1d141864037d17]⟩,⟨2,0x9689e5c2b9d59be70ce,0x101101111200,[.raw 2 0x375d57f 13 0x12c19280126320b1909013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t510.length) := [(0x536c0e6e3721e58c8e88,3,23),(0x129fd5fba2322e38aa14,3,26),(0x2199cb6bd475e8eed714,3,43),(0x3747fe0fe3ab31bb2464,7,22),(0x6c1cce856cbb171d562,7,42),(0x1bcac42ae001487f728c,13,22),(0x1fc28158fd5cb1dd1450,13,35),(0x9af10922bbc4eaec59b4,13,40),(0x66957e433228251aafda,13,45),(0x3046391adef3c16eec32,13,52),(0x5457330ef4aaaf36239c,14,24),(0x6b27eb761263eb4d0d04,14,39),(0x1a5354e7ae97198ad49c,16,18),(0x71e0ecef921934b7ae8,16,31),(0x7959cc09c4d4a70fba6,16,44),(0xd60d463fc3d0400f8596,17,45),(0x330d04500a15d035b57c,18,24),(0xe0d2bfed2f87935eb748,18,34),(0x1c3be00096b0757bb002,18,39),(0x572ca2b049957f62040,18,43),(0x3cd1a6531afefa72a9c2,18,46),(0x781c6f364e48014d0054,18,53),(0x18c79c74e1139fdd16f4,20,22),(0x6571c718a7ba99ffba60,20,35),(0x2b312af394a59d383bc6,20,40),(0xe8e215ce83055568726,21,37),(0x74c7bc18fbda2d0ca8fe,21,45),(0xc69a7fb3ce35f7254dc,22,24),(0x82c942cd3d860acc4a,22,46),(0x4f3fd8637b4b8da47a62,22,52),(0x3c78d6e094d2611b279c,22,53),(0x113b61c6069b110fcb8,23,23),(0x4f8422809749bee69d10,24,24),(0xde742ba59891079c310,24,25),(0x3d17b7a0fa4ce1a3818c,24,35),(0x228bf00a560c26c7c50,24,44),(0x1f5a3d83d485d4d0d126,24,46),(0x9c71827edef25e34e614,24,52),(0x11dd01601c8c8ebccbc84,24,53),(0x1b78b92a3b752d9be8da,26,52),(0x17bb80c23a70fbe153fe,27,53),(0x5954f1c83a60d4c0643a,28,39),(0x1bf111364e0cb3df3a2e,28,53),(0x36887b23c935557686e2,29,40),(0x1d68611402558f3fc46,29,43),(0x8dad81ef8ab6f68310,29,44),(0x300df8e606cd222d725c,29,45),(0x126a8030739a2d0c1f44,30,31),(0x363aad2fc9666b4331c,31,31),(0x1ad8e34b9af0a5884c8c,33,45),(0x182fed31ff08cfb31c6,35,41),(0x2b28f5ecf79a395eae0,36,44),(0x93becfc5672325764dae,37,40),(0xac05d1ba34f7749d29,37,42),(0xce359df37a415b28deb,37,43),(0x3adc19149e7a96b01be,37,44),(0xb80b4be81b84e7a40e,38,38),(0x85b7560b022160f3283,38,39),(0xc82a7adb76b8de5936,38,43),(0xa44a1d4ec48a476444,38,44),(0x4692a0324bb20705ab8,38,45),(0x6ed88ad9fa41ac243da,38,51),(0x15eed99f580c67e6d9122,39,40),(0x6b3320dd77cecf2b8c4,39,42),(0x72c748ae5dac9be01b0,41,52),(0x42b7b338a2f168f086,43,43),(0x1ddcfa9ffe078c685a5c,43,45),(0xa204d88385e46d98857,43,49),(0x13b1008d320c154b6694,43,52),(0x67881dd2128f097c661,43,53),(0x22e9c2f7c08790e910,44,44),(0x2c039fd4357130e5f2c,44,45),(0x5878cd8790dc4ad1cf8,44,49),(0x912be1b38195cc88cfd,44,52),(0x23b5b36a73d48ae1870a4,45,47),(0x9acf9ab119d11ec099e,45,53)]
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
theorem conclusion : AffineWireTree.Solves t510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N510

namespace W113Vega13.C12.N512
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t512.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xb4066d2594ab385c4c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13102012802]⟩,⟨2,0x1aca980d4faf7ab758,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0x11d069a8dca05960e8,0x110012001111,[.raw 2 0x35f7f55 8 0x133020304013202]⟩,⟨2,0x1567e4185bb7b3778e,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020304013202]⟩,⟨2,0x2a542ba72ff9f6a700,0x201101111000,[.raw 2 0x3f5d57f 6 0x13402013102]⟩,⟨2,0xbbabc26069ea58ef74,0x1101001010021,[.raw 2 0x177ddfd 10 0x131012f012d06012702]⟩,⟨2,0xc358ec5c8702bc054,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013102]⟩,⟨2,0x2cbdb9d2dcfe090acc,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x192f012b012a1907013502]⟩,⟨2,0x1f000d773a4994bb6,0x110210001110,[.raw 2 0x35f7f57 11 0x13502192f012b012a1907]⟩,⟨2,0x22f8347fb3814e3492,0x1010010201110,[.raw 2 0x1df7f57 11 0x12e021934012b012a1907]⟩,⟨2,0x220ac6387badd4ba4e,0x1010110121100,[.raw 2 0x1dd775f 35 0x4f132058a2e012c342b01291b26142101fa1f14170a15028e1402980f0ac619012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t512.length) := [(0x263aee64de35c9b0ae,3,43),(0x3a6fbb2a6e3f669e4a,7,51),(0x18405b87746bc558bc,11,44),(0x1c7944e67d839ce066,12,44),(0xbe0afed18ffedc24d6,13,40),(0x7c95bf58d5a944c682,13,45),(0x81ed0223b8c40e56a2,13,47),(0x958ed75d1457472e34,13,48),(0x119fc794e4a2889912,13,51),(0x188401adadc6c7de26,14,38),(0x8fd8a865dc6cdda76,14,43),(0xc02942a16d44f7c752,14,46),(0x71500d689068fae350,14,50),(0x18ce5e0e4d090bdc2d0,14,53),(0x86296d9a922f66d8ec,17,50),(0x10ee96e7aa5ad402420,18,34),(0x75e3b4de5236c1cd0,18,43),(0x2a65aa20862d5ceaa,18,44),(0x22c0971fc23eed20c0,18,50),(0x2201296f06006014ec,18,53),(0x80e2bddc35adeae152,21,45),(0xa0e789ccd1b381150,21,53),(0x8108892a86f4559cdc,22,46),(0x4abd4eac57228fac60,22,53),(0x341f65ef43666ba484,23,31),(0xab6be2585f02c857e,23,43),(0x74edda0ee0bbe06fa4,23,46),(0x1cd3beb4f4d85781384,24,46),(0x13dcc84eb39d63ec836,24,47),(0xe7f3b2adc1c01e8318,24,50),(0x3722334b4288debec4,25,31),(0x8127792ba6ad9cc3f8,25,45),(0x58f49d1927d2372794,25,47),(0x10bd891aa147459094e,25,48),(0x23190b4eee6cde2efc,27,46),(0x11b1ed932a90937389c,28,35),(0x11128f6051603636a1a,29,40),(0xbfb5fa3ea0828a828,29,51),(0x80997d3a170e2b5df8,31,48),(0x96599fbd7939e305f8,31,53),(0x1b31e5ae6d0b7837b8c,32,35),(0x8c2b0dba460fb19c0,32,38),(0x15c2abe9eb4262247b8,32,45),(0x2eca32c026f1feb7040,32,53),(0x616f0465afee2b787e,35,52),(0xc46879046869368e37,37,39),(0x1279ccbf5728d3ae4c3,37,40),(0xef4af22e86f20b7d2,37,43),(0x12be1385aae2f76d071,37,51),(0x2a82e12f71c35ae5,38,38),(0x3f164f64b95ba3ecd,38,43),(0xe1bfc52f96b79a33,38,44),(0x87a0a0027d4c67743,38,45),(0x1bf52f4f40c0e272fb,38,48),(0xfe074de990ac51da4,38,51),(0x1467bc65e1473ffbc1f,39,48),(0x11fec36a79d29669a7a,39,51),(0x925c8b24eacb2889d,42,46),(0x787c375df64464d1a,42,50),(0xe2ae951565efafd1,43,43),(0x330a5384b401bea5c1,43,45),(0x36d9ceaaa477c417c9,43,47),(0x7f15ced45d3d4b16cb,43,49),(0x7c16f618e43906b61,43,53),(0x22811a30ee48db5608,44,45),(0x64963f400d2cb7dd8e,44,49),(0xea2fa829034767521,44,50),(0xca51e69f68b5b8bd,44,53),(0xde31c1a302df27e500,45,45),(0x44c5f883eebb455818,45,46),(0x10f8a926c1bf51d824c,45,47),(0x3623973171f17e9f1b,46,53),(0x17e5f323d5a05478c10,48,48),(0x8f5d730ecc37abdcc3,48,51),(0xdb77723c9f67a47933,49,52),(0x2a0e56f8f11a812656,49,53),(0x1c44f100a69444786f,50,50),(0x527df9e2abd5d0bb9f,51,51)]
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
theorem conclusion : AffineWireTree.Solves t512 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N512

namespace W113Vega13.C12.N514
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t514
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t514.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xbfd9a404e45aca568,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13102012c192801261907]⟩,⟨2,0xc0853f8894a3e9188,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13102012802]⟩,⟨2,0x1177481f89a3b8318,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013402]⟩,⟨2,0x1ec03d983ecac24a8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013302]⟩,⟨2,0x2075be7a0a4dd9f78,0x101101210001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012e02]⟩,⟨2,0x4e4ae91b32fe7cc58,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1350201340131012706]⟩,⟨2,0x94905a5085ef989c8,0x1101001210001,[.raw 2 0x177ddfd 10 0x1350134013106012702]⟩,⟨2,0x17b7c93ffd59f80938,0x1101001010021,[.raw 2 0x177ddfd 10 0x131012f012d06012702]⟩,⟨2,0x4ec65ce61ad250b0,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13602013402]⟩,⟨2,0x2d8a2011dcd53f160,0x1010010201110,[.raw 2 0x1df7f57 11 0x12e021934012b012a1907]⟩,⟨2,0x57512847558a93d8,0x110110201110,[.raw 2 0x35d7f57 10 0x1340131012706013502]⟩,⟨2,0xa7dd2424feb6f1d0,0x1010110101120,[.raw 2 0x1dd775f 23 0x1936192e012c012932240a200a1714140a106413012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t514.length) := [(0x2023e8b5e3b1baa0,3,44),(0x5cc1ef2d81d68ac8,7,42),(0x16b76903843a67950,7,53),(0x3174d97f80136120a0,13,40),(0x38a72645309a1d608,13,48),(0x582c9aaa22cb536a8,13,53),(0x36cc1fe28a35daea2,14,54),(0x41e345f06d56ac2a0,16,18),(0x891a5396c50b83dc0,16,24),(0x7c58bf2ffafdd720,16,44),(0x4bab115b706f8f0c8,16,49),(0xd34562ae3dc230f0,18,34),(0x392f80f6d71e32520,18,43),(0x225c6c494b75c1d50,20,20),(0xb8c740f0373fb338,20,47),(0xbd3906bac0c7a5358,20,50),(0x2bd8baf1174b0c239a,20,54),(0x193c528629d6a4d48,21,37),(0x1b7927affe6e14f270,21,45),(0x21d78b02749aefcf0,21,54),(0x1b495c964abb4e338,22,47),(0x170b6b2f89f8d9730,22,54),(0x42e2f72173fa4d1a0,23,23),(0x1fe94291dfe18a24d0,23,45),(0xafdd6eef37526e418,23,50),(0x16ac19dc70899d9240,23,54),(0x42e2f72173fa4d1a0,24,32),(0x4251bb6d384a0958,24,43),(0xc764cf5c06aa5948,24,44),(0x47c9d559fad7812a0,24,46),(0x1dc12d9d5f5ec6c980,24,47),(0x4c592cbd31df0a1c98,24,50),(0x6ab1fea89bee3ac20,24,53),(0x363773327aab776260,24,54),(0x1510775b4953e00710,25,45),(0x204b6aabe514b43ba8,25,48),(0x57f2c14b394822b18,27,37),(0x673e04c6bf7bfd38,27,38),(0x3011c9e61f24a2d48,27,39),(0x1cea23f769917ac48,27,51),(0xd6324827238ebbf88,27,54),(0x107e977ab525205500,28,39),(0x1789f93f962876b40,28,46),(0x5c6010c019e6aab8,29,44),(0xa211300b4947a3a00,29,45),(0x112dc26ce3ff8dfbe8,29,48),(0x5c944fb732911d860,29,51),(0x5e98e330158974d98,31,37),(0x51505b1c654b5c2c8,31,51),(0x179b30c14d057428d0,32,52),(0x2ad8a6ec74a0eff1e0,33,45),(0x2c826814a98a51298,36,43),(0xd717b14cde5b9d1d0,37,39),(0x22cf5e9ca00f18a294,37,40),(0xa5202c47007c6620,37,42),(0x412704f12f9851e84,37,43),(0x10b8bdc85cfe93468,37,44),(0x40d6a33272581504,38,38),(0x3f1a240f5736b0530,38,39),(0x788b8c26b446d69c,38,43),(0x129c7822461f20b8,38,44),(0xa7f0fa272c4f2aeb4,38,45),(0x52e60c9b8088304b4,38,48),(0x4be353acc6685fdf8,38,51),(0x1c2825dfac3ac6a68,38,54),(0x3c0393ee1a02ffe5b4,39,48),(0x81ba48829bd3a74,43,43),(0xb0a19de795b085e44,43,45),(0xaeb26fbff60b80b14,43,49),(0xe31b51b244a933f4,43,50),(0x815bf46d8e696e7ad,43,54),(0x4ebae27a9bae8d3c8,44,45),(0x6b82e00ff8491b3a8,44,49),(0x12da0dda4f3476d74,44,54),(0x23f9c03ede391828b8,45,47),(0x1668bceefb980f848,46,48),(0x8fc8149836a306f70,47,48),(0x1700ca3cbeca0043ec,48,50),(0x41fd3c209f9880b113,48,54)]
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
theorem conclusion : AffineWireTree.Solves t514 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N514

namespace W113Vega13.C12.N516
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t516
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t516.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x10fa9a541621352ce0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013302]⟩,⟨2,0x50b3eb569187f53250,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13102012802]⟩,⟨2,0x87d282573f25fbba60,0x1101001010021,[.raw 2 0x177ddfd 10 0x131012f012d06012702]⟩,⟨2,0x3da6d4253ee704d018,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13102012c192801261907]⟩,⟨2,0x2cd0742cce5576ef0,0x1101001210001,[.raw 2 0x177ddfd 10 0x1350134013106012702]⟩,⟨2,0x18e0e3fecea842ae98,0x101101210001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012e02]⟩,⟨2,0x1d8fa3b424057fb484,0x1001110110200,[.raw 2 0x1f575ff 21 0x32c032b022a02290226192532187d0f0137020304]⟩,⟨2,0xef2b4fbdfaefef9bc,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013702]⟩,⟨2,0x1c0d2320d9154b3b78,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1350201340131012706]⟩,⟨2,0x15971d528147fe5d0,0x110110201110,[.raw 2 0x35d7f57 10 0x1340131012706013502]⟩,⟨2,0xd23a4fdcd6833a32,0x101001011021,[.raw 2 0x377dd7d 12 0x12d02030401320131012706]⟩,⟨2,0x2c35776fb826c08dee,0x101001020011,[.raw 2 0x377dff5 35 0x12d0204f132058a2e012c342b01291b26142101fa1f14170a15028e1402980f0ac619]⟩,⟨2,0x1732864089335e0520,0x1010010201110,[.raw 2 0x1df7f57 11 0x12e021934012b012a1907]⟩,⟨2,0x2cac09e67e1c53df0,0x110001001211,[.raw 2 0x35fdf75 21 0x137020304032c032b022a02290226192532187d0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t516.length) := [(0x1145b80e78908605940,3,22),(0x6525eb24f076eb9a90,3,25),(0x162a57915073fdbc76,3,41),(0x1dcb1c67f06c4e8a80,3,43),(0x1cf8c76e4b31a790be,3,44),(0x100884a5c59a75dbea8,7,55),(0x1060cb3ebd2ef53f758,13,40),(0x7150d2f6a772a251e8,13,48),(0x161ad6a574843f8900,13,53),(0x11c14e526ad2fd7810,13,55),(0x492694bab1ec150b0,16,16),(0x253cbc9255b8b77a0,16,18),(0x3a298aba9565a427e0,16,49),(0x84f46345729fd08cfa,16,52),(0x7b4c96c2723c31f766,16,54),(0x359d9f1b9c4bcc53b0,16,55),(0x3b160f3210ec194f58,17,45),(0x9ed7dbccf7b17c21d0,18,36),(0x12850a42069cf3b9f8,18,43),(0x8b3a5bae06cd87c708,18,46),(0x562e40529f84398d8,18,54),(0x952d3c20e5546b298,21,45),(0x12575cb31b4ac0ad30,22,47),(0x1485c882449cbfd1d0,23,23),(0x38e2c15b8719042418,23,45),(0x5d17d76dd64dcab10,23,53),(0x4079a96b70fb25f40,24,43),(0x147721db0efc29188,24,44),(0xf994eabbc114653640,24,46),(0x103323fcfa0edb03dc0,24,47),(0x24e6e6a1d125d48d90,24,49),(0x15860ad5b2b4fe0e3a8,24,50),(0x11de73f06f5701da40,25,37),(0x14496419bbb1b3fd38,25,40),(0x1061569bf67c6044c00,25,45),(0xe15816b108c15e8028,25,48),(0x1dd6dfb1d23247b460,28,39),(0x1256caaaf0d5085878,29,40),(0x335232a6b7fc80788,29,43),(0x147721db0efc29188,29,44),(0xa8529d6532d472ba50,29,45),(0x135c3a6efb25c97ff0,29,53),(0x376bfab6776ac2f890,30,37),(0x745a878889bcbaf778,30,52),(0x3e77dd1cbcb5d4a950,30,55),(0x7be7dc5fe0f1d6660,31,31),(0x4188c9357380406070,31,51),(0x84e43f635137983db8,32,45),(0x64c746c3b5a67e2e98,32,52),(0x743a83456a4e58c8b8,35,37),(0x1571bec0d2880d10bd0,37,39),(0x594ce104cf3a126ee4,37,40),(0xd630c74340cda16b0,37,43),(0x37050643c1b74abc40,37,51),(0x48de0b0b4a0af578,37,55),(0x177fcff3cd2242390,38,38),(0x6bd448e1efc638038,38,39),(0x26395d83c917179c8,38,43),(0x44ea84124a08614c,38,44),(0x2674bedd007e07be39,38,45),(0x206394ab505a95ae0c,38,48),(0xc311190b7325b8c40,38,51),(0x1d4738b0793aeaab4a0,39,48),(0xfc2680e98f1dfa8dec,39,55),(0xa80d28de7d059fdb4,41,53),(0x2dccaac3b00d6010,43,43),(0x1e9547aef7252db489,43,45),(0x48176dd7d9a36c0b84,43,49),(0x8d7f171fb155f1dac,43,52),(0x1370cd82f15ac10758,44,45),(0xd4aabff13cda1afac,44,47),(0x3efbedcbd2a3909b28,44,49),(0x126eba8f8994c26c691,45,47),(0xd1e9cf7b20ecbd794b,45,50),(0x9ad90bf004e8ea380c,46,48),(0xdedb8a715470a4b020,48,48),(0x3d2c2a64f37b2e2ea0,48,50),(0x1b63519c8585ddf5730,54,55)]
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
theorem conclusion : AffineWireTree.Solves t516 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N516

namespace W113Vega13.C12.N517
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t517
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t517.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x39010219251105bef218,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13102012802]⟩,⟨2,0xfd433af7e84fe5efc18,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0x109159b418a870be372e,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x132020133020304]⟩,⟨2,0xd3b9720c4e30b553f1c,0x2001101111000,[.raw 2 0x3f5d57f 6 0x12f02013102]⟩,⟨2,0x59f2e231d7203e9e372,0x201101111000,[.raw 2 0x3f5d57f 6 0x13402013102]⟩,⟨2,0x4f7e1820e14936810274,0x1101001010021,[.raw 2 0x177ddfd 10 0x131012f012d06012702]⟩,⟨2,0x141f1e894988ae2d1436,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13702013302]⟩,⟨2,0x6f09c62521b1e4cc954,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1350201340131012706]⟩,⟨2,0x6be99dd3dbfbd14c75a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0x241a38bf84a6c8a1d90,0x110012001111,[.raw 2 0x35f7f55 8 0x133020304013202]⟩,⟨2,0x1012e876ef8f231b823e,0x101001020011,[.raw 2 0x377dff5 35 0x12d0204f132058a2e012c342b01291b26142101fa1f14170a15028e1402980f0ac619]⟩,⟨2,0x1a5261a84eaf1c5808,0x1010110101120,[.raw 2 0x1dd775f 28 0x1962e012c012901fa24142114170a15461414100a0f02de15012d02]⟩,⟨2,0xfb184d81291886edb8e,0x1010010201110,[.raw 2 0x1df7f57 11 0x12e021934012b012a1907]⟩,⟨2,0x61674dfd77c1f8147c6,0x1010110120100,[.raw 2 0x1dd77df 17 0x19321931012b19270126190b012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t517.length) := [(0x6960c7331083e3f61b48,3,13),(0x297109f0b805d75040e,3,38),(0x1884734fec7205a387b6,3,43),(0xadd988b37679a25e154,3,44),(0xa9206bff70fc53e516e,10,38),(0x24db42d52d22f34234e2,12,44),(0x14aa96c22e42a96edc94c,12,55),(0xbcf3e2a2e208ff43d2a,13,47),(0x40f00e650325249fe278,13,48),(0x1af7a484079fb83c8f94,14,55),(0x78e067abd66ff3c0cf0,16,16),(0x387b0e62f10122609f30,16,34),(0x3e61a0faf83e374212ac,16,52),(0x182349f68e82bf87b2b0,16,54),(0x28f795c1b75aec605178,18,36),(0x891e33de30f7f2d9d12,18,43),(0x29cdb138b6750c68ec,18,44),(0x72659d25d8afe7e5c9cc,18,46),(0x24f623b10e71ddb20b0e,18,54),(0x54698e2a020de95b3546,18,55),(0x381444ce8feb0e1905bc,22,46),(0x198b841a34a48742ed4,23,23),(0x2150ba373e4550b8b33e,23,45),(0x19115c22f910ce6b4dc,23,47),(0x46e30f93f6b585cd902,23,53),(0x95049ae8fe64ca8bf4c0,24,46),(0x11091672975a5af7c6a2,24,49),(0xb764fca85675034ae49a,24,50),(0x8030f68d79803f2d690,25,31),(0x7585708608add5f910aa,25,45),(0x6d80980193067ff7be30,25,48),(0x2bbf56cb99bea67db750,25,53),(0x43f572fa440b7b1201f8,27,46),(0x31136d31689c086f3660,28,35),(0x169b44f303ef6a2a9cec,28,45),(0x9e8e54303c95f4383ec,28,46),(0x31bf8a1893b50eb1fd10,28,51),(0x866e1f05d7e94a158748,29,40),(0x1948aabf4fab38f8544,29,43),(0x5fb7b820250eaa356466,29,45),(0xbd68219caa22fa5a2ac,29,53),(0x258c676c11cbf458c1c,31,37),(0x1ec5cf72fe945095c20c,31,39),(0x1db6f700edbf01e22cc6,31,40),(0x6112241f8ae8b33bca6c,31,51),(0x833ce24bdb4c1a85b8b4,31,55),(0x555d4f69f143ec8959bc,32,45),(0x30f2c22ef8ec84d4aa2a,32,49),(0x510f4b1d78ac4492ccd2,32,52),(0x20977b660bba19d67806,32,54),(0x3fdcca41839b5227512,33,55),(0xa2cbc71d17c539bf1157,37,39),(0x28b0d29024429292fe2,37,43),(0x201b5a9633d058a4df3e,37,51),(0x9a4859901a44381577,38,38),(0x1587a7db9b63bee4c18,38,43),(0x8b8f575148cad37caf,38,44),(0x10c5f7cce84a4a229cbf,38,45),(0x4fbb42cde58a4b4629,38,46),(0x129312537b36a757c4bb,38,48),(0xbab80ae07057c530ce1,38,51),(0xd4b58b8e0f49b08e4afb,39,48),(0x4f5774100f39756e6e3,41,53),(0x250effd8e28745df4ce,42,54),(0xbfc6a89f5720c7a88d2,43,45),(0x9cb7bd7f3679d02c01c,43,47),(0x145cd856e9859ae73a7,43,48),(0x2c8b3d63c2f47e7e5025,43,49),(0x1132cc44717d9acefc6f,43,55),(0x142d1575abe087ab37b5,44,45),(0x1cdf29315e0b769b96e7,44,49),(0x70f65c868f12c8275f1a,45,53),(0x118cce836aa7b1df44c3,46,48),(0xa8a6f749fcea90206a1c,47,55),(0x5f655b090588c70ef861,48,48),(0xe2fb07bd8dc0d0136650,53,55)]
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
theorem conclusion : AffineWireTree.Solves t517 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N517

namespace W113Vega13.C12.N518
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t518
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t518.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x64435d1d48147b64290,0x2001100111000,[.raw 2 0x3f5f57f 8 0x133020131020604]⟩,⟨2,0xb01c82165c245359b8a,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13302492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x200b397a61774c3485ba,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13302032c032b022a022902261925321f7d0f]⟩,⟨2,0x15a4eb17cb5a15fbd23e,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13102012802]⟩,⟨2,0x46e7642a902b33464f0,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102012f02]⟩,⟨2,0x3d297cbf06974c8f372,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020304013202]⟩,⟨2,0x1edb89d1ed4f22c7f150,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x304dadba7e558d19f18,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013102]⟩,⟨2,0x62c1ec948471f888ff6,0x1101000020011,[.raw 2 0x177fff5 17 0x1330131012d06012b1927012632061909]⟩,⟨2,0x244dbaebbad51d14d28,0x1101000010021,[.raw 2 0x177fdfd 12 0x1330131012d060127020604]⟩,⟨2,0xdea1652a3cc4adf988,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0x54dbc4a1baf787eb20,0x110211000111,[.raw 2 0x35f5fd5 19 0x32c032b022a022902261925321f7d0f013302]⟩,⟨2,0x840c9915a3aa595e254,0x2110011000111,[.raw 2 0x35f5fd5 8 0x131020604013302]⟩,⟨2,0x2607455e1aff668be42,0x1010100121100,[.raw 2 0x1ddf75f 36 0x48d33048d30192f02932e0b2b012a03f4240a2102b6200a0f03f40c06a017012d020704]⟩,⟨2,0x6da9c443b35712405ce,0x101011020011,[.raw 2 0x3775ff5 36 0x12d020704048d33048d30192f02932e0b2b012a03f4240a2102b6200a0f03f40c06a017]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t518.length) := [(0x828bf7b69970144e090,3,25),(0xa3d21105c08320a821e,3,41),(0x299dc0b14efadd2ea4e,3,44),(0xd8c0cf8361c4cbb29704,11,32),(0x341b7756feeafff8c80,13,14),(0x12391d3e736fa6ada4b4,13,22),(0x1681968c708f35828a26,13,40),(0x4edd6a80e2687c477c8,13,43),(0x49cc6bbc0ab0068d654,14,25),(0xf19ecd52cab291b72e,14,38),(0x1db35f97c980a15cd56,14,39),(0x35a9253d6dd7845fd6,14,44),(0x4870237550a9bb46d46,14,46),(0x17b5ab9370f74410f64,15,43),(0x90ad101b3ef62160184,16,18),(0x17d5d01c8639da6dc9e,16,43),(0x4a73111d1e5a94eef72,17,51),(0x281cc71dea8f3c9c0c4,18,30),(0x5bbad814b72001a7194,18,43),(0x5550ee066ffb1a4a8a42,18,46),(0x25387223fca7d4a03202,18,51),(0x45ffd39e235d82fbe25c,19,45),(0x10bb53867b567975b304,20,50),(0x8ad93cb3016ff995948,21,29),(0x19313581d8cc3c8dbd0e,21,45),(0xf063c7e1e1a4b130d0,22,43),(0x328a3e95376e925eaaec,22,46),(0xb4a4ac593027fba230c,22,50),(0x528f6061fdbf8ec3b28,23,25),(0x7ce8ec665854421534,23,46),(0x1c5edf39af76d9a42606,23,50),(0x3684ff323e67d1b7b7c2,23,51),(0x11ca43e60087b4e618a,24,43),(0x24baebd53d2457fcfe32,24,46),(0x31e9006aef9060b554ee,24,50),(0x73b2c9fd680cc8e3690,25,31),(0x21efe8e667270e65b152,25,45),(0x8038cab896b884a7f52,25,48),(0x6f6ebeacf671f39f4c,26,43),(0x2809f63920b0fb433946,26,46),(0xca05e5da1126002aa04,27,35),(0x44d54dfdd0e002be03ac,27,37),(0x4b34ea92624db8d048e,27,43),(0x11d585db179e439833c,28,35),(0x57fb0b84d0fc7a56c4,28,43),(0x4037549608d95e5e3a4c,30,31),(0x255c9ebfed7419f1b84,31,32),(0x39c7791e36a1bfafe3a,31,43),(0x3a717976668d6d18eaa,31,46),(0xd4d2b2e19eed62d4cf8,32,32),(0x623ef7ef35198f7da8,32,38),(0x1a33ff41b9b933c821b8,32,45),(0x2286ddcdc028d86ac3e8,33,35),(0x46da8cbb9f76b52411e,33,45),(0x45ff3c56856e718c34c,35,38),(0x619ab3e50e11ddcf700,35,41),(0xc05cf0fadc7769fd072,35,42),(0x1df83c71034a546f3e,38,38),(0x45145805ab4de81298,38,43),(0x38b17f36fb6dd6660c,38,44),(0x9e27e708b216a4d8eeb,38,45),(0x90618d57c63d7f76458,38,46),(0x996318f6e9e26121bda,38,48),(0x57106100640e81b7527,38,50),(0xb3390e59ad61e184414,39,42),(0x299f6b05c9d6ccb297f,41,45),(0xfdd2e351c8e2d9a263,42,45),(0x478469fb7fdb1ea98d0,42,51),(0x1300c097e04dabec9ce,43,49),(0x8234c1cbb2b26bb20ab,44,45),(0x495b7e08ada0e61b11f,44,48),(0xb8ee6d30ad289f9ae6a,44,49),(0x7eca860f4e96bb544cd,44,51),(0x4a1d985d80babd79b4d,48,48)]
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
theorem conclusion : AffineWireTree.Solves t518 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N518

namespace W113Vega13.C12.N520
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t520.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x59ad1f5980da7c8a82,0x2101111000,[.raw 2 0x3fdd57f 8 0x131020130020b04]⟩,⟨2,0x7ac950e0f632c51e14,0x102101111000,[.raw 2 0x37dd57f 8 0x131020b04013002]⟩,⟨2,0xd78e65949d954d02cc,0x1112010000111,[.raw 2 0x15f7fd5 8 0x130020b04013102]⟩,⟨2,0x1c9bfb6f80858317a0,0x1110210000111,[.raw 2 0x15f7fd5 13 0x1932012b012a320c1909013102]⟩,⟨2,0xe76e0cc1c71237b5c4,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x885ba2704fb7282dc,0x110210000111,[.raw 2 0x35f7fd5 11 0x1932012b012a1907012f02]⟩,⟨2,0x42f693d5f3ce04898,0x1101001020011,[.raw 2 0x177dff5 13 0x12d020c04012b192701261907]⟩,⟨2,0xc1baa54845d584398,0x101101210001,[.raw 2 0x375ddfd 13 0x1931012b012a320b1909012e02]⟩,⟨2,0xaa9791939bf343250,0x1001001110021,[.raw 2 0x1f7d5fd 15 0x192f192e192d012b012a190b013202]⟩,⟨2,0x6aa8b17c825b7c582a,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x192f012b012a1907013202]⟩,⟨2,0xe0edc5e22e41e7892,0x110210001110,[.raw 2 0x35f7f57 11 0x13202192f012b012a1907]⟩,⟨2,0x20ae24b3147709fe20,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020b04]⟩,⟨2,0x3e20ada5defb765368,0x1010110101120,[.raw 2 0x1dd775f 28 0x1962e012c012901fa24142114170a15461414100a0f02de15012d02]⟩,⟨2,0x4be7629da9fe1cb35e,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0x1ab06162862dce8992,0x1010110121100,[.raw 2 0x1dd775f 30 0x1962e012c0c2b01290c2601fa24142114170a1546141e0f02de17012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t520.length) := [(0xaf7a784878bf45812,6,38),(0x2af3d11e3af0cf819bc,11,16),(0x18ad7b8faf944c84b3c,11,32),(0x261a2187619362969c,11,44),(0x3b8797b181442908174,12,24),(0x8a08ca276494668398,12,44),(0x11069db3e780a0ac320,13,14),(0x4b930316d457b49f28,13,31),(0x2d2d92b68ec23ed2cc,13,43),(0xa0e4a1d891af77949e,13,45),(0x3f631f242302cb2d24,14,25),(0x3f631f242302cb2d24,14,32),(0x1a24964266ebb22a3c,14,36),(0x22fbf038c80d7530c4,14,38),(0x2326c59e681a55616e,14,43),(0x12877b451ecd235fdc,14,44),(0x12aa614a368c93e3e90,14,46),(0x2181aa6e48fd165e48,15,43),(0xac4493df15f277468,16,16),(0xb4d000052e6a3b75a4,16,18),(0xd03b720863d16fa6d8,16,34),(0x195c8fac2ae6c2b9bd8,16,35),(0x8cf44b26f44db2f4,16,43),(0x5c6a20daeb49cdd3e4,17,37),(0x26662a127d149e5390,17,43),(0x4bca9f823fac298e6,17,44),(0xea65146b158c48708,18,43),(0x6d3c46f944ca5019c,21,43),(0x214429a7610e5fd8734,21,48),(0x129092a874eb2b80098,21,50),(0x185477ddca1a0213ac6,22,37),(0x1736901f3e218332a2,22,43),(0x16f542b93f58a72e5da,22,46),(0x12a9c12e65e52cefe98,23,36),(0x13a6b6b6ee6d30ad26,23,37),(0x36d64596a5bbc5b85a,23,48),(0x307127b4359f6310724,23,49),(0x3379a383e4bc4e7d1b8,24,46),(0x10a43f7e6aa3a2e50ba,24,47),(0x5e77c3dc896da1c6f2,25,48),(0xa79527e6ac64f4ea,26,43),(0x7aebda89326682c964,27,36),(0x19c687ad4c146c177a,27,46),(0x4b884d0c54f0ec7af8,27,49),(0x381a998ad3ec10b288,29,49),(0xb4b13f6ca057acffbc,31,37),(0x786511814a8f83244,31,46),(0x2091ab5ee2f5d511dd6,31,50),(0x8c8a754dfe7999816,32,42),(0x2cee0acf3c53d576c,32,43),(0x3cce841b17aee4f5104,32,50),(0x13a6b6b6ee6d30ad26,33,37),(0x6a15bcfd2cec13594,33,43),(0x17be0320b4474997c,34,42),(0x7ed19412d89f8cfb8,36,38),(0x17161b03203196eb22,36,42),(0x2f3239c85cb786354f,37,38),(0x23770b9a8a666a794,37,42),(0x24684ce0bbbc4c54af,37,44),(0x139f474a16ca0c917,38,38),(0x80fff9af19f16e79,38,43),(0x2a7af80d42a04ce5c,38,44),(0x267c1d81363a57e601,38,45),(0x85988cfab5bc524f0,38,49),(0xf2219c315a682cf93,42,46),(0x1403b61ebf6f08165d,42,48),(0x10c1441bba38fbc399,43,46),(0x15a2d9a02cdfbae4a,44,44),(0x25de9f9edf93363665,44,45),(0xb352e11178fce8d474,45,45),(0x5879e92f5d2d53a5636,46,50),(0x138bb3d415978dbca55,47,47)]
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
theorem conclusion : AffineWireTree.Solves t520 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N520

namespace W113Vega13.C12.N522
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t522.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x89149027d7c24832e0,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13302032c032b022a022902261925321f7d0f]⟩,⟨2,0x13c34e85df5cbbb6c40,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0x11f40312ebc2fd95750,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13302492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x10ef47f2e5811640f8,0x2101111000,[.raw 2 0x3fdd57f 8 0x131020130020b04]⟩,⟨2,0x5c4a19a842f2fd0f28,0x102101111000,[.raw 2 0x37dd57f 8 0x131020b04013002]⟩,⟨2,0x1956c7c776a18188228,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x3edb8ef7f9d300c238,0x1112010000111,[.raw 2 0x15f7fd5 8 0x130020b04013102]⟩,⟨2,0x2b39ff1af21cb7a7b8,0x1201111000,[.raw 2 0x3f7d57f 10 0x1310201300224020b06]⟩,⟨2,0x691634317a6ff5d790,0x101201111000,[.raw 2 0x377d57f 10 0x131020b040130022404]⟩,⟨2,0x7cb38f47504f30d1c0,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1300224020b06013102]⟩,⟨2,0x1b76ae96cc152feb68,0x1110010020111,[.raw 2 0x15f7fd5 28 0x102c202b032a1e211e1a01a01001be0f01a00e01be0d06eb13013102]⟩,⟨2,0x28b8305cabf55b78e0,0x1010110101120,[.raw 2 0x1dd775f 28 0x1962e012c012901fa24142114170a15461414100a0f02de15012d02]⟩,⟨2,0x47174f756a06d1bd28,0x10110121100,[.raw 2 0x3dd775f 13 0x12b192701261907012d020c04]⟩,⟨2,0x1d420821a249400d98,0x110011020111,[.raw 2 0x35f5fd5 27 0x102c332b032a13261e2102de1e1e1a01a00e01be0d06eb13013302]⟩,⟨2,0x15ea4dc748cdc643e8,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013302]⟩,⟨2,0x445897bed6490cc9f8,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0x5bc3f5f97374a068,0x100101111020,[.raw 2 0x37dd57f 14 0x131012e012d0224020b0a013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t522.length) := [(0x8b17277089afaf5aa0,3,41),(0x5134f11d6135ea6a70,11,44),(0x1a58bd99b54c08b13e0,13,14),(0x4ad6df8d8eaa81a610,13,26),(0x87dfac6e2c655c800,13,31),(0x744a9a8eb392422d8,13,38),(0x501dcbc04b1f63f9d4,13,43),(0x5a6d5d03b0380e1580,14,25),(0x22bc03a314a9269ba0,14,30),(0x1f995deccba35a1bcc,14,43),(0x1cee9104e5a5e4de60,14,44),(0x18ddca9dca59da16cf8,14,46),(0x21cdf4050dfb9522290,15,16),(0x2a8f5d37c7f5652d70,15,22),(0xd941ae5aff84263a60,16,16),(0x42dd3f7611b9ff26c0,16,35),(0x66efd2013b479a838,16,43),(0x18a109dd41ec0f77c8,16,44),(0x354b08eb67230298a2,18,43),(0x23a3fc56f9880d364d0,18,46),(0x1520cfa643341dabf50,19,45),(0x729b8673a34ca7312,20,43),(0x1c642840356a1fe7e08,21,48),(0x7b11880a4e8cbbfd10,22,36),(0x20f9c81b316a0892f8,22,38),(0xc69fc1feaf839b140,22,44),(0x252d7549c6f7e042508,22,46),(0x2b2e55c3b4beb7350,24,41),(0x1ebcdf53717c793726,24,43),(0x1087045b86a739a9c0,24,44),(0x265a8fbdfe15613b018,24,46),(0x3be2adfb8aa9e4f3580,24,50),(0xd18ac3d9799a4502c8,25,45),(0xb9cfc038e932c52918,25,48),(0x9d42aa5d3c6e904ab0,25,51),(0x186d4c285e30b4ef0,26,38),(0x163291ad6b1688d35e,26,43),(0x952dc8ecb6735beb70,27,30),(0x96761f54ef972e8b20,27,32),(0x4c7bcb1396b5363e908,27,37),(0x2512598122cf6e9c0,27,43),(0x16f99832c6cb01dbd8,27,44),(0x254db3f7f04cbc03300,27,46),(0x13f1416b4004a0b1a8,27,50),(0x4630f810d5751ac0,28,38),(0x2b1edcbba117cf9230,29,35),(0xc547e8a6635b41e28,29,38),(0x6583bd789e3dad908,29,44),(0x429bb7b406fd6adfd0,29,49),(0x7daa2962e4f8ed2678,29,50),(0xe8bef15b5d6f688dc0,30,31),(0x64e92f609aaa2fc920,31,31),(0x8f2b6578bef76fc80,31,32),(0x1673054800a72e2600,31,38),(0x2fe8db76e01adc16f2,31,43),(0xa0ba52e64f34e4210,31,44),(0x24748b2a052a833a6a0,32,45),(0x33819b7759955eae3c,33,43),(0x9dc402db62f13f9758,33,45),(0x58a28fc03c5a977610,35,41),(0x6db3f87528d733e2c,38,38),(0x68755604e753de15b,38,43),(0x422f6d191d29a356c,38,44),(0x5e6713c124197fa9a4,38,45),(0x54eb05cd0052bdfcd0,38,49),(0x11d95b358680c5e928,41,45),(0x127496ee8cdc9893b8,41,48),(0x6be4978e7d4b5d603,42,43),(0x1d4d8d57e7cedf1424,42,48),(0x5dbe41b44ff3f56504,42,49),(0x44a6ed4008e0e36064,44,45),(0x1175f86e5de27f7370,44,48),(0xda202afe874fa4470,44,51)]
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
theorem conclusion : AffineWireTree.Solves t522 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N522

namespace W113Vega13.C12.N523
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t523
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t523.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x29734b1dae6b9c8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013302]⟩,⟨2,0x3a36d6a8ed2f43a,0x1112010000111,[.raw 2 0x15f7fd5 8 0x130020b04013102]⟩,⟨2,0x2f77196ba9fddb6,0x101101210001,[.raw 2 0x375ddfd 13 0x1931012b012a320b1909012e02]⟩,⟨2,0x16aaf68df01956,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013102]⟩,⟨2,0x631e8a97b2f4348,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x19c749aead97384,0x1102111000,[.raw 2 0x3f5f57f 8 0x131020133020c04]⟩,⟨2,0x10c56d620d5463e,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1300224020b06013102]⟩,⟨2,0x1139beac88b37ac,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0xd6c5654658c102,0x1010110101120,[.raw 2 0x1dd775f 28 0x1962e012c012901fa24142114170a15461414100a0f02de15012d02]⟩,⟨2,0x265dbfbd7e1ded2,0x1010110121100,[.raw 2 0x1dd775f 30 0x1962e012c0c2b01290c2601fa24142114170a1546141e0f02de17012d02]⟩,⟨2,0x9ce0a49e03b5e0,0x101001010021,[.raw 2 0x377ddfd 28 0x12d0201962e012c012901fa24142114170a15461414100a0f02de15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t523.length) := [(0x132fcb0beba8c28,3,16),(0x9a149105724abd4,3,18),(0xad457892ff43cd0,3,20),(0x5d51b63ba81d4f4,3,22),(0x1ddff9ee93c8e64,3,25),(0x19991c28b234ff4,3,41),(0x3fe4a67465b7058,7,14),(0xab02ee2a82023c,7,31),(0x55552819cc8c9c,7,38),(0xe66b6ba14a6e9fc,11,15),(0xa017794f53bc27c,11,16),(0xe97d5bcf7233004,11,32),(0x30cc02eaa3221f4,11,43),(0x5014b62a1d0997c,11,44),(0xf115f037e4e1244,12,24),(0x2528d9bcd328188,13,14),(0x128c9e486d011b0,13,24),(0x9753af74283638,13,43),(0x4652e789df09c2e,13,45),(0x16098b1ef0db31c,14,24),(0x90e46822166ade,14,43),(0x5e023f82b0ff122,14,45),(0x53cd9d344ad1b4,15,43),(0x20f698c3697ac24,16,18),(0x68b5ec5713105f2,17,45),(0x8f4b7b38a683b0,18,23),(0xce66f857acd0a5c,18,36),(0x12569162c718c9e,18,43),(0x403fc1eb3c5a956,18,45),(0x902158f33f3d562,18,46),(0x36ac9b36599e404,18,49),(0xc0954e383ce7c2,21,48),(0x1fc9622624f2248,22,36),(0x3ec602453fb148c,22,37),(0x481392eb5497184,23,49),(0xd16894f35e9de24,24,36),(0x10207c1c6b4f7c,24,38),(0x4bfa9a37afe0c,24,43),(0x1ba50227e1505c,24,44),(0x12525b15bc79aa2c,24,46),(0x3a86948415bfc72,24,47),(0x15423a4b3747856a,24,50),(0x286187cee96cf60,24,51),(0x57dd2bf67155f0,25,45),(0xaa1f32f17707c0,27,31),(0x293e34c2cc71ae,27,38),(0x1085ae67d09796,27,43),(0x6bd263d0d4f01c6,27,51),(0x37910a801021cd8,28,37),(0x339dd6677250c4,29,43),(0x21873ed2c259fc,29,44),(0x5581771541011e,29,50),(0x966de9b9eccbf90,29,51),(0xab02ee2a82023c,31,34),(0xbb9c3d1e0272e6,31,37),(0x76b8894d4302f0,31,38),(0xbbbaa265374550,31,39),(0x629edbb84bdaf8,31,43),(0x37c57236310c554,31,51),(0x202bcaa2d16f100,36,44),(0x5ea2aa953c60d42,36,45),(0xffff08098ea119,37,42),(0x6c2b75615764f3,37,43),(0xd4cd7fa1e81502,37,51),(0xf7b4f85c14da9,38,38),(0xd4fbf7098c87f,38,43),(0x71cb9ecec5a0c,38,44),(0x123d91f4b3572c2,38,48),(0x46ceeaf019900,43,43),(0x14f95c9e3bde587,43,48),(0x147116da8621528,44,48),(0xd09bae80fdcb04f,45,47),(0x2ccd35257eddd5b5,45,50),(0x2c0598b8affd7410,46,48),(0x6bba0e1200601c1,47,48),(0x11460e579038dc70,48,48),(0xe9b672984f968b1,48,49),(0x4221e20c3c054a4,48,50),(0x112aabd33286315b,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 83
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
theorem conclusion : AffineWireTree.Solves t523 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N523

namespace W113Vega13.C12.N527
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t527.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xe1d21d14a3dbc0cf5a,0x2001100111000,[.raw 2 0x3f5f57f 32 0x1330278307d2e052b01fa2402210220021f041902120210020f019a0e028419]⟩,⟨2,0x5607f7066b6bc1dde2,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13302032c032b022a022902261925321f7d0f]⟩,⟨2,0x9069a55129e4cc9436,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13302492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x11410864703457d944e,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x12e2cca650e4bbc1a8,0x101001010021,[.raw 2 0x377ddfd 28 0x12d0201962e012c012901fa24142114170a15461414100a0f02de15]⟩,⟨2,0x52d80675acaa57023a,0x1000110121100,[.raw 2 0x1fd775f 27 0x6430642e012c042b01c82450180a170a0f280e01e113012d020a04]⟩,⟨2,0x5e7a7cdb36cd61b806,0x100101010021,[.raw 2 0x37dddfd 10 0x12d022404012e020904]⟩,⟨2,0x1b8bda0a0ae87583b0,0x100101210001,[.raw 2 0x37dddfd 13 0x1930012b012a1907012e020904]⟩,⟨2,0x12a414de29a12427982,0x100101121000,[.raw 2 0x37dd77f 27 0x13002102c332b032a13261e211e1a02de1401a00e01be0d06eb13]⟩,⟨2,0x383c1472d7a8c339dc,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013302]⟩,⟨2,0x1fe124fbbc2aa57438,0x110211000111,[.raw 2 0x35f5fd5 19 0x32c032b022a022902261925321f7d0f013302]⟩,⟨2,0x46a6fc1333bf714766,0x10110121100,[.raw 2 0x3dd775f 13 0x12b192701261907012d020c04]⟩,⟨2,0x3204727a8ca9bc3dac,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0x41b6cf590434e17dec,0x1011010020111,[.raw 2 0x1d77fd5 27 0x102c332b032a13261e211e1a02de1401a00e01be0d06eb13013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t527.length) := [(0x2dd96c627749eb4a7e,3,41),(0x78b5e89e63fdafff52,11,44),(0x1911a583b783426d30,13,13),(0x23fd91b0cfad2823150,13,14),(0x15b642e23fe663cda8,13,18),(0xac87ec0cd720f8b40,13,25),(0xb0788bac26c6bd8fb4,13,32),(0x2336f3fc1348c99bc2,13,43),(0x7f0f395d414dc428,13,48),(0x7f703036e5cad674e4,14,30),(0x3d7df802803b0fd1080,14,35),(0xcf161c15cca2fcd6,14,44),(0x382d2f9af4fe9133b8,14,45),(0x96db549bbe57774fc,15,15),(0x5161a3d50b4a751be8,15,16),(0x772418db16cdfe18e8,15,31),(0x86dd56eebd3d8d938,15,43),(0x29abe14854eed0710c6,15,46),(0xc81121eaf05aa88e1a,15,48),(0x14bb815a7be309588e0,15,49),(0x2a5042d09da764846c,16,31),(0x8a7961d8ddd881c3c,16,43),(0x17bbf996f5754a384,16,44),(0xc54224972a307b92e2,16,46),(0x210e52bcb0f0d70e31e,16,49),(0x74bc971f74cd42da4,17,38),(0x12c22853ad97776420,17,43),(0x8bd015669b6694cc6,17,44),(0x3e86102114cfd97cc,18,38),(0x16e6c873defa7acee4,18,43),(0x14468cd2bf2b5cacc0,19,45),(0x4d582debb61e056c8c,20,21),(0x37a0a45e40d3968090,20,46),(0x6f679f154a070fb450,21,24),(0xa1745babb475629d54,21,27),(0x302049bad4be5b1c14,21,29),(0x2264c97510705e8b05c,22,46),(0x1c60cbd99e3ef9ed474,23,34),(0x1860a9d0e8bc639e5ce,23,45),(0x44dc49b132cc315734,24,25),(0x2f6f0357ed2a8eef98,24,32),(0x1e283d15622d052f80,24,38),(0x56f1d34b5b4c73794,24,42),(0x295445ece0e4f95e8c,25,29),(0x295456bd4e517014b8,26,43),(0x21bacd393f13da978b4,26,46),(0x91269e60cae96c618,27,32),(0x53ce6456c4db97450,27,43),(0x1ccd2aced3bae9743c8,28,36),(0xbb2036babe622303a,28,43),(0x3e08714a798734460,29,31),(0xb9970c7ef49804fb64,29,32),(0x17920302ab6abb13300,30,31),(0x1807fba31ca467834,31,32),(0x2dc26bf7f28045540e,31,43),(0x2740f645b9a0acb18,32,38),(0x80c0d6a6fcf3cdfaa,33,43),(0x6faa471146bf7922c8,33,45),(0x15134c3011b45f3420,33,48),(0x338c2bcce336214a2c,35,42),(0x220552bdb84149b6b,38,42),(0x33b671ffec348c422,38,43),(0x9014be1fe2b9851,38,44),(0x64bc6842a930bf4f,38,51),(0x7316d0123fa3aef444,39,42),(0x1700902020c2f4429,41,43),(0x312c6c246835629f09,41,45),(0x7ca808457c95860b3,41,48),(0x2d95fb535f61affd7,41,49),(0x39814b79c9d182fb61,41,51),(0x282a82dcbd6e536f4,42,43),(0xa2006bb10491a1130,42,45),(0xd0f4cf803600aaa90,42,46),(0x3aa8f78b544985378,42,51),(0x8848948e1640c932,44,44),(0xc60e60e646d3e59df,44,45),(0x287fb83272cc6405ab,44,50),(0x132bed8dcc6a3ab2e0,44,51)]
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
theorem conclusion : AffineWireTree.Solves t527 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N527

namespace W113Vega13.C12.N528
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t528.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3318105f15ecb4b56,0x101101210001,[.raw 2 0x375ddfd 30 0x4b314b30322d042c062b052a1928642532233222141c141801c819012e02]⟩,⟨2,0x312b8fd4efaa8603c,0x101001010021,[.raw 2 0x377ddfd 28 0x12d0201962e012c012901fa24142114170a15461414100a0f02de15]⟩,⟨2,0x113eed1af5a3d8630,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x268339d89ba716cc0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013302]⟩,⟨2,0x416e51ae44de0c58,0x100101211000,[.raw 2 0x37ddd7f 19 0x13002032c032b022a02290226192532167d0f]⟩,⟨2,0x48beef5ea13cdea2,0x1000110121100,[.raw 2 0x1fd775f 27 0x6430642e012c042b01c82450180a170a0f280e01e113012d020a04]⟩,⟨2,0xa54f84fd0ad67082,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0x76aa63f063ae9132,0x1011010200111,[.raw 2 0x1d77fd5 19 0x32c032b022a02290226192532167d0f013002]⟩,⟨2,0x9228b6f72a56968e,0x1010110121100,[.raw 2 0x1dd775f 30 0x1962e012c0c2b01290c2601fa24142114170a1546141e0f02de17012d02]⟩,⟨2,0x292d22d101d17ea0,0x1010110101120,[.raw 2 0x1dd775f 28 0x1962e012c012901fa24142114170a15461414100a0f02de15012d02]⟩,⟨2,0x7d45d11a85701992,0x100101121000,[.raw 2 0x37dd77f 27 0x13002102c332b032a13261e211e1a02de1401a00e01be0d06eb13]⟩,⟨2,0x471ca8d2ff0802da,0x1011010020111,[.raw 2 0x1d77fd5 27 0x102c332b032a13261e211e1a02de1401a00e01be0d06eb13013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t528.length) := [(0x41831662e3be7af0,7,44),(0x853d38b507ef87d1e0,9,47),(0x47554ecfda15ae2e,11,44),(0xa182716caf04e63ba,11,50),(0x40506688b8def214,12,16),(0x21459cf704034ab210,12,50),(0xe6d14a8f5aba03a0,13,14),(0x1b9dcc072945cc6c8,13,35),(0x38c2d9885e3e9c0,13,43),(0x427352a4fee4ab0a,13,48),(0xf028d88f5e6a91ba,13,49),(0x1bb4bd06ef8c2066,13,50),(0xf18f13a08933e924,14,16),(0x31a8a527f0405e498,14,24),(0x3b996f07af0c9bb2,14,43),(0xb7bdfbd2a24aa0a06,14,45),(0x1e40e0387f5d0edae,14,49),(0x1676fcd6ea787116,15,43),(0x876f6aa5ef64791c,15,50),(0x400093d2264ca7a8,16,46),(0x8f266df21a2fa0d0c,16,48),(0x7df0e8387972ed6e,18,43),(0xf28d49aebea2a1fc,21,45),(0x6757265e03b2ecec,23,24),(0x2737d9b902c09fd80,23,34),(0x2776783b29d6938c2,23,48),(0x645b8aa003c09f174,24,35),(0x1725e98bf7fad8a,24,44),(0x26c8ada1e85f54f52,24,46),(0x70538e5fc305b70a,24,47),(0x11177575f4e971c4a,24,48),(0x3b27160157b1711ce,24,51),(0x1a5a5a78887d1ed0,25,35),(0x3db070a6ffafcde6,26,43),(0x412b0fe4a83ce28c,27,43),(0xcc9f101078a003c,27,44),(0x73689a09284eb838a,27,51),(0x1c6ff12216bbab4c,28,43),(0x10ef65a69c8c894c4,28,45),(0x2a26b85f3ec6d058,29,32),(0x1e31a770e04623a80,29,35),(0x38eea082b6400898,29,40),(0xbb20bb5f947be1f8,29,45),(0x30722c6b66b10044,29,49),(0x5f9660ca5260a1d32,29,51),(0x1a5a5a78887d1ed0,31,34),(0x39206484ce30bb44,31,43),(0xb0463fde5dceb4a,32,45),(0x6fa01fc930c7f3660,34,36),(0x1170f91d20bab37824,34,46),(0xdac740603a075df0,34,47),(0x74a46648de35f3b70,35,45),(0x6db3acba97d62cbe,36,38),(0x483e0db90dbab3a0,36,44),(0x13c7fc2c478f70d764,36,49),(0x7a714a7a91875f9fa,37,40),(0x1ec4f377d3cd8995,37,44),(0x1ba4cee339b9a2dbdf,37,51),(0x4185ce2889bda7b,38,38),(0x12114238a29bb4e9,38,43),(0x15ab40c359a3281,38,44),(0xb6a25d369b3b3408,38,51),(0x34660aea1eacea0,43,43),(0x227f3a39565536329,43,45),(0x1942b5509c28593,43,49),(0xaa6d50c8672b384,43,51),(0x28a7ff24a778d15,44,44),(0x8e758248326abf07,44,48),(0xd792d829c1ca7fd2,44,51),(0x8c45dc89a61ee6643,45,47),(0x352c06ac6f7a88ecf,45,48),(0x128f13de81d72ad333,46,46),(0xf1c2770e107ce783a,46,49),(0x103332c9b051b00a13,46,50),(0x37dc0a2a454102bd8,47,47),(0x216eb79ace0ee18ed,47,49),(0x10fb1a37e1c2c741a4,48,48),(0xc9149dd543196c004,48,49),(0x24b7545ec95ba5de40,48,50),(0x1d6f47adcd2829ac58,49,51)]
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
theorem conclusion : AffineWireTree.Solves t528 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N528

namespace W113Vega13.C12.N530
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t530
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t530.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3fb1de39aea4cf521d50,0x1101101010021,[.raw 2 0x175ddfd 13 0x1931012c0129320c1909013202]⟩,⟨2,0x9b56617092d4eaf65cb4,0x1102111000,[.raw 2 0x3f5f57f 39 0x13301320131012f020978307d2e052b01fa2402210220021f041902120210020f019a0e028419]⟩,⟨2,0x3c43804714cb08c32858,0x101001010021,[.raw 2 0x377ddfd 28 0x12d0201962e012c012901fa24142114170a15461414100a0f02de15]⟩,⟨2,0x19fd69ff91208e80b234,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1fdc0d001b7aecb37532,0x1110012000111,[.raw 2 0x15f7fd5 39 0x78307d2e052b01fa2402210220021f041902120210020f019a0e028419013301320131012f0209]⟩,⟨2,0x1df205b16cd6912fb46c,0x101001020011,[.raw 2 0x377dff5 30 0x12d0201962e012c0c2b01290c2601fa24142114170a1546141e0f02de17]⟩,⟨2,0xd14ecb225b807718ed2,0x1100101210001,[.raw 2 0x17dddfd 15 0x1930012b012a320c19090132020904]⟩,⟨2,0x257fd7ea547de4f1e208,0x1001101210001,[.raw 2 0x1f5ddfd 13 0x192f012b012a19070132020b04]⟩,⟨2,0x15bfd6a2c4c108cab87c,0x1110012001111,[.raw 2 0x15f7f55 25 0x2d312d30642e022b161f02120211260e020d5a0c6415013302]⟩,⟨2,0x21f9eabbd36e8f9ce8d2,0x100101211000,[.raw 2 0x37ddd7f 19 0x13002032c032b022a02290226192532167d0f]⟩,⟨2,0x2aa58bc5b0d9c25398b4,0x1110010201111,[.raw 2 0x15f7f55 27 0x3c30032b14230220041f021a1c16041222101c0e020d5517013302]⟩,⟨2,0x1cb316012a2606c5980a,0x1000110121100,[.raw 2 0x1fd775f 27 0x6430642e012c042b01c82450180a170a0f280e01e113012d020a04]⟩,⟨2,0x53e532f801f2f673678,0x1101100211001,[.raw 2 0x175fd7d 27 0x1310222020c0637333c321930192e012b3c2402200219220e3c13]⟩,⟨2,0x201c550afb4b0491b702,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0x40210a8ff362d42500d2,0x1010110101120,[.raw 2 0x1dd775f 28 0x1962e012c012901fa24142114170a15461414100a0f02de15012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t530.length) := [(0x10750e5cd4af345e7312,7,38),(0x5c41c28bb5224a9bf6,12,44),(0xd6df7af1608758261cc8,13,14),(0xe7b2ac4952413dd85e4,13,43),(0x34425e07e48d4163d50,13,44),(0x19127b1b89fc6be3e474,13,45),(0xc421c6cdfd84fd2321c,14,20),(0x380db4c8698c209b7674,14,29),(0x201cb8f870e6941d6c10,14,31),(0x11bb7611d1165489fe6e,14,38),(0x1e9fa725c30b8d25e76a,14,43),(0x196a5f2b00e60d08b1ee,14,44),(0x3a59e647743ae50c756,15,43),(0xf1a29deb8007ca2f3f08,15,48),(0x4d958e5b1097c241f9d8,16,16),(0x54b93e660b9aa3891ec,16,18),(0x7122e16c3441f90428c8,16,32),(0x468956a84ec11f74d38c,16,35),(0x76b1087b3c3eabfb4dc,16,43),(0x66ed341c4d0902106ba,16,46),(0x37bcc121dc7a4b3aa858,17,24),(0x1cd48ccba89ab750bce,17,37),(0x9f8232644fde25eba58,17,43),(0x2dc713b9ebeadea40d90,17,48),(0xd3cf1bff1d0298d6cce,17,51),(0x40223171f22b82dd5180,18,24),(0x186f47549d4cddbbe2c,18,43),(0x950728fc3588bab89dc,19,43),(0x3b88286b326ab0b0280a,19,48),(0x57ff52372b005aced2fc,21,24),(0xa618a24b2921a725100e,21,37),(0xbcdab8fb94046a9adcc,21,49),(0x1fb30ebdb8d0d8232714,22,22),(0x5307c3de2fdb1d34d058,22,34),(0x58c09fa3ab3d7b49fd0c,22,50),(0x2b0b08839801c7d356e4,24,32),(0x31420ff529b5f53d1ce,24,38),(0x15d58312417d19510720,24,43),(0x25b1af90af5593d7a884a,24,46),(0x28c0dfdbf57a9980f29c,24,48),(0x120924a0949aa1fd4df4,25,34),(0x13e89dea916698f5179c,25,45),(0x45ea70cc26a48284a642,25,49),(0x3698db4165c37bf57db0,25,51),(0x9fd785e8350e0e31eee4,27,36),(0x53929c5433200230990,27,38),(0x77d02e5a5d266ccd6002,27,46),(0x16761a58912dd4203c39a,28,50),(0x7950442acd3b39f88cb4,28,51),(0x1a96ae077d1c25087bc,29,29),(0x62c7c9a5747c130dff3c,29,32),(0x5e3858f60b884f2c166,29,43),(0x2d7d888d649af6ee4a38,29,46),(0xa21025d3df2b49c864,29,47),(0x20dc64702d290aaceb058,31,36),(0x7a36722272d2122881a,31,38),(0x10247b89794c881a5e,31,43),(0x1ed4e61909e2ee7c1f712,32,49),(0x8ceab16d08dca9afd06,33,43),(0x12dc47bc792966d4c78,35,41),(0x1fc96c4a90932e3ae5de,36,42),(0xe574630be993462595e,36,43),(0x29240fd277a5ca0f8266,37,44),(0x66b8120a68d299cf30,38,38),(0x373eb7152a371974ab,38,44),(0x169c295f2090f63afa1,38,50),(0x88ce40012f4f1297378,38,51),(0x6ae645f3e7228606fb1,41,45),(0x88f295e4e9fd361743,41,48),(0x17413307162d67fc5854,41,49),(0x6a3ffadb399e425575,43,43),(0x1fabe0e476893bca811,44,44),(0x13c021316fd0306951d1,44,48),(0x3d76421f4b0f81ae7bee,45,47),(0x2599925faee094862d86,47,49),(0x1d484fdd617f191e934bd,51,51)]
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
theorem conclusion : AffineWireTree.Solves t530 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N530

namespace W113Vega13.C12.N533
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t533
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t533.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xef465ed7cec680,0x1101101010021,[.raw 2 0x175ddfd 13 0x1931012c0129320c1909013202]⟩,⟨2,0x15bba80a760d26a,0x1101101012001,[.raw 2 0x175ddfd 8 0x131020c04013202]⟩,⟨2,0xcb4a44bdf90fca,0x1001101211000,[.raw 2 0x1f5dd7f 35 0x12f0203c23503903203a92d012c232b192a012903c2230a1e0a1601aa105a0e06eb19]⟩,⟨2,0xe33ac11905cdc,0x101101010021,[.raw 2 0x375ddfd 11 0x1931012c01291907012e02]⟩,⟨2,0x2c55ff6a65a0c2a,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x25635f630e49dc8,0x100101211000,[.raw 2 0x37ddd7f 19 0x13002032c032b022a02290226192532167d0f]⟩,⟨2,0x679f22a4dd5496,0x110010200111,[.raw 2 0x35f7fd5 35 0x3c23503903203a92d012c232b192a012903c2230a1e0a1601aa105a0e06eb19012f02]⟩,⟨2,0x3e122c23d9ac2,0x1000110121100,[.raw 2 0x1fd775f 36 0x323301963001962e022c072b012a032602de240a190182180a17280e02f719012d020a04]⟩,⟨2,0x832305028c0ea8,0x1011010200111,[.raw 2 0x1d77fd5 19 0x32c032b022a02290226192532167d0f013002]⟩,⟨2,0x9cfca9b3457f8,0x1010110101120,[.raw 2 0x1dd775f 28 0x1962e012c012901fa24142114170a15461414100a0f02de15012d02]⟩,⟨2,0xb1558f5732371c,0x1001110121000,[.raw 2 0x1f5777f 25 0x134021930322e192d022c042b01290a211e200a1d280e7d15]⟩,⟨2,0x757fa05c6e0bee,0x1010110121100,[.raw 2 0x1dd775f 30 0x1962e012c0c2b01290c2601fa24142114170a1546141e0f02de17012d02]⟩,⟨2,0x8a8ec7e62b1cb4,0x1210110101100,[.raw 2 0x1dd775f 8 0x135020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t533.length) := [(0x15a94c52b5f31606,6,37),(0x1d674381879d10cc,6,49),(0x109a4a7fec561b0,12,24),(0x11b88e006f3ae310,12,50),(0x85c210a5648c7e6,12,52),(0x54ffd55c74a8ce,13,43),(0x1e5b4486ab2b8be,13,49),(0x289a2e737e3685c,14,24),(0x8db7ce9606db28,14,27),(0x2f65b91fd1324a8,14,29),(0x33e89508c1d195e,14,37),(0x7caa1c2857ba50,14,38),(0x996c5b23835738,14,43),(0x5f0658fb503dcc,14,44),(0x6ea01203c9bb40c,14,45),(0x564a07358001b64,14,47),(0x567f223b1d33aae,14,48),(0x57483a6ad83a760,14,50),(0xc9480d511f494,16,43),(0x2e344f103282ac,17,43),(0x8db7b1820f0326,18,43),(0x5637be25b5da8,18,44),(0x33e5abad8f3aa,19,44),(0xf01bfa8f2b6ee,20,43),(0x1abc6e5e363fdc,24,24),(0x4fccf9a48d398a8,24,35),(0x1104623b8c85cc,24,38),(0x48aa963b6ea3ae,24,43),(0xd040c0d307240c,24,46),(0x8701238d475e18e,24,47),(0x12d355a38a10be,27,43),(0x227eb3e2b17560,29,29),(0x12d3241f1f7ee80,29,32),(0x262ddaf393144,29,42),(0xd052ef6bf6eee,29,43),(0x2cd102687a2b6,29,44),(0x4dac14c5fafb260,29,47),(0x15af5bad766c91e,29,49),(0xb19c05634814448,31,37),(0x2b8da05e32fe90,31,43),(0x5d5a38117f6bf0,31,44),(0x5eaaec05f524356,31,49),(0x4e406c1a78059e,33,43),(0x260355ca8d41e2,33,44),(0x130801897901bb6,34,50),(0x7e2258e4cebb204,35,52),(0x8c0536a52ba706,36,38),(0x89ab2748dd59c4,36,44),(0x10f847cad66d9e66,36,45),(0x1c1e976818f3ec36,36,48),(0x4a88ee8a96e6284,36,49),(0x2205754309d54ad8,36,53),(0x4cc153e93a1c054,37,47),(0x63b9ee84bd507f,37,49),(0x232f601e96a57,38,38),(0x3450a15a47f5f,38,43),(0x119922e8b98e5,38,44),(0x103595262481c84,38,48),(0x37a2101e5994e1,38,49),(0x16a165442ea38b,38,53),(0x387d74e37faa9,41,43),(0x412eac1c7b3f,41,44),(0xb3e448b31ef9,42,44),(0x54d47a6d98ad76,42,50),(0x781bc5837fc74f,44,47),(0x9811967a90a1c2,44,48),(0x198fec61dfa325ba,45,48),(0x1c9983787210080,46,53),(0x1294012f5adccb3,47,52),(0xe7f3d1f89dcaf0a,48,48),(0xadc2f27a9ddedac,48,49),(0x44ef15634aa0473,48,51),(0xa7e0667a7b2a866,48,53),(0x991c5108cfdc1d9,49,50),(0x5e314946f0fb2f6,50,51),(0x8cf046d02cfa94f,50,53),(0xd5965e519b2d2dc,51,51),(0x195bd1404f74b9b,51,53),(0xd429334cdc839,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 82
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
theorem conclusion : AffineWireTree.Solves t533 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N533

namespace W113Vega13.C12.N534
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t534
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t534.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x75dd9009a5862fc9c,0x1101101010021,[.raw 2 0x175ddfd 23 0x7d357d31032c012b022a022919251e10140f7d13013202]⟩,⟨2,0x220da3ba4d5b2b5be8,0x1101101012001,[.raw 2 0x175ddfd 8 0x131020c04013202]⟩,⟨2,0x512a06ec753c7b2bc,0x101101012001,[.raw 2 0x375ddfd 6 0x13102012e02]⟩,⟨2,0xe46312ec81cf9ad74,0x1001101210001,[.raw 2 0x1f5ddfd 13 0x192f012b012a19070132020b04]⟩,⟨2,0x208ca97a0825373c70,0x101101010021,[.raw 2 0x375ddfd 11 0x1931012c01291907012e02]⟩,⟨2,0x275fb06d29c0336380,0x100101211000,[.raw 2 0x37ddd7f 19 0x13002032c032b022a02290226192532167d0f]⟩,⟨2,0x23f34699c371d9d038,0x1101001010021,[.raw 2 0x177ddfd 8 0x135020b04012702]⟩,⟨2,0x5244d08630e89f89c,0x1001101211000,[.raw 2 0x1f5dd7f 13 0x12f021932012b012a320b1909]⟩,⟨2,0x29a8bc0324fcec2f7c,0x1011010200111,[.raw 2 0x1d77fd5 19 0x32c032b022a02290226192532167d0f013002]⟩,⟨2,0x1726b587da33262748,0x1000110121100,[.raw 2 0x1fd775f 36 0x323301963001962e022c072b012a032602de240a190182180a17280e02f719012d020a04]⟩,⟨2,0xd06b7c7321e6ae68,0x1011010020111,[.raw 2 0x1d77fd5 27 0x102c332b032913261e211e1a02de1401be0e01a00d06eb13013002]⟩,⟨2,0x1792026c4f0e863c40,0x1001110121000,[.raw 2 0x1f5777f 36 0x1340201e13501e13301af3201af2d102c172b0e291e2102c020141f141d01d20e079d19]⟩,⟨2,0x35e1b96283614098,0x1010110121100,[.raw 2 0x1dd775f 30 0x1962e012c0c2b01290c2601fa24142114170a1546141e0f02de17012d02]⟩,⟨2,0xe204490f3230e3d40,0x110110101120,[.raw 2 0x35d775f 23 0x2d321430192d012b021e0a1c121b0a1826105f13013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t534.length) := [(0x5516987eb1bd5e83cd4,9,53),(0x14ffeaccc1c58f354d4,11,48),(0x10bfb2ed4a17cff40,13,14),(0x2118c7370a4af6a7c,13,43),(0x17b88a4c8eb99c2edc,13,49),(0x158953edc004decca0,14,25),(0x1a9850593678cf9670,14,26),(0x899f659ea18930fe0,14,38),(0xba6aec2e6331beeb8,14,43),(0x69e4c3f2b3ed4dbc4,14,44),(0x2daceeb6d52fb99a90,14,45),(0x9f5f57ebfb732afa38,14,47),(0xc5bea82a6ac284c432,14,48),(0x5280b59c807e25f20,14,52),(0x313877a10099b324c0,14,53),(0x24697c5beb6f72ef0,15,43),(0x3b5b4bf5880f091f4,16,43),(0xa00738b65afea61e0,18,43),(0x1b24f15aadf423fe28,18,52),(0x357940912e4c1bb9e4,20,50),(0x850b8e420d124c2b8,23,24),(0x201eb16490db6dbe04,23,37),(0x6e69b0a21f8fd5e38,23,43),(0x20dec0126b5f4f9308,24,24),(0x7fb15406a010b1a698,24,35),(0x3d93e2205782e0ad0,24,38),(0xd4d81589cf0e5d50,24,43),(0x10276021e5e27944c0,24,46),(0xc1dc52670fc4844bf4,24,48),(0x612ce39d04b5e8a2d8,24,50),(0x5ef3b460fc9b239178,24,53),(0x1dfd553826210f58a8,25,49),(0x3441f6f1c652e47150,29,32),(0x16bb72f5e221c549d0,29,37),(0x3fa14afce6c1ce04c,29,43),(0x2d1c2bc68ef6b84604,29,53),(0x140ce504b69910ea014,31,37),(0x4070da68ca6d23934,31,43),(0x7084afe3522177f8c,31,44),(0xd3c4e4e03262a54180,31,49),(0x2fece2b1b1e9eacf8,32,44),(0x5559b5e199475bed8,33,43),(0x74eee02b2770c5e70,34,50),(0x714d35de00cb5d331c,34,53),(0xfb0a6df4678071638,35,51),(0x583dcae5ce1bafdc34,35,52),(0x1634000845569335d0,36,38),(0x3ae27432d11c35ca6c,36,44),(0x8c8df832b3057970cc,36,45),(0x14ced9c5a3a8e0d903a,36,48),(0x14b53e63d0dd73e8584,36,49),(0xcf0dd2cbfd4cd5f46,37,37),(0x91351fd2b0bcd6e4,37,41),(0x12855e2864bc0e922,37,42),(0x8d03b5583488e73d7,37,48),(0x329d8cc5805c88f6,38,38),(0x6efdf938f8bdde9e,38,42),(0x7102d39be87972c0,38,43),(0x314cdc570909ac7a,38,44),(0xe856b55685b365688,38,48),(0xe7859dee329b4d018,38,49),(0x261ada250bc145ff8,38,51),(0x17908efe2696991c,42,43),(0x8edcd887b12e844da,42,50),(0x11438af443d731346,42,52),(0x4be5032d7e224d2cc,42,53),(0x85cd3baea6d74ad88,43,53),(0x8dd4f2d96ce26e955,44,48),(0x6a2f49b0b7ecc9418,44,49),(0x3d9dd5804aec8f206,44,51),(0xadafff28fd3de337f6,45,53),(0x25cebecb5f4f314fa93,48,48),(0xf3ee9e5cdf994e5217,48,49),(0x7cd0f2470fa9146f00,49,50),(0x66ab95be4c03b3b310,49,53),(0x12e1649728ee794698a,50,51),(0x12b59c4a09c059c3556,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t534 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N534

namespace W113Vega13.C12.N535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x30e32f43bd1ad928064eb4,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x153b03af1c7861bec95984,0x101001020011,[.raw 2 0x377dff5 30 0x12d0201962e012c0c2b01290c2601fa24142114170a1546141e0f02de17]⟩,⟨2,0x1693122b06dc7faded127c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020134020704]⟩,⟨2,0x189497628c904375b27a60,0x101101012001,[.raw 2 0x375ddfd 6 0x13102012e02]⟩,⟨2,0x338ad004d97573d460d40,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020704012f02]⟩,⟨2,0x1cdd8f86ae9987df0b68e0,0x1110111200,[.raw 2 0x3f5757f 23 0x2d321430192d012b021e0a1c121b30185f110134020c04]⟩,⟨2,0x4a6ad211c1c831519865c,0x1001101210001,[.raw 2 0x1f5ddfd 13 0x192f012b012a19070132020b04]⟩,⟨2,0x1ed92df51c7f7bc947eb58,0x111001020011,[.raw 2 0x357dff5 36 0x12d020a04323301963001962e022c072b012a032602de240a190182180a17280e02f719]⟩,⟨2,0x1ace1f66fbd7dda377996c,0x1100101010021,[.raw 2 0x17dddfd 12 0x12d0224020c060132020904]⟩,⟨2,0xc170310c0ff25bfa98554,0x1010110101120,[.raw 2 0x1dd775f 28 0x1962e012c012901fa24142114170a15461414100a0f02de15012d02]⟩,⟨2,0x382fa3f5efff85f5c5c58,0x1000110121100,[.raw 2 0x1fd775f 36 0x323301963001962e022c072b012a032602de240a190182180a17280e02f719012d020a04]⟩,⟨2,0x155fe2f232d07e566f4c18,0x1010110121100,[.raw 2 0x1dd775f 30 0x1962e012c0c2b01290c2601fa24142114170a1546141e0f02de17012d02]⟩,⟨2,0x755e17237c1db11887cdc,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0x85eebbde666057e88c2d8,0x1110001000211,[.raw 2 0x15fdff5 23 0x134020c042d321430192d012b021e0a1c121b30185f11]⟩,⟨2,0x2ad183f061207dfe0225ec,0x110001000211,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x3ff2232ef5ae80f10a948,0x1000110111200,[.raw 2 0x1fd757f 36 0x323301963001962e022c072b012a032602de240a190182180a17280e02f7190134020904]⟩,⟨2,0x70ca03cb1775464ff40d4,0x1010010201110,[.raw 2 0x1df7f57 30 0x12e02193419314b304b2d012c042b052a192832253222141c1e1801af19]⟩,⟨2,0xc5c3b8e901aafb5059c30,0x110010200111,[.raw 2 0x35f7fd5 13 0x1932012b012a320b1909012f02]⟩,⟨2,0x1a8f4bb3046ca76062d628,0x100101121000,[.raw 2 0x37dd77f 27 0x13002102c332b032a13261e211e1a02de1401a00e01be0d06eb13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t535.length) := [(0x3faeb7ac115465787bae4,7,38),(0x73d93ebadc8713b7be0f8,11,44),(0x1bdfa76dd3d99b5cd6f5a0,12,44),(0x205c8f3c9b7a28942ac680,13,14),(0x26c6b91de145eccf77518,13,43),(0x59ca12de2d7a078485ed8,13,45),(0x68d5b94805c513bf4e204,13,50),(0x138869076212b094c8d9c4,13,51),(0xaaa0596766f1f519149ec,14,43),(0x5aea0a7d862b60a0d0ccb0,14,50),(0x3946438687fcbf01e63dc,15,15),(0x626b0d7ba4f9f3a0ee9ba,15,43),(0x51333c36a5148efc1aac34,15,48),(0x1e24c567f46b767cdfd14,15,50),(0x20c1bc030d9dcec42576d4,15,51),(0x319f9113611b6b4d702f9c,16,16),(0x4ae1c6ef8e07c4c92d8e6,16,43),(0x98eaf93096d074cff6de1c,16,48),(0x27f84e5f00b76410ddd124,16,50),(0x7244a8bcea91e760f8f8,17,43),(0x553314d98d486410beb70,17,48),(0x7d063937b2f3f9f2f4aec,18,43),(0xf56fec0880b31f2a47e0,19,43),(0x1846e46b3f6f6022e0cb0,20,20),(0x3a01e353104beab86583c8,21,34),(0x652ed8b241a059b28a1184,21,37),(0x85f04cd61cf7a70c2be88,22,22),(0x5a8f05837ef254940c2020,22,46),(0x1583b967273029b4b6b900,22,50),(0x9eadf1502e043d6097d0c0,23,34),(0x626d8de5db02d91f76420,24,24),(0x57fd32734c1f48711a5ac,24,38),(0x7738be891dd85bf1624e0,24,44),(0xc24535d7fe5541857caf8,25,34),(0x9573a1eefdcf4bf619e458,25,45),(0x88b5fc05f4c2f84d9579bc,25,49),(0x551cd557b9a72875f657dc,27,50),(0x36f95b4e47365ca890180,28,29),(0x17aadebe136718da704668,29,29),(0x5669f47e516a8c70e21a8,29,32),(0x2eeeb87eeda0eba006a418,29,47),(0x2cf7d61bd267516a2478ac,29,52),(0x19a9f6b2c4308388bed300,30,49),(0x264dadedc3cdd98b6b6858,30,52),(0xad92374375f667edf31c64,31,37),(0x2571ccfb1ec34a70110c0,31,43),(0xa7d42c20fe24cdd7c6bc4,31,48),(0x6ec75daaa2032f4ddd6610,31,49),(0x2bdde680ec9c0a220946d0,31,50),(0x119302a0f55c4e86eaf6230,31,52),(0x41b26d66812bb5e14714c,32,43),(0x70e3bdaef043943bd92bcc,32,49),(0x1e31236b84829ee613eb8c,32,52),(0x3db1641750f6c1dbeca49c,33,49),(0x23c9d70f4e4c343967d3c,34,41),(0xb547c36897c92808aca20,34,44),(0xcff089437546cd6a5c964,37,38),(0xd9bde0e381a8fe3e0a46a,37,44),(0x16d19a7a698a0be7f939,38,38),(0x2459d9654b93e286d23d,38,43),(0x1b8189f4e1a1958e5d3f0,38,49),(0x1a83a40fc4130921235ca,38,50),(0x45575309b4c9fc0d57edc,41,49),(0x105212dfea3219f42bf258,41,52),(0x54bed68e53c6b8195de76,42,48),(0xac805c4948eee7783d26,42,50),(0x33ab17cd01975e0c86c6,42,52),(0x1c0910431ee099cbc31e,43,48),(0x2763e1de3b6ebdf32b90,44,44),(0x12928be4791b36302b1d2,44,48),(0x7c1bc57f16c5a2b4b65d4,44,49),(0x171045ee47a4fc9ab1be24,44,52),(0x54447b73886037f116d476,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N535

namespace W113Vega13.C12.N539
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t539
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t539.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x4487a61cd706b1eba0,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402012f02]⟩,⟨2,0xf23cbf78b6964837d0,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x31ebe33f37035cb6e0,0x1210010000111,[.raw 2 0x1df7fd5 8 0x134020130020904]⟩,⟨2,0x3177268cb51b728310,0x100101211000,[.raw 2 0x37ddd7f 27 0x130023231192d082c0a2b0b2a082909260a1d0a1801c816048d15]⟩,⟨2,0x270b995eba3971c820,0x200101111000,[.raw 2 0x3fdd57f 8 0x130020134020904]⟩,⟨2,0x72699631adcce94530,0x110210000111,[.raw 2 0x35f7fd5 11 0x1933012b012a1907012f02]⟩,⟨2,0x7bca011c384218af50,0x101101210001,[.raw 2 0x375ddfd 13 0x1930012b012a32091909012e02]⟩,⟨2,0x553c305e74116b5a30,0x100101210001,[.raw 2 0x37dddfd 13 0x1930012b012a1907012e020904]⟩,⟨2,0x184867ebe1492477120,0x1101001010021,[.raw 2 0x177ddfd 10 0x134012f012d06012702]⟩,⟨2,0xdd59d4c25bbb594d0,0x1010010201110,[.raw 2 0x1df7f57 13 0x12e021930012b012a32091909]⟩,⟨2,0xdbe8a57f1906cfe0a0,0x1011010200111,[.raw 2 0x1d77fd5 27 0x3231192d082c0a2b0b2a082909260a1d0a1801c816048d15013002]⟩,⟨2,0xe5319939d58f9314e0,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013402]⟩,⟨2,0x39b8f7a1829c1be90,0x1110010000121,[.raw 2 0x15f7fdd 10 0x13402012f012d012706]⟩,⟨2,0x18d9bb50d933fd25e0,0x101101010021,[.raw 2 0x375ddfd 25 0x1932372d012c3224021f0c1d0a1b021802130a125515012e02]⟩,⟨2,0x90b37f53598fedcb0,0x110210001110,[.raw 2 0x35f7f57 11 0x13302192f012b012a1907]⟩,⟨2,0x1df0f801fb1a17d090,0x100101010021,[.raw 2 0x37dddfd 10 0x12d022404012e020904]⟩,⟨2,0x8f1f0f17bda4a3c780,0x1000110121100,[.raw 2 0x1fd775f 29 0x64346430642e052c042b042601c824501832170a0f02c515012d020a04]⟩,⟨2,0x2d9d3049a65bd1b910,0x100101121000,[.raw 2 0x37dd77f 27 0x13002102c332b032a13261e211e1a02de1401a00e01be0d06eb13]⟩,⟨2,0xa1c2deac3fe1764d80,0x1010110101120,[.raw 2 0x1dd775f 19 0x531052e0a240221021704140210140f012d02]⟩,⟨2,0x2332d0bff7912c0a0,0x10110121100,[.raw 2 0x3dd775f 15 0x12b1927012619070134012f012d06]⟩,⟨2,0x133d55edb150a6e2e0,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x192f012b012a1907013302]⟩,⟨2,0x65eb2c892cb5a935b0,0x1001110121000,[.raw 2 0x1f5777f 26 0x1320219344b31642d012c042b282132200a151e0e0a0d01e115]⟩,⟨2,0x2ad79df4f6574820a0,0x110001020111,[.raw 2 0x35fdfd5 26 0x19344b31642d012c042b282132200a151e0e0a0d01e115013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t539.length) := [(0xc42820015fb4df0e90,3,41),(0x1dda035da26e8669ec0,12,44),(0x249c3e93c24fecf7c60,13,14),(0x4ca53e2ef6e5056118,13,43),(0x11c6e1df5b3e65ad00,14,23),(0xc3b911e53b05f00e60,14,24),(0x8dd1c9166ade0fcc0,14,31),(0x3205720cd07d571148,14,38),(0x28736397ae1c7442ce,14,43),(0x1254cd62e72ff4850,14,44),(0x1b021ddcd0240c65be,15,43),(0x6e382d2605b1fae6e0,15,48),(0x100f2e335bb4576a58,16,43),(0x1da5229f14e6c113d8,17,43),(0x41167804221e2287d80,17,48),(0x2131e3af9811e8d818,18,43),(0x9993374667928f98b0,18,51),(0x835fcaa4f0026500,20,22),(0x9ed65c9be351ca920,21,24),(0xa8571e729f524b38e0,21,27),(0xfda963469169a91d60,21,29),(0x8d7b4283ae021768b0,21,50),(0x70af99294bc6eff200,22,22),(0x2fc9e060cce768488d0,22,46),(0x17f24f2a85432beed50,22,49),(0x993d4269f1b2ea1a10,22,50),(0x107cb646c6d448a7f90,22,51),(0x64dcc5518975ea8ba0,23,23),(0xa7bc1793d2fcfe6440,23,24),(0x38f9712191063901b40,24,46),(0x2b7448826526531cbd0,24,47),(0x187abd75d86bf4d50d0,24,49),(0x5a7e51445b7aaf3d10,25,47),(0x62e76588fbabb91b0,26,43),(0x5307c48f5b2a7a9200,27,31),(0x39b2eb6dd1821655280,27,49),(0x1e4487e2ba1f189100,28,28),(0x9955016f7d33ed4f80,28,29),(0xc3418b8d533eecf9f0,28,49),(0x535d3e46c9a9297ae0,29,29),(0x28340ead63f411f060,29,32),(0x1f1cb066f3127002670,29,40),(0x13291d9f6293a92600,29,44),(0xcad7b938cad3ab53f0,29,45),(0x4a9e46275279f70b80,31,31),(0x1e3eeb2209a659c69d0,31,51),(0x379035ddfa9254e490,32,37),(0xdf92660ddff1631c0,32,43),(0x8e1e7ca64d29dcf50,32,45),(0x32b85269b43323c1f0,32,48),(0x492c2d68e16857b26e0,32,51),(0x1529509d7b0ebe6e90,35,43),(0xa32cd68a7e4570608,36,38),(0x225733b504e83f781c,37,38),(0x201c8918b25762de90,37,44),(0x1b2f0045f077bae60,38,38),(0x21ccc86f79e3bd2ad,38,43),(0x8f13074cb13502b64,38,44),(0x2c90f5a6635d751560,38,47),(0x5417d77ae3cd8d73e4,38,48),(0xde02fe8ef609cf6c,38,49),(0x63ae5cb13edaf2ede0,42,48),(0x1f07d30d3231c886a0,42,49),(0x9d6887cacf2b22dc8,43,45),(0x206700416b99810ad8,43,48),(0x164913fb878644c4b1,43,52),(0x364afb6456a128d38,44,44),(0x52e1e4500243118b50,44,45),(0x6d05bbf3ae3890a958,44,52)]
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
theorem conclusion : AffineWireTree.Solves t539 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N539

namespace W113Vega13.C12.N540
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t540
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t540.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xb2deddcab329e7a10a0,0x1110012000111,[.raw 2 0x15f7fd5 27 0x50314b30032b0221201f02190212020f400e01960c01a015013402]⟩,⟨2,0x1f0934415b9d52b070a,0x101101210001,[.raw 2 0x375ddfd 13 0x1930012b012a32091909012e02]⟩,⟨2,0x1a5a21eb1600b2c59ffa,0x1102111000,[.raw 2 0x3f5f57f 27 0x1340250314b30032b0221201f02190212020f400e01960c01a015]⟩,⟨2,0x54cbcd1e8deb65caf40,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117013402]⟩,⟨2,0x1355180ac8327807ea10,0x100101211000,[.raw 2 0x37ddd7f 27 0x130023231192d082c0a2b0b2a082909260a1d0a1801c816048d15]⟩,⟨2,0x122216f175ecf235ade0,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x7ceab175229a38232e8,0x101101010021,[.raw 2 0x375ddfd 25 0x1932372d012c3224021f0c1d0a1b021802130a125515012e02]⟩,⟨2,0xc1b500785cf612ba450,0x1000110121100,[.raw 2 0x1fd775f 27 0x64316430012c042b281f50180a170a0f01c80c01e113012d020a04]⟩,⟨2,0x3288bac7b358237cf62,0x1101001020011,[.raw 2 0x177dff5 13 0x12d020c04012b192701261907]⟩,⟨2,0xbb2164d9b8e9b9b80fc,0x1011010200111,[.raw 2 0x1d77fd5 27 0x3231192d082c0a2b0b2a082909260a1d0a1801c816048d15013002]⟩,⟨2,0x9e6a8a0f06b5ff3ead6,0x110210000111,[.raw 2 0x35f7fd5 11 0x1933012b012a1907012f02]⟩,⟨2,0x2926b961cbe7c19f0b2,0x110110001120,[.raw 2 0x35d7f5f 34 0x1330201af3101af2f192e01fa2d012c042b0196240a1d0a191e162815321202ac19]⟩,⟨2,0xf731f42983caaa90796,0x1010110101120,[.raw 2 0x1dd775f 19 0x531052e0a240221021704140210140f012d02]⟩,⟨2,0x2addcd19392e9fdca1e,0x1100101121000,[.raw 2 0x17dd77f 40 0x130020c0403903403903303903101c82d012c212b0926501d321b501801821601960e0a0d048d1b]⟩,⟨2,0x16dfd3afec18c76aa4,0x1001110121000,[.raw 2 0x1f5777f 28 0x1320201af3101af2d022c092b012932235a215a205a0e0a0d03c215]⟩,⟨2,0xb76148222bc58ef408,0x1011010020111,[.raw 2 0x1d77fd5 27 0x102c332b032a13261e211e1a02de1401a00e01be0d06eb13013002]⟩,⟨2,0x3085bbb4a18365a6882,0x110001020111,[.raw 2 0x35fdfd5 28 0x1af3101af2d022c092b012932235a215a205a0e0a0d03c215013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t540.length) := [(0x29d411b62b4091ca324,11,44),(0x1b9a0834b32e2470a646,12,44),(0x33b6e9242b26b756e518,13,14),(0xfe499c3f0248bf6ab7,13,43),(0x12fca8f3ec6cb48f368,14,15),(0x11b44bb85f26e0d962e8,14,24),(0xc79164e7e8f4aec20b0,14,29),(0x8c115d0567242b342a4,14,31),(0x331154635239346be7f0,14,36),(0x32de8db3dabfc320ee4,14,38),(0x3046ddc67f7e9758f6,14,41),(0x49525ab1b2e593f828b,14,43),(0xd805d93558431b73e8,14,44),(0x247f1f31b0e4e4bf518,15,18),(0x107d3448cdb471c5f05,15,43),(0x2a23de74911f11bcc02,15,48),(0xd71620df30243815854,16,16),(0x13d24e10de009307c824,16,18),(0x302bbdb83061a0e79e7,16,43),(0x18a73d2c67d0f4dd2650,16,51),(0x287f3cc737c0df656c,17,44),(0x2866746b00bc0c0a6856,17,48),(0x7aeda3599e82d61ed90,18,24),(0x194876520fff8090d53,18,43),(0xd6bbb8080c1fa0ed728,18,49),(0x15d47e19ca66e296d8fa,18,51),(0x126f0fdf663cb38e58fc,20,22),(0x1d6fa71f6499ebe78fa,20,43),(0x55608c72660c68cd228,21,37),(0x1fc30235bafd0dd116e2,21,51),(0xf2ccc5f5b29a567357c,22,22),(0x1a4ef67d6ae3025133f8,22,34),(0x1624186a96b5a32dc808,22,37),(0x2f0397ad169881cee3,22,43),(0x3255adc3622b473f8d10,22,49),(0x22cdde9691af780a4d34,22,51),(0xede518c2b3715f5e834,23,24),(0x99015715491824a028,23,43),(0x3988beef96b764a2cec,24,32),(0x15bdb8e6f20f8d20bd2,24,38),(0x3da54c677e9ed2829dae,24,46),(0xd73f66c963a819dd0b0,24,49),(0x27c06db76b6c113dc25,26,43),(0x6014fa53e50b7e0abb08,27,49),(0x132f518fcddbc0ef33a4,28,29),(0x3a5f080c5a1fcbe53646,28,52),(0x1400bf972dabc5a4862,29,44),(0x4f435603c218f3c7dca,29,52),(0x6f946c61697109f67d8,30,51),(0x10f3685f7f2f40a508ec,31,36),(0x218f5e0441b5bf130dc,31,42),(0x3ace7a2c00cff60985,31,43),(0x405c827865e8b1bb0750,31,51),(0xf4bebb0198aef49c412,32,37),(0x1f6979c713265f47e02,32,45),(0x33bafdc51767c66062f0,32,51),(0xceb5a1f56236d626238,33,37),(0x43558fbcc53fbfdc6f5,33,43),(0x2847edeabb3b69fb1898,33,51),(0x73edfcc4f6ecba6bfc8,36,38),(0x4a5e3635c52be3e2692,36,42),(0x10319c5c8ca974be912,37,38),(0x59f0874051e9e15c6eb,37,44),(0x1cebfa1255ed420340,38,38),(0x2e282db0ebfefb48d1,38,43),(0x73061ef2d10a8f4ebb,38,44),(0x63464ffc670a91dbef9,38,48),(0x272184155f2ca36ace6,38,52),(0x48c5a14eb0b425b1b6,41,43),(0x28ea9d573716623795d,42,47),(0x29fa7cc4314295fc19d,42,52),(0x6263ad42a045e2ae39,44,44),(0x2f25412e635585b33f6,44,45),(0x11b612eeab86787cf66e,45,45),(0x2129727cdb8c6d176dc1,46,50)]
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
theorem conclusion : AffineWireTree.Solves t540 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N540

namespace W113Vega13.C12.N542
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t542
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t542.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4fa63273dac908f8,0x1102111000,[.raw 2 0x3f5f57f 29 0x13402030450314b30032b0221201f02190212020f400e01960c01a015]⟩,⟨2,0x2bec0f5ab338e78c,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1376b32b7edd79b2,0x101101010021,[.raw 2 0x375ddfd 25 0x1932372d012c3224021f0c1d0a1b021802130a125515012e02]⟩,⟨2,0x202e377c8103cc2a,0x101101210001,[.raw 2 0x375ddfd 27 0x4b344b30322d052b032a02263223019622321b321201fa15012e02]⟩,⟨2,0x8f16199a7c8f2e8,0x100101211000,[.raw 2 0x37ddd7f 31 0x13002193432310f2c112b112a0f290f2632220a1d0a1802d416140e078419]⟩,⟨2,0x13a0dc04f9204598,0x1110010200111,[.raw 2 0x15f7fd5 33 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea1170134020304]⟩,⟨2,0x697df0146ff60d0,0x1110010201111,[.raw 2 0x15f7f55 27 0x3c30032b14230220041f021a1c16041222101c0e020d5517013402]⟩,⟨2,0x4a1eeee70dd1eb00,0x1000110121100,[.raw 2 0x1fd775f 27 0x64316430012c042b281f50180a170a0f01c80c01e113012d020a04]⟩,⟨2,0x18bc6559f9afea96,0x1110012000111,[.raw 2 0x15f7fd5 29 0x50314b30032b0221201f02190212020f400e01960c01a0150134020304]⟩,⟨2,0xae35303de01a7f2,0x1110012001111,[.raw 2 0x15f7f55 25 0x2d30372e022b161f02120211260e020d5a0c5a036415013402]⟩,⟨2,0x19f781a574a53122,0x1011010200111,[.raw 2 0x1d77fd5 31 0x193432310f2c112b112a0f290f2632220a1d0a1802d416140e078419013002]⟩,⟨2,0xcf9eb8e7b0b1bce,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x133020127020b04]⟩,⟨2,0xfded57bb12d302a,0x1010110101120,[.raw 2 0x1dd775f 19 0x531052e0a240221021704140210140f012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t542.length) := [(0x1ad026d36421732c,3,13),(0x53ea8a8e7ca0fb8a,3,50),(0x3c19efe22e9f16166,9,46),(0x12b363dd3f192d938,9,49),(0xb7122efb1999734,11,13),(0xebbd558a3ea27f0c,11,32),(0xb2854c92e789f18,11,44),(0xcf65f6fbb91352a4,12,13),(0x648bccf7372dce40,12,14),(0x756b44e921cd0034,12,16),(0x10572ff84b1fed82e,12,24),(0x20dc4bd99b1ccbbe,12,43),(0x34fb688c36b8f514,12,44),(0x555653dacefa6bc8,12,50),(0x2f7afcf795bbd8,13,18),(0x858b9be7ea1b418,13,43),(0xc24cfd805b6a3d9c,14,14),(0x70f6609b7bdfe88,14,16),(0xf124c388dce676e,14,24),(0xf01612fcb19126bc,14,36),(0x122fb247060d2328,14,43),(0x7d6c292181ab4d6,14,44),(0x8bdc4fccc141d458,14,48),(0x1541dcb8affe319d0,14,50),(0x25abd9fbebf7dbbc,15,31),(0x46cea6889f8776a0,16,16),(0xdaf8c7993c7faaa,16,43),(0x291c59bf5b57f6c,16,44),(0xd11e87443f4a63c,18,36),(0x1068cd94a815f49a,18,37),(0x8ce6ef2de5d22d8,18,43),(0x4e7dd06bdf0c18a8,18,45),(0xa86f0b52efee4af2,18,48),(0x123a75d586df3db0,18,49),(0x2437a0da3be6a610,18,50),(0x21f13f5c7e9baa6,20,43),(0x2ab3a64d1e0c37a4,22,22),(0xc261a1a097297d92,22,50),(0x6166f3cd7a7824a,23,24),(0x490ddb4bcce16de8,24,24),(0x46de54f1e6fbf624,24,31),(0x3e68a3244e90625,24,38),(0x6738d1a693ac711,24,43),(0x530ad2158b6c5b3,24,44),(0x2b925e604cba835d,24,46),(0x19e7a0a87af1a07d8,24,48),(0xb663e3720c943d93,24,49),(0x6ca0b2f3c66e91ad,24,51),(0x599625a0522f528,27,32),(0x461b41eb6bfa5786,27,49),(0x2377fe813d05253c,27,51),(0x38643909347467a2,28,29),(0x3baf32fc8fbcde60,28,34),(0x1bb0501a801b21b2,28,52),(0x97dcf129e945b72,29,29),(0x3378b29a41222ba,29,32),(0x5d848980d20627,29,43),(0x4427a7d7f8a9b99,29,44),(0x4ac4dd9697dedcd3,29,45),(0x1578a3fa785924ab,29,46),(0x26939c46eb8d9ebe,29,48),(0x3ab5a27490e6801a,29,51),(0xe2fff66e5354218,31,31),(0xea3ec5892ff7da1c,31,36),(0x3546eba33dfd780,31,38),(0x7eac767e99bd84,31,43),(0x1513a89f0b67da0,33,43),(0x4c14c2df8067222,36,42),(0x9ff58273fc16692,36,44),(0x4afc2ff359c1944,37,44),(0xb83fd60c33da65,43,43),(0x323213d2d0c0cf,43,44),(0x71c33ae81e4f4db,43,50),(0x2ffd8f54107be4,44,44),(0xc0a380bbb7b8c560,50,51),(0x2f6d916d3e87d63b,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t542 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N542

namespace W113Vega13.C12.N544
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t544.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3191da5e64f52cb59a,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13502032c032b022a022902261925321f7d0f]⟩,⟨2,0x3d1ecba7670d4b606ce,0x2001100111000,[.raw 2 0x3f5f57f 38 0x1350202ac3402933302ac3102ac30052c062b062604d8240a216e1f0a1902b60e320d07841b]⟩,⟨2,0x37d060fbead2e7b48a2,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13502492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x90e6e4bbbf049f8cac,0x1000110121100,[.raw 2 0x1fd775f 29 0x643464316430052c042b042601c824501832170a0f02c515012d020a04]⟩,⟨2,0x2a71af2470fbe4f4be4,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1ba3fa2ae7c44009f44,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x133020127020b04]⟩,⟨2,0x23ce8c3874ee875c70a,0x100101010021,[.raw 2 0x37dddfd 10 0x12d022404012e020904]⟩,⟨2,0x11f4033277dae07b958,0x1101001020011,[.raw 2 0x177dff5 13 0x12d020c04012b192701261907]⟩,⟨2,0xe771b8b1a0ce1f533c,0x100101210001,[.raw 2 0x37dddfd 13 0x1930012b012a1907012e020904]⟩,⟨2,0x52d59f4d7eae682aee,0x110211000111,[.raw 2 0x35f5fd5 19 0x32c032b022a022902261925321f7d0f013502]⟩,⟨2,0x2e0790b3b05ca9364a4,0x100201111000,[.raw 2 0x37fd57f 21 0x1300223350f31012b0a24061f081b04140a0e1911]⟩,⟨2,0x19057f369c807c357b0,0x10110121100,[.raw 2 0x3dd775f 13 0x12b192701261907012d020c04]⟩,⟨2,0x28650305c845855c200,0x1011210000111,[.raw 2 0x1d77fd5 21 0x23350f31012b0a24061f081b04140a0e1911013002]⟩,⟨2,0x476d9efb9359bac9e4,0x101001020011,[.raw 2 0x377dff5 23 0x12d021931192e032b032632240a210a1714140a0f6413]⟩,⟨2,0x16c1b68c42ba82abc8,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013302]⟩,⟨2,0x783651201b6831012a,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012d020c04]⟩,⟨2,0xbc7eb2000f14bc3cc8,0x110001020111,[.raw 2 0x35fdfd5 30 0x193401af3101c82d022c092b0129502164200a15500e0a0d03c217013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t544.length) := [(0x3f4e5c400ffeddbde,12,44),(0x7c68533c429702028,13,13),(0x70255a62bf12a4451b4,13,14),(0x16a80ed5573731cfe38,13,26),(0x1bb12b63759b23bdaa8,13,28),(0x6717847e0e0e2196a,13,43),(0x2812cbc98d092e1556,13,44),(0x4155f27cab4072c79ac,14,22),(0x444bfd0f41e0a8e5aa8,14,25),(0x7b527c2a5fef6b5e2c,14,43),(0x465e6664d54c5a20e4,14,44),(0x15100111e57ddb7f7a8,14,45),(0xcaa95688b40d094b78,15,15),(0x19e28861f37c8c0f158,15,31),(0x13a75f6a42c855f791a,15,52),(0x1f840a096f4f94799a,16,43),(0x2685ff99cbc0f21e86,16,44),(0x3e54216d60a320284ca,16,46),(0x42ce08ca192a3a56ba6,16,52),(0x11f9772c0bb6c6e39e,17,43),(0x5770c5caedebefc9aa,17,44),(0x439c23a6d5054e4d6c,18,43),(0x7fbae8b78e4b23262,18,44),(0x9634f91bb92924cee,19,44),(0xf4107a7e0c3d45b572,19,45),(0x8b9803c350e8237ac,20,43),(0x3dc15e78d130957479e,20,49),(0x19e28861f37c8c0f158,21,27),(0x117af548e5557e87298,22,22),(0x1ee7ffbf096165a9e58,22,23),(0x4cb93a71a178b0b3b10,22,49),(0xbf62e736703afc20e8,23,28),(0x4d35dd4496c7464d78,23,43),(0xeefddf036d05e00712,23,45),(0xb4f249f1baf02e4eb8,24,24),(0x14c7f13e9ee18c17b4c,24,25),(0x27561077317655e4a,24,38),(0x6224ce35a313e33aa0,26,43),(0x645174d705c1e40c2bc,26,46),(0x7d354e461f6152ac2a,26,52),(0x747b4378b06599cf2,27,38),(0x673b79c3c5243093d74,27,49),(0x4ac163a5397391ac78,28,31),(0x43f1bd2c95db8495208,28,36),(0x467034f5ac40b65158e,28,49),(0x327e96219d94c0fbfe4,29,31),(0x158bcb6d26364c3e9cc,29,32),(0x22dec48939bb270df0,29,44),(0x4297eda2b5756b07070,30,31),(0x5f02d2c8131dee2960,30,38),(0x314d5d1f15ec30f3e8,30,43),(0x20d67f7c6d95681fa0,31,38),(0x1166c161b063287e50,31,41),(0x1d5fa4e6f667f11e98,31,43),(0x94d9d60f7bdcc0565a,33,43),(0x208646cb13f9c809fe0,33,45),(0x33551a3722f7d36f9ce,33,48),(0x1a1d39505bb6e22c78,37,44),(0xc4889bb3802d54c58,38,38),(0x13fd0b5896433dd5e,38,41),(0xb15ed91195d1678d0,38,42),(0x14abac080e5eefb9e1,38,43),(0x5c3264b852bad1b0f1,38,48),(0x1330c90f9d3614cd1c3,39,42),(0x32bc04ec6adc763d70,40,41),(0xf51dd0e8eef9af71e,41,43),(0xd9052e075861684a34,41,45),(0x52e3e27e6caca1fac1,41,48),(0x15756526b7baf022dc0,41,53),(0xe682d3eff1b13b779a,42,45),(0x5d1663b0e99d352893,42,50),(0x98d830591009b52f7,42,53),(0x55b0735d317e50b96f,44,48),(0x4d3e61f7ab9657630f,44,53),(0x43f963659903562d688,52,52)]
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
theorem conclusion : AffineWireTree.Solves t544 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N544

namespace W113Vega13.C12.N545
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t545
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t545.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x220e0399888d5a87edc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013502]⟩,⟨2,0x5213e7acd6ad75af6d8,0x101101211001,[.raw 2 0x375dd7d 23 0x5030192d012b0c1c161b021a0a18141616126e13013102]⟩,⟨2,0x12a067dfedae596dd2c,0x100101010021,[.raw 2 0x37dddfd 10 0x12d022404012e020904]⟩,⟨2,0x6a71d8da943f010654,0x101101010021,[.raw 2 0x375ddfd 25 0x1932372d012c3224021f0c1d0a1b021802130a125515012e02]⟩,⟨2,0x1935e76c0b4266b5c4c,0x1110010200110,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x3202b53b0cad1010038,0x1000110121100,[.raw 2 0x1fd775f 29 0x643464316430052c042b042601c824501832170a0f02c515012d020a04]⟩,⟨2,0x245993f8d60e76f9e60,0x1010110121100,[.raw 2 0x1dd775f 23 0x1931192e032b032632240a210a1714140a0f6413012d02]⟩,⟨2,0x5a40f6d7d1dca41808,0x1010110101120,[.raw 2 0x1dd775f 19 0x531052e0a240221021704140210140f012d02]⟩,⟨2,0x3dccd72173b2981df80,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13202013502]⟩,⟨2,0x37ba407ba2537fee0c,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x12f020135022204]⟩,⟨2,0x4476b6e8ec2f42a4034,0x1011010200111,[.raw 2 0x1d77fd5 27 0x3231192d082c0a2b0b2a082909260a1d0a1801c816048d15013002]⟩,⟨2,0xa39e3b75d667cd64ec,0x1011010101120,[.raw 2 0x1d7775f 10 0x12e020904012d022404]⟩,⟨2,0x4185ec1e6ea20232278,0x110021000111,[.raw 2 0x35fdfd5 6 0x13502013202]⟩,⟨2,0x14f805edce341e0cd48,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502012f02]⟩,⟨2,0x416ff310cbe1750cecc,0x101001010021,[.raw 2 0x377ddfd 19 0x12d020531052e0a240221021704140210140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t545.length) := [(0x119b50cd25adc0713b4,3,42),(0xd8575c78e576b594338,9,13),(0x64a6bbaef4ebdcafd9c0,9,49),(0xd501f5647fe2dbe898,11,38),(0xff60ed01467e4040c,11,44),(0x2331679cb1c2df08a208,11,48),(0x1ea0568b19bc75e0290,12,17),(0xb4bd7aca94cad602970,12,18),(0x2534cd40fa640a0acb4,12,44),(0x3bc4a7ba80fb68a927d8,12,45),(0xe78771de43d631631e0,14,35),(0xe5da0d8f5b24fd0a69c,14,45),(0x2a18f23a88b537ac28,14,50),(0x8dd023381aaae3e04cc,14,51),(0x3af752e00dcdfd8aa,16,43),(0x729bcc7c9d65cacde4,16,44),(0xbca8e5b9ac6bac7baec,17,48),(0x77706a50e76dd5b8f38,17,52),(0x13a9d21de13540a24f,18,43),(0x12ea337ecd27f51ffefc,18,45),(0xa9bf376bf827276c3d8,18,48),(0x157ead0342e40d20760,20,22),(0x3f67465febfa681e37,20,43),(0x1d5aad472ea6a42b8,22,22),(0x6205c7e3bafc5686b48,22,37),(0x6ac57c2159e76ead3b8,22,49),(0x10ad7ad1afab228841cc,22,50),(0x9f19071c6566d4b2d0,23,50),(0x846599aa576e88bab7c,23,52),(0x1f77e4fcc772e3b05e0,24,24),(0x21f6a0887e1b90a6ae8,24,36),(0x1e4993cc4dd7a10bd4,24,38),(0x5aa8a801302b7f929f,24,43),(0xd6df225d66a39a804c8,24,48),(0xec6af9b30fc087e4528,24,49),(0x305068e14a758bb9008,24,50),(0x3c68fce2894ca51509,27,43),(0x1b5f4b6538c2b739b4c,27,53),(0x86cb9bf0a5a0b88c9a,28,43),(0x186a7ff630ab6ab3c38,28,49),(0x2d3fee8b4b2f3f3aca0,29,29),(0x56c588769c9e6e2589,29,43),(0x3674d56d796962b774,29,44),(0x14e092d59d817aacdf4,29,45),(0x947fe412abc08e985d4,29,46),(0x4fd7f98f66a9be4ad24,29,48),(0x100e8bbe51c7f73e048,31,31),(0x4303c6bcd807e9e1d0,31,34),(0xab6d0ad4cf5bb4b3178,31,37),(0x1c7cf8cc06a8353042,31,43),(0x261c0ad8898dfecf4fa0,34,36),(0xf2cc0302eda7e57c020,34,47),(0x86423cf9f5bf82cc09c,34,49),(0x2a755af5fc910c52528,36,38),(0x2a0b9eac4056a5b1e8f8,36,48),(0x478a3ac63c4f7b8370,37,53),(0xafede6d35c1a84b28,38,38),(0x4760296d75374a3c1,38,43),(0x889a95df95ac3f746,38,44),(0x63be0c911940c044f0,38,52),(0x1719685880a206f5680,43,45),(0x1b167518b48b9c70c6a,43,50),(0x1e7ffcc6126c0189a95,43,52),(0x92c93e43b4bd11ace,44,44),(0xf54358663af1b41666,44,50),(0x4a58aad536ed61d0e,44,52),(0x88f8cdc406bffaaada,45,47),(0x889972d2ad599100b68,45,51),(0x159949bfd21aca613d74,46,52),(0x1e2b2c7d5b82e77a0522,47,50),(0x3b4cdab6b286dbe2dc8,47,52),(0x169b04e45bce690f46a4,48,52),(0x17ff5dacc833e27629b0,49,52),(0x1c5b2e8c4cc09d4b6bf8,50,51),(0xfecd0b8e1540b1142c2,51,51),(0x238a7ca07f749b7ebe4,51,52),(0x28b199c9b91b24eb04fc,52,52)]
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
theorem conclusion : AffineWireTree.Solves t545 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N545

namespace W113Vega13.C12.N547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x149318968d21f0c760,0x101101210001,[.raw 2 0x375ddfd 13 0x1930012b012a32091909012e02]⟩,⟨2,0x6ef167a47549c20e4,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020132020704]⟩,⟨2,0x12264bb02c45b2d1e4,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x12ab35cc6acfc084c,0x111001020011,[.raw 2 0x357dff5 27 0x12d020a046430642e012c042b01c82450180a170a0f280e01e113]⟩,⟨2,0xfc5cbfc321f42fdd0,0x1110010200110,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0xd5a366d45cdd2fb7c,0x100101211000,[.raw 2 0x37ddd7f 27 0x130023231192d082c0a2b0b2a082909260a1d0a1801c816048d15]⟩,⟨2,0xf7c052898cac30854,0x1010110101120,[.raw 2 0x1dd775f 19 0x531052e0a240221021704140210140f012d02]⟩,⟨2,0xad59d7a13fa7f7988,0x100101010021,[.raw 2 0x37dddfd 10 0x12d022404012e020904]⟩,⟨2,0x1ac53ffc03930d87f4,0x1000110121100,[.raw 2 0x1fd775f 27 0x6430642e012c042b01c82450180a170a0f280e01e113012d020a04]⟩,⟨2,0x4ac24ce97041030f8,0x1101211001,[.raw 2 0x3f5dd7d 8 0x128020131020b04]⟩,⟨2,0xd8cc1ca4bfb41c888,0x1011010200111,[.raw 2 0x1d77fd5 27 0x3231192d082c0a2b0b2a082909260a1d0a1801c816048d15013002]⟩,⟨2,0x42ee944b8fb76dd3c,0x110002000111,[.raw 2 0x35fffd5 8 0x13202012f020704]⟩,⟨2,0x220a023c4db06aa9ec,0x110001000211,[.raw 2 0x35fdff5 24 0x13202012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x21cb4979bbb1ca234,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020704012f02]⟩,⟨2,0x38ca460997a7fe6f0,0x101001010021,[.raw 2 0x377ddfd 19 0x12d020531052e0a240221021704140210140f]⟩,⟨2,0x46c75b56b8c2d8f64,0x101001020011,[.raw 2 0x377dff5 23 0x12d021931192e032b032632240a210a1714140a0f6413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t547.length) := [(0x9f6633ac91cc77d28,7,14),(0x2a2819d5421460e54,7,38),(0x2dbe935c78f7193808,10,29),(0x18f026a71e72eecef8,11,24),(0x7105fdb11b76e0f58,11,31),(0xdf0f92742791e778,11,38),(0x326d2fb14f9930d4a,11,43),(0x619d8f5f4113a608,11,44),(0xe26c9bb87ed72f8fc4,11,48),(0x22cbb96374c7393a90,12,18),(0x2f5a935f475f198ac,12,44),(0x290323a0d576246b7b4,12,45),(0x135d9042c0084c188,13,22),(0x42eff3d5dd5988614c,13,45),(0x1d4b34ec02f484f640,14,14),(0x1ec56e211fa509c238,14,35),(0x590df99d74aeb6b2c,14,43),(0x2695ea9b4b0e847e70,14,46),(0x5646553016b703e7d4,14,48),(0x20bf564d679a6d0a6c,14,49),(0x276c8615a448a2f6e,15,43),(0x69c1e3e3768c56f194,15,51),(0x1bda8156837460b650,17,48),(0x2b618239b81221cce,18,43),(0x9394c6af38b6bf6d4,18,48),(0xa247b89d69c63dcdc,18,49),(0x39d9281cc703de2c,21,37),(0xe3a9bf1ed9755e848,22,22),(0x154986021714a408c8,22,49),(0x32cef8bf8a8f7b572c,22,51),(0x127e19cbeed10c48c0,24,24),(0x9bc537bf106ac558,24,38),(0x45c7516c5346ab680,24,44),(0x5a574eb3beda7d6098,24,48),(0x407d25ebd03280a7d8,24,49),(0xb697ec95e5a9d72d4,24,50),(0x4cfa2492d1fa43a60,25,37),(0x7266ada431126040,26,43),(0x1ce6f9e1710186be0,27,31),(0x1c31529aaa064ad61c,27,48),(0x2d718db924e54fdab8,27,50),(0xa91b86eca3bb6cd58,29,29),(0x8535e2cf7f46fd9d4,29,49),(0x37926844467f58f0d4,29,50),(0x12c71bb9b85c47eaa,30,43),(0x9539b0b64811a7500,31,31),(0x40d2c9bb8fa5dc3b38,31,37),(0x13c69baf6ebbeedb4,31,43),(0x222d8a10310e445bdc,31,50),(0x11a8efa3ac4a93265c,34,47),(0xdaea70541f1460738c,34,49),(0x2d63b427893df90b4,35,43),(0x2490faef2aa6267cb0,35,51),(0x6c1c6752fb42db0274,36,50),(0x5768fca783a7dd5ba,37,38),(0x67ca6f96f65c4d540,37,44),(0x138edee6832bd60004,37,46),(0x72b4d3c21305852,38,38),(0x40cc7b4b68586164,38,43),(0x2f3bf5a444b21ab8e,38,48),(0x1fb0eecf48bdc2fe4,38,51),(0x1c5e2a152a56a9f76,41,50),(0x7911774bf5678c244,42,48),(0x2f8d14ff605cbb2c,43,43),(0x4a5cbb24a1db84671,43,45),(0x76541a90e2e08ddf9,43,48),(0x304aaa7291c782992,43,50),(0x3044152ebd068c6a6,44,45),(0x9ded469006c2743e4,44,50),(0xa56f3660c6683cf8e,44,51),(0x27afa16f1e78126190,45,48),(0x30f3c670a08500b8f2,45,51),(0x4369d47a9fc52bd606,46,51),(0xe713778cccf8221a86,48,48),(0xd56648b7e1be40150a,48,50),(0x8dba6636a9c577e8e6,48,51)]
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
theorem conclusion : AffineWireTree.Solves t547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N547

namespace W113Vega13.C12.N548
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t548.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x148c714122afb2,0x1101001010021,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1f5d2dd0d99d4,0x101001010021,[.raw 2 0x377ddfd 19 0x12d020531052e0a240221021704140210140f]⟩,⟨2,0x6831973042d2c,0x101101010021,[.raw 2 0x375ddfd 19 0xa2d0a24011d011b0118011401120a0f012e02]⟩,⟨2,0x32a6df2c18c844,0x101101210001,[.raw 2 0x375ddfd 32 0x4b3301af30642d062b092a0226019622141d141c281b2818281202f719012e02]⟩,⟨2,0x1b03176a6326ae,0x101101211001,[.raw 2 0x375dd7d 27 0x5330f300a2d0a22041f061c041b021a0418021608122817013102]⟩,⟨2,0x16ff51b0316628,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020132020704]⟩,⟨2,0x2b94c1a1b18172,0x1000110121100,[.raw 2 0x1fd775f 27 0x6430642e012c042b01c82450180a170a0f280e01e113012d020a04]⟩,⟨2,0x485d7bd52a534,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013202]⟩,⟨2,0x2c8c458c405468,0x1010110101120,[.raw 2 0x1dd775f 19 0x531052e0a240221021704140210140f012d02]⟩,⟨2,0x28a4ba4eca45ba,0x111001020011,[.raw 2 0x357dff5 27 0x12d020a046430642e012c042b01c82450180a170a0f280e01e113]⟩,⟨2,0x5b224600c2416,0x1110010200110,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x19c45892093da,0x1101211001,[.raw 2 0x3f5dd7d 8 0x128020131020b04]⟩,⟨2,0x929c85fd80e96,0x1011010200111,[.raw 2 0x1d77fd5 31 0x19334b31132c152b182a112913263222141d141803ae16140d08fe19013002]⟩,⟨2,0x1b7d591f882bc2,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020704012f02]⟩,⟨2,0x1b92cba8cfca48,0x110001000211,[.raw 2 0x35fdff5 24 0x13202012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t548.length) := [(0x8ddcaa7d785f4a0,3,12),(0x5261be98f561d4,3,22),(0xa8d65e370b2a4c,3,29),(0x1daa1d0d604b274,3,34),(0x114de87760af784,3,37),(0x3fdd95f5378db0,3,43),(0x186c7353db8724,7,37),(0xabb4542ef12c4,7,43),(0x5efcd1eb7e2bd8,9,13),(0x5c53c5d8748530,9,45),(0x584b2403e45a046,9,46),(0x68a60bab54bb7a,9,47),(0x21564c7ea7275f8,11,12),(0x2683c5786272a5c,11,14),(0x7441d677b694b0,11,31),(0x63626e05330e490,11,36),(0x10849f8c2c2c0,11,38),(0x3a4d1d63ad7e94,11,43),(0x5a99afab2fc5c,11,44),(0x1771faaecbc6af4,11,46),(0x512394bc9d96dc6,11,48),(0x252783f00d75350,11,50),(0x9bccbaa23ada48,12,12),(0x9323fea2655fb0,12,18),(0x21140605118b7bc,12,45),(0x227e34eed9f170,14,14),(0x5878d65a177cb0,14,24),(0x12b89331d52a5c,14,37),(0x1679707182f8,14,38),(0x754866c9cf598,14,43),(0xd12831298f7628,14,45),(0x65cffd6559f16c,14,51),(0xe9cd3d2596fe0,16,16),(0x2ec2de641079b0,16,24),(0x6775ed92a384,18,38),(0xd3de1d2c788790,18,48),(0x1fc4a408345284,18,50),(0x8ebf918a4c4fc2,18,51),(0xf0f27f223872c,20,20),(0x844cd36358ca,23,43),(0x73fbf6613be3a0,24,24),(0x18866d1d323740,24,31),(0x1ec49baab2bf78,24,36),(0x4493183b41452,24,42),(0x78a5a62cc309a,24,43),(0x159ae5976139272,24,48),(0xd15bc9299f7408,24,50),(0xde5a76ac53712,27,48),(0x9e48fdbf8e2f8e,27,51),(0x3477017fbbaab8,29,29),(0x464fbc7f2ca930,29,47),(0x6fe9c21c07b286,29,48),(0xd15bc9299f7408,29,50),(0xc967f78d12834,29,51),(0x415058abae6e5c,31,31),(0x157ec388174280,31,34),(0x446bc587948cdc,31,37),(0x413565380321c,31,38),(0x2ccf12736af8,31,43),(0x42f4b656c0f3f2,31,48),(0x6912e706f4c734,31,50),(0x322a81fea5de648,34,36),(0xb132423711424,36,38),(0x6ce7c1fcb6234a,36,48),(0x3e0a24fb387c8b2,36,50),(0x14e01af098404,37,38),(0xcf92fbcc9b9d5,37,43),(0x209e2a17ede464,37,45),(0xc3639a9edc392,37,50),(0x2ecd6ffc94e9e6,37,51),(0xa667212fd97c,43,43),(0xe47316bd33dd9,43,45),(0x34003a5ef3f6c,43,51),(0x413c542fdbc8c8,45,47),(0x27719064f3f13c,45,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 80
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
theorem conclusion : AffineWireTree.Solves t548 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C12.N548

namespace W113Vega13.C12
open QuadraticCertificate FlatCases
theorem solve548 : AffineWireTree.Solves t548 goal := N548.conclusion
theorem solve547 : AffineWireTree.Solves t547 goal := N547.conclusion
theorem solve546 : AffineWireTree.Solves t546 goal := AffineWireTree.combine t546 l546 goal solve547 solve548
theorem solve545 : AffineWireTree.Solves t545 goal := N545.conclusion
theorem solve544 : AffineWireTree.Solves t544 goal := N544.conclusion
theorem solve543 : AffineWireTree.Solves t543 goal := AffineWireTree.combine t543 l543 goal solve544 solve545
theorem solve542 : AffineWireTree.Solves t542 goal := N542.conclusion
theorem solve541 : AffineWireTree.Solves t541 goal := AffineWireTree.combine t541 l541 goal solve542 solve543
theorem solve540 : AffineWireTree.Solves t540 goal := N540.conclusion
theorem solve539 : AffineWireTree.Solves t539 goal := N539.conclusion
theorem solve538 : AffineWireTree.Solves t538 goal := AffineWireTree.combine t538 l538 goal solve539 solve540
theorem solve537 : AffineWireTree.Solves t537 goal := AffineWireTree.combine t537 l537 goal solve538 solve541
theorem solve536 : AffineWireTree.Solves t536 goal := AffineWireTree.combine t536 l536 goal solve537 solve546
theorem solve535 : AffineWireTree.Solves t535 goal := N535.conclusion
theorem solve534 : AffineWireTree.Solves t534 goal := N534.conclusion
theorem solve533 : AffineWireTree.Solves t533 goal := N533.conclusion
theorem solve532 : AffineWireTree.Solves t532 goal := AffineWireTree.combine t532 l532 goal solve533 solve534
theorem solve531 : AffineWireTree.Solves t531 goal := AffineWireTree.combine t531 l531 goal solve532 solve535
theorem solve530 : AffineWireTree.Solves t530 goal := N530.conclusion
theorem solve529 : AffineWireTree.Solves t529 goal := AffineWireTree.combine t529 l529 goal solve530 solve531
theorem solve528 : AffineWireTree.Solves t528 goal := N528.conclusion
theorem solve527 : AffineWireTree.Solves t527 goal := N527.conclusion
theorem solve526 : AffineWireTree.Solves t526 goal := AffineWireTree.combine t526 l526 goal solve527 solve528
theorem solve525 : AffineWireTree.Solves t525 goal := AffineWireTree.combine t525 l525 goal solve526 solve529
theorem solve524 : AffineWireTree.Solves t524 goal := AffineWireTree.combine t524 l524 goal solve525 solve536
theorem solve523 : AffineWireTree.Solves t523 goal := N523.conclusion
theorem solve522 : AffineWireTree.Solves t522 goal := N522.conclusion
theorem solve521 : AffineWireTree.Solves t521 goal := AffineWireTree.combine t521 l521 goal solve522 solve523
theorem solve520 : AffineWireTree.Solves t520 goal := N520.conclusion
theorem solve519 : AffineWireTree.Solves t519 goal := AffineWireTree.combine t519 l519 goal solve520 solve521
theorem solve518 : AffineWireTree.Solves t518 goal := N518.conclusion
theorem solve517 : AffineWireTree.Solves t517 goal := N517.conclusion
theorem solve516 : AffineWireTree.Solves t516 goal := N516.conclusion
theorem solve515 : AffineWireTree.Solves t515 goal := AffineWireTree.combine t515 l515 goal solve516 solve517
theorem solve514 : AffineWireTree.Solves t514 goal := N514.conclusion
theorem solve513 : AffineWireTree.Solves t513 goal := AffineWireTree.combine t513 l513 goal solve514 solve515
theorem solve512 : AffineWireTree.Solves t512 goal := N512.conclusion
theorem solve511 : AffineWireTree.Solves t511 goal := AffineWireTree.combine t511 l511 goal solve512 solve513
theorem solve510 : AffineWireTree.Solves t510 goal := N510.conclusion
theorem solve509 : AffineWireTree.Solves t509 goal := N509.conclusion
theorem solve508 : AffineWireTree.Solves t508 goal := AffineWireTree.combine t508 l508 goal solve509 solve510
theorem solve507 : AffineWireTree.Solves t507 goal := AffineWireTree.combine t507 l507 goal solve508 solve511
theorem solve506 : AffineWireTree.Solves t506 goal := AffineWireTree.combine t506 l506 goal solve507 solve518
theorem solve505 : AffineWireTree.Solves t505 goal := N505.conclusion
theorem solve504 : AffineWireTree.Solves t504 goal := N504.conclusion
theorem solve503 : AffineWireTree.Solves t503 goal := AffineWireTree.combine t503 l503 goal solve504 solve505
theorem solve502 : AffineWireTree.Solves t502 goal := N502.conclusion
theorem solve501 : AffineWireTree.Solves t501 goal := N501.conclusion
theorem solve500 : AffineWireTree.Solves t500 goal := N500.conclusion
theorem solve499 : AffineWireTree.Solves t499 goal := AffineWireTree.combine t499 l499 goal solve500 solve501
theorem solve498 : AffineWireTree.Solves t498 goal := N498.conclusion
theorem solve497 : AffineWireTree.Solves t497 goal := AffineWireTree.combine t497 l497 goal solve498 solve499
theorem solve496 : AffineWireTree.Solves t496 goal := N496.conclusion
theorem solve495 : AffineWireTree.Solves t495 goal := AffineWireTree.combine t495 l495 goal solve496 solve497
theorem solve494 : AffineWireTree.Solves t494 goal := AffineWireTree.combine t494 l494 goal solve495 solve502
theorem solve493 : AffineWireTree.Solves t493 goal := AffineWireTree.combine t493 l493 goal solve494 solve503
theorem solve492 : AffineWireTree.Solves t492 goal := AffineWireTree.combine t492 l492 goal solve493 solve506
theorem solve491 : AffineWireTree.Solves t491 goal := AffineWireTree.combine t491 l491 goal solve492 solve519
theorem solve490 : AffineWireTree.Solves t490 goal := AffineWireTree.combine t490 l490 goal solve491 solve524
theorem solve489 : AffineWireTree.Solves t489 goal := N489.conclusion
theorem solve488 : AffineWireTree.Solves t488 goal := N488.conclusion
theorem solve487 : AffineWireTree.Solves t487 goal := N487.conclusion
theorem solve486 : AffineWireTree.Solves t486 goal := AffineWireTree.combine t486 l486 goal solve487 solve488
theorem solve485 : AffineWireTree.Solves t485 goal := N485.conclusion
theorem solve484 : AffineWireTree.Solves t484 goal := AffineWireTree.combine t484 l484 goal solve485 solve486
theorem solve483 : AffineWireTree.Solves t483 goal := AffineWireTree.combine t483 l483 goal solve484 solve489
theorem solve482 : AffineWireTree.Solves t482 goal := N482.conclusion
theorem solve481 : AffineWireTree.Solves t481 goal := N481.conclusion
theorem solve480 : AffineWireTree.Solves t480 goal := N480.conclusion
theorem solve479 : AffineWireTree.Solves t479 goal := N479.conclusion
theorem solve478 : AffineWireTree.Solves t478 goal := AffineWireTree.combine t478 l478 goal solve479 solve480
theorem solve477 : AffineWireTree.Solves t477 goal := AffineWireTree.combine t477 l477 goal solve478 solve481
theorem solve476 : AffineWireTree.Solves t476 goal := AffineWireTree.combine t476 l476 goal solve477 solve482
theorem solve475 : AffineWireTree.Solves t475 goal := AffineWireTree.combine t475 l475 goal solve476 solve483
theorem solve474 : AffineWireTree.Solves t474 goal := AffineWireTree.combine t474 l474 goal solve475 solve490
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro w cut hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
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
    have v474 : Valid t474 x := by
      refine push_valid 38 t352 ⟨negLinear l352, true⟩ x v352 ?_
      change 0 < evalLinear (negLinear l352) x
      rw [evalLinear_neg, e352]
      exact neg_pos.mpr (hneg 2897 (by decide))
    exact solve474 x (fun j => hw.nonneg _) (weights_mass w hw) v474
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := W113Vega13.PhysicalCase.solution
