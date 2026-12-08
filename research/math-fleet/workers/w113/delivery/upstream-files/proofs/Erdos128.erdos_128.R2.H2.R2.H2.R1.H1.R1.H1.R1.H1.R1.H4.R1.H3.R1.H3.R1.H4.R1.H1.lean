import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1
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

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
def t0 := roots 0 true
def l0 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t8832 := AffineClosure.negative t0 l0
def l8832 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t8833 := AffineClosure.positive t8832 l8832
def l8833 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10833 := AffineClosure.negative t8833 l8833
def l10833 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t10834 := AffineClosure.positive t10833 l10833
def l10834 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1]
def t11068 := AffineClosure.negative t10834 l10834
def l11068 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t11198 := AffineClosure.negative t11068 l11068
def l11198 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t11199 := AffineClosure.positive t11198 l11198
def l11199 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t11200 := AffineClosure.positive t11199 l11199
def l11200 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t11201 := AffineClosure.positive t11200 l11200
def l11201 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t11202 := AffineClosure.positive t11201 l11201
def l11202 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t11203 := AffineClosure.positive t11202 l11202
def l11203 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t11204 := AffineClosure.positive t11203 l11203
def t11205 := AffineClosure.negative t11203 l11203
def l11205 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t11206 := AffineClosure.positive t11205 l11205
def t11207 := AffineClosure.negative t11205 l11205
def t11208 := AffineClosure.negative t11202 l11202
def t11209 := AffineClosure.negative t11201 l11201
def l11209 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t11210 := AffineClosure.positive t11209 l11209
def t11211 := AffineClosure.negative t11209 l11209
def t11212 := AffineClosure.negative t11200 l11200
def l11212 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t11213 := AffineClosure.positive t11212 l11212
def l11213 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t11214 := AffineClosure.positive t11213 l11213
def l11214 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t11215 := AffineClosure.positive t11214 l11214
def l11215 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t11216 := AffineClosure.positive t11215 l11215
def l11216 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t11217 := AffineClosure.positive t11216 l11216
def t11218 := AffineClosure.negative t11216 l11216
def t11219 := AffineClosure.negative t11215 l11215
def t11220 := AffineClosure.negative t11214 l11214
def t11221 := AffineClosure.negative t11213 l11213
def l11221 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,-1,-1,1,1,-1,1]
def t11222 := AffineClosure.positive t11221 l11221
def l11222 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t11223 := AffineClosure.positive t11222 l11222
def l11223 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,-1,1,-1,-1]
def t11224 := AffineClosure.positive t11223 l11223
def t11225 := AffineClosure.negative t11223 l11223
def t11226 := AffineClosure.negative t11222 l11222
def t11227 := AffineClosure.negative t11221 l11221
def l11227 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t11228 := AffineClosure.positive t11227 l11227
def l11228 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t11229 := AffineClosure.positive t11228 l11228
def t11230 := AffineClosure.negative t11228 l11228
def l11230 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t11231 := AffineClosure.positive t11230 l11230
def t11232 := AffineClosure.negative t11230 l11230
def t11233 := AffineClosure.negative t11227 l11227
def t11234 := AffineClosure.negative t11212 l11212
def t11235 := AffineClosure.negative t11199 l11199
def l11235 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t11236 := AffineClosure.positive t11235 l11235
def l11236 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t11237 := AffineClosure.positive t11236 l11236
def l11237 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t11238 := AffineClosure.positive t11237 l11237
def t11239 := AffineClosure.negative t11237 l11237
def t11240 := AffineClosure.negative t11236 l11236
def t11241 := AffineClosure.negative t11235 l11235
def l11241 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t11242 := AffineClosure.positive t11241 l11241
def l11242 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t11243 := AffineClosure.positive t11242 l11242
def l11243 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t11244 := AffineClosure.positive t11243 l11243
def l11244 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,1,1]
def t11245 := AffineClosure.positive t11244 l11244
def l11245 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t11246 := AffineClosure.positive t11245 l11245
def l11246 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t11247 := AffineClosure.positive t11246 l11246
def t11248 := AffineClosure.negative t11246 l11246
def t11249 := AffineClosure.negative t11245 l11245
def l11249 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t11250 := AffineClosure.positive t11249 l11249
def t11251 := AffineClosure.negative t11249 l11249
def t11252 := AffineClosure.negative t11244 l11244
def l11252 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t11253 := AffineClosure.positive t11252 l11252
def l11253 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t11254 := AffineClosure.positive t11253 l11253
def l11254 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t11255 := AffineClosure.positive t11254 l11254
def t11256 := AffineClosure.negative t11254 l11254
def t11257 := AffineClosure.negative t11253 l11253
def t11258 := AffineClosure.negative t11252 l11252
def t11259 := AffineClosure.negative t11243 l11243
def l11259 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,1,1]
def t11260 := AffineClosure.positive t11259 l11259
def l11260 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t11261 := AffineClosure.positive t11260 l11260
def l11261 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t11262 := AffineClosure.positive t11261 l11261
def t11263 := AffineClosure.negative t11261 l11261
def t11264 := AffineClosure.negative t11260 l11260
def l11264 : Linear 13 := ![1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t11265 := AffineClosure.positive t11264 l11264
def t11266 := AffineClosure.negative t11264 l11264
def t11267 := AffineClosure.negative t11259 l11259
def l11267 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t11268 := AffineClosure.positive t11267 l11267
def l11268 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t11269 := AffineClosure.positive t11268 l11268
def t11270 := AffineClosure.negative t11268 l11268
def t11271 := AffineClosure.negative t11267 l11267
def l11271 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11272 := AffineClosure.positive t11271 l11271
def t11273 := AffineClosure.negative t11271 l11271
def l11273 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t11274 := AffineClosure.positive t11273 l11273
def l11274 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t11275 := AffineClosure.positive t11274 l11274
def l11275 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t11276 := AffineClosure.positive t11275 l11275
def l11276 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t11277 := AffineClosure.positive t11276 l11276
def t11278 := AffineClosure.negative t11276 l11276
def l11278 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t11279 := AffineClosure.positive t11278 l11278
def t11280 := AffineClosure.negative t11278 l11278
def t11281 := AffineClosure.negative t11275 l11275
def l11281 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t11282 := AffineClosure.positive t11281 l11281
def t11283 := AffineClosure.negative t11281 l11281
def t11284 := AffineClosure.negative t11274 l11274
def l11284 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t11285 := AffineClosure.positive t11284 l11284
def t11286 := AffineClosure.negative t11284 l11284
def l11286 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t11287 := AffineClosure.positive t11286 l11286
def t11288 := AffineClosure.negative t11286 l11286
def t11289 := AffineClosure.negative t11273 l11273
def t11290 := AffineClosure.negative t11242 l11242
def l11290 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t11291 := AffineClosure.positive t11290 l11290
def t11292 := AffineClosure.negative t11290 l11290
def l11292 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t11293 := AffineClosure.positive t11292 l11292
def t11294 := AffineClosure.negative t11292 l11292
def l11294 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,1,-1]
def t11295 := AffineClosure.positive t11294 l11294
def t11296 := AffineClosure.negative t11294 l11294
def t11297 := AffineClosure.negative t11241 l11241
end W113Vega13.C00

namespace W113Vega13.C00.N11204
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11204.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x9c301626e4627cfc35a8c6,0x11012000011,[.raw 2 0x3d77ff5 21 0x135020536053405300a240220021906110a0c0f11]⟩,⟨2,0xeaa844fd435166b47efdbc,0x110020001110,[.raw 2 0x35fff57 27 0x13602323419323230192d022a02280126141d1e19281814177d17]⟩,⟨2,0x9bbe5ae80eabe230fdda62,0x12011000011,[.raw 2 0x3df5ff5 19 0x13502053605340a22021d0218021204110a0f]⟩,⟨2,0x7f7e6f50f975f665c99cec,0x1020010000111,[.raw 2 0x1ff7fd5 33 0x134024b3632354b2d4b2c03280227019623322246203c1d14193c18321201c81b]⟩,⟨2,0x476f8a85d3ae96c4317a14,0x111201000011,[.raw 2 0x357dff5 36 0xa3505330f2d052c0a22021d021806120f110536053405300a240220021906180a0c0f11]⟩,⟨2,0x1b61a6e149af7faf6a2148e,0x110201000110,[.raw 2 0x35fdfd7 33 0x12d024b344b3301c83001962c0229032832221e1d018c18281714161e1302f719]⟩,⟨2,0xb31b957aca62a89fa3b610,0x11010000112,[.raw 2 0x3d77fd7 21 0xa3505330f32052c0a22021d08180f0f0130020c04]⟩,⟨2,0x7eacbefce3207f5098a84,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d02053605300a2c05220120021a03190218021305040f15]⟩,⟨2,0x870e9c70368e20b8f9ab9c,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x23a62cfc5c30d5df24a3fbc,0x1010020000111,[.raw 2 0x1dfffd5 21 0x134020a3605350a300525021d0219041802110a11]⟩,⟨2,0x4bf0ea72de4ec362a44088,0x11010200110,[.raw 2 0x3d77fd7 29 0xa36233505340532232d052c46233222061d1618020e2d170130020c04]⟩,⟨2,0x1df2a9d3278c6454ead91b8,0x110010001210,[.raw 2 0x35f7f77 19 0x136020535053405320220041802130212050f]⟩,⟨2,0x34c4be21a076d0358adcfc,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b02053605340a220420021d021802120a0f]⟩,⟨2,0xcd191bc2350501015c48,0x1001012111001,[.raw 2 0x1f7757d 19 0x536053505340220021902180412050f012d02]⟩,⟨2,0x27cfcf2cf55314fe7b0d96,0x1001210111001,[.raw 2 0x1f7757d 33 0x4b344b3301c83001962c0229032832221e1d018c18281714161e1302f719012d02]⟩,⟨2,0xe940981419ba1e5fb42e4a,0x10211000011,[.raw 2 0x3df5ff5 21 0x135022404053605340a22021d0218021204110a0f]⟩,⟨2,0x2cc1454213ab0d0ff1b382,0x110101001021,[.raw 2 0x35ddf7d 27 0x130012d012c060a360a34052d0a230a22041d0619061804110f13]⟩,⟨2,0x700e5bbabf0fa26a854448,0x1001011000211,[.raw 2 0x1f75ff5 34 0x536053505340532052d0219041804120511053605340a220420021d021802120a0f]⟩,⟨2,0xe035f53f78b7d45334b31a,0x110100111200,[.raw 2 0x35df57f 34 0x53605340a220420021d021802120a0f0536053505340532052d0219041804120511]⟩,⟨2,0x148ab45350c48c359bf16a8,0x1001010110021,[.raw 2 0x1f775fd 21 0x53605340a22021d0419021802120a0f012d020304]⟩,⟨2,0x808638e95a32cc4423e670,0x1100100111102,[.raw 2 0x17df55f 21 0x5360f340a300a22021d0218021204110a11013502]⟩,⟨2,0x344c4e018079eeeb7fc66,0x1001101110201,[.raw 2 0x1f5d5fd 19 0x535053405320220041802130212050f013602]⟩,⟨2,0x854f384638e66fe8c8eaea,0x100101211001,[.raw 2 0x37ddd7d 25 0x1300205341e2d0a2c0f2b32231e22021d0e18020e020d1e15]⟩,⟨2,0x23906004b55b5a91b3f974,0x1101100011102,[.raw 2 0x175fd5f 21 0x53605340532021d04180412050d01350224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11204.length) := [(0x1a5fac3087bf3c477c9090,13,18),(0x1687eaa072fffa693e4fce8,13,19),(0xfa82e81284565aaad7d414,13,29),(0xecd6233e54b5d9019828a8,14,18),(0x1400ee63cb3ec63c2bc96d2,14,44),(0x12c9ccd970dd06372d0200e,14,54),(0x7f11322927ba8522a616a0,15,15),(0x498bb619b607689055e668,15,26),(0xf50a658dbbc17d12cdd64c,15,33),(0x27df3e74bb8ae0bf1e38770,17,18),(0x29aa565fa3249280834b54,18,18),(0x266a24096d8aea61bd226a,18,39),(0x2484fe30806a2300609b82,19,49),(0x25eea1ddf8a9967e1a3e6b0,20,24),(0x2f296ffbe222f257c621b2c,20,25),(0x5bfb01ba7f057c7a82f580,20,32),(0x7a3af30139299d5d7a162c,20,48),(0x2849cbf5397b8e5a06eec1a,20,51),(0x1d9a27a3c6cb032b3658ad8,21,25),(0x3eec66a49d5ee26b714dea8,22,54),(0x2fdd81b6bbc50be8b7bd94,23,40),(0xfbbd14c587cc253366be40,24,32),(0x346cd979110e3759ff56de,24,38),(0x30dc285a767fbd69c33812,24,39),(0x217a7187daf81355c042da,24,40),(0x18f3fdeeac1dc05e6c8536,24,41),(0x5d114a7f253377a1073fe0,24,42),(0x6b7f2a1c534c8237f663a,25,40),(0x1d6ecfbaaf245188d0a6b0,25,41),(0x1c9f87cab50f6f5d822daa,25,42),(0x2f5fff86cf33320eb81cdc,26,41),(0xab87a2b9d227fcebe33c04,27,29),(0x1b8c26a2b10ea9aee6e620c,29,30),(0xbe3f82188c944043968df8,29,33),(0x17c45550de92c5aeea95928,30,32),(0x1939553481f232a1866174c,30,52),(0x52daaf8ca1d052319ccbf56,31,44),(0x15c0c31dda337c7d0ab47bc,31,50),(0x101e7a222dde247a48269ae,31,52),(0xda9fe42425cb4d0a9ce0c,32,32),(0x810d64fc27eb641e1f35f8,32,33),(0x331a4311d2483432e828e6,32,41),(0x87043efcd963c3139441ae,33,54),(0x12fb0d3907dc2b63227e494,34,38),(0xa31c9a83829fa2b94b4f4a,34,41),(0xcf4da6377eb229e11404f6,36,40),(0x8c092cc489436332c6869c,36,42),(0x94bfbafd24960545e2d7d8,38,44),(0x4d6a23068e8854b4de1191,38,45),(0x24a723f0531bef6b0513c0,38,48),(0x507f5632f14c7c491b5583,38,54),(0xb8f5d0087b06a33bf2117d,39,45),(0xa8eb367c6455c891ac3694,39,50),(0x184221c7b4590b3b705836,39,53),(0x1b9b0c6460bb8772b2b76c,39,54),(0x53098261b35bf2b79224f9,40,44),(0x6ed4ce8443c510e7286df5,40,48),(0xa101348fbd5e612aae8711,40,53),(0x1725a5e3a7b57cf28a84e0,41,48),(0xb6b298f9e84d6fd8536900,41,50),(0x16854c6380767e38992250,41,52),(0x5cf256bbacea024c55418b,41,53),(0xdb40db11ddab3103aded7a,42,44),(0xc3e5d833049cf722e5ce80,42,45),(0x610ba7bf7e95482ae7248f,42,48),(0x37a62f81f19313496ed3c,42,53),(0x436cfbe2741b5d99444e0d,42,54),(0x26c6380726a8137b1e85aff,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 112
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
theorem conclusion : AffineWireTree.Solves t11204 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11204

namespace W113Vega13.C00.N11206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xdc9b09b1456b78c2334d6,0x110021000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x9cd0da8d2dfb6bf327246,0x110012000011,[.raw 2 0x35f7ff5 23 0x1370205360532052d052c02200219041802110a030a13]⟩,⟨2,0x4b97cc62acca4313fdb1c,0x1012010001011,[.raw 2 0x1df7f75 19 0x12c0205370532052d0a23021d06180212050f]⟩,⟨2,0xb89c7ffe542ecbcd79f28,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x1dd4ce676cdb050cb46dc,0x1010010001211,[.raw 2 0x1df7f75 21 0x13402030405370532052d0a23021d06180212050f]⟩,⟨2,0x13687db9f4d48de09e26,0x1021010001011,[.raw 2 0x1f77f75 25 0x12c0205370f360a330f2d14230820021d0618020f020d1915]⟩,⟨2,0x14fa29fcef19239455276,0x1001210111001,[.raw 2 0x1f7757d 33 0x4b344b3301c83001962c0229032832221e1d018c18281714161e1302f719012d02]⟩,⟨2,0x192660cbb115312fc26e0,0x11010200110,[.raw 2 0x3d77fd7 23 0xa3505330f2d052c1e230a22021d08180f110130020c04]⟩,⟨2,0x334574ab2b17003d9b70e,0x1001210110100,[.raw 2 0x1f775df 25 0x5370f360a330f2d0a230a221018040d19110130012d012c06]⟩,⟨2,0x10d38a2a389bd8cfe5bae,0x110201001011,[.raw 2 0x35fdf75 25 0x130012d012c0605370f360a330f2d0a230a221018040d1911]⟩,⟨2,0x2cfe54545739b1aff9162,0x110100200110,[.raw 2 0x35dffd7 21 0x12d02220405370532052c0220021904180212050f]⟩,⟨2,0x6a34b347a44c4872010,0x110101001210,[.raw 2 0x35ddf77 23 0x12d0203040537053605340a32052f0a23021d08180a11]⟩,⟨2,0x42674e59e2bc301b678ae,0x1011020001011,[.raw 2 0x1d7ff75 25 0x12c02193705360f3305300a2d062004190e18021304111415]⟩,⟨2,0x11995934efe0e1571b3e,0x100121110100,[.raw 2 0x37dd5df 25 0x193705360f3305300a2d062004190e18021304111415012c02]⟩,⟨2,0x449afb05cbc8be40d942c,0x1020010000111,[.raw 2 0x1ff7fd5 21 0x134020537052d052c0a230220021d041802120511]⟩,⟨2,0x17c11534b978bdb76b246,0x1010020000111,[.raw 2 0x1dfffd5 21 0x134020a370530052d052c0a23021d061802110511]⟩,⟨2,0x537f06c629ba3dd96a2bc,0x120011000011,[.raw 2 0x37f5ff5 25 0x1370205360a34052d0f2c0a230a220620041d061804110f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11206.length) := [(0x1e38654b30a40ada303a34,12,17),(0x97e039c752d3ba43a08a,12,39),(0x43c8aaef2beb7df861754,13,19),(0x16cf7184c0cdac36db3e2,13,44),(0xb70316a9aa532329871c6,13,50),(0x745c7123d09765eb45a0,15,22),(0x7d4700e22e75354c7f54,15,32),(0x3644f5e4a930ac9e5bafc,15,33),(0x1393182357425053f3e52,15,52),(0x4d8e35676ac1661f35a96,16,50),(0x6f83d3cf62dcb86b5d30,17,17),(0x84d4371a62737d2bfa1d0,17,19),(0x211a4ca00075393048c22,17,52),(0x4d20c96c01489fac9d9e8,18,18),(0x3974fdaeb9c424de3f98,18,39),(0x26843fa6e2711e2a7a17b4,19,50),(0x9fda9e39eef7f1ee94538,20,24),(0x1efae8e02a028409788b0,21,24),(0xc53cec1aa5c7c07d0d20,21,29),(0x88f8d58a3769bc7ed98ba,21,55),(0x653ba487ded76ed6620c,22,25),(0x7d6105db1b09893badd9c,24,24),(0x285ceec69091881de088,24,41),(0x92741299b7ad6177fd28,24,42),(0xceeeff9817c284b7d3f56,24,54),(0x51362bd0cc701099dbfdc,25,25),(0x61ee875d234705ee84de,25,39),(0x15f0381bb5084eef37744,25,53),(0x5fa398ff3eed812dbd328,26,29),(0x590a9bdeef5763eea3f30,26,32),(0x3fc1827be246c7cbe5a090,26,34),(0x4b3060e7799700111d0c,26,35),(0x18a23243314201d3f37ea,26,41),(0x199766cfb55b2198e24a58,26,44),(0x1e49bd0e620c373fe9dfaa,26,52),(0x816185fd74aa292cea904,27,29),(0x90a9aa466c63aaad6accc,27,34),(0x4d8e35676ac1661f35a96,28,55),(0x7ecbbb91d2782fa948164,29,30),(0x76b174ddad63a7376dff0,29,32),(0x4f2aae73cdcf20613460,29,38),(0x1283212f7f40367364288,29,41),(0x98c732cc8b2dc8148d280,30,32),(0xf588cdccead245abe85b8,30,35),(0xb26e49037abb1fa5c0964,30,44),(0xad2871056c806c2eb7330,31,34),(0x4d163acd6e1f818f74450,31,35),(0x2eb028149996b418a336e,31,44),(0x289d5e92a27411cf4408fa,31,52),(0x5de1744d7c3b4f133cabc,32,33),(0x57159e9f4254225248d40,33,34),(0x1fb970d01246e50f621d00,33,35),(0xc17c59ce65a3f1d69a8c0,33,44),(0x84abc65e836124f7613b8,34,38),(0x2d4be7efd5e0c4f85ba26,34,41),(0x3bcf742341844ddbc8b9a,34,42),(0x2caa4d9ba2e472f2d0c1c,35,39),(0x9126dfda975e1623c49e,36,38),(0x681c0b2e5b898d61e25d6,36,40),(0x2157f3cb9c9f31cf08492,36,42),(0x31e8f45fd4af3d3e842d8,38,44),(0x6e425d9961c1493cfaff,38,52),(0xc5cfd4a332027f9bc569,39,45),(0x171af6d736ee12accd161,39,50),(0x333a1a7aad142e4101102,39,55),(0xe52637f2d31ce49c4711,40,48),(0x33845b13d8d419aaeac21,40,53),(0x892240d68168ace1a164,40,54),(0xcca6295522622710e779,40,55),(0x10d4ce9d5843f7c489004,41,44),(0xc9119adde91b0fb17fee,41,48),(0x4953a42b5008120b6342,41,50),(0x86999dab68f330dabd1c,41,51),(0x26933c941130834aa3c89,41,52),(0x431505728e12b5513003,42,45)]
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
theorem conclusion : AffineWireTree.Solves t11206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11206

namespace W113Vega13.C00.N11207
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11207
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11207.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x16c7e3d180a823e08c1fc,0x12011000011,[.raw 2 0x3df5ff5 10 0x135020137012f012d06]⟩,⟨2,0x478b726f3e2e44d49c984,0x112011000011,[.raw 2 0x35f5ff5 10 0x135012f012d06013702]⟩,⟨2,0x8c5f1fd40fe14cbdb60,0x110101000210,[.raw 2 0x35ddff7 29 0x12d02053705350534283205300a2f052c012802200a1a021912182819]⟩,⟨2,0xdf37b0ca3239a185be94,0x110201000110,[.raw 2 0x35fdfd7 33 0x12d024b344b3301c83001962c0229032832221e1d018c18281714161e1302f719]⟩,⟨2,0x39920759f21b0b75ee042,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x1f2f580fda24a0c40f64e,0x110211000011,[.raw 2 0x35f5ff5 12 0x135012f012d022408013702]⟩,⟨2,0x978ef3e3ff6335bd7b26,0x1011010001012,[.raw 2 0x1d77f77 23 0x12c020a360f3305320a30052d02200219041802110f13]⟩,⟨2,0x1403be7f06fec9549696a,0x1010010000112,[.raw 2 0x1df7fd7 8 0x134020130020904]⟩,⟨2,0x853a9f38fc9517814980,0x1001010111201,[.raw 2 0x1f7757d 29 0x53705350534283205300a2f052c012802200a1a021912182819012d02]⟩,⟨2,0x4782eb502cad8154adba,0x11011000012,[.raw 2 0x3d75ff7 10 0x1350201370131013006]⟩,⟨2,0x86f7b2e79d9f0d151d6a,0x110010001112,[.raw 2 0x35f7f57 8 0x133020304013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11207.length) := [(0x1f05ede3b7b10dfaaa250,13,16),(0x10def65cf3b3e1a2a3ad4,13,19),(0x1c9442b3bbcff1bafd78,13,22),(0x1368526153b04003af34,13,26),(0x2c0558cbab70b5cc4aa1c,13,33),(0x9266262367b9ffc95c6fc,13,35),(0x2b10120b552d1387d65cc,13,44),(0xfb6986afab6b4e618176,13,48),(0x63c9424463d909bbf91a4,13,50),(0x2f63d885352622a39210,14,48),(0x8e34012a87f5658fb030,15,26),(0x5035763596816053e0fe0,15,51),(0x2e02815f671ff9b8774da,15,53),(0x4703f82a37862d9478f4,16,25),(0x4a3dd744018f61f1b324,16,33),(0x4ce7d34ea99d393185fe,16,47),(0x42804e02d43a4cb971282,16,48),(0x578ed012d7491223f83a8,16,50),(0x12873de95ddd2568a560c,17,17),(0xb72ca1bb3ca5b0af3ccc,17,18),(0x67e9e02adc45f9fea4bb0,17,45),(0x2064a81aa2a1c114859c4,18,18),(0x790337e43b12a06a9ce,18,39),(0xfb05ff3de51a68ed4940,19,25),(0x1c7e293f4c12f1123bc08,22,25),(0x307048f2159e06618178a,22,48),(0x897f7fc0afc2400d5ab0a,22,51),(0xb24f2f61fa7eed58c4d4,23,29),(0x49e5292272e085cf5ca94,24,24),(0x255a11649547110227ec,24,40),(0x7c2c7e5c6afd06337e3ea,24,52),(0x186b670d853c24ec15994,25,29),(0x3e0d23e9b9db96eacb1c8,25,32),(0x37d1a689029c861e9e544,25,34),(0x5a93586287abcf9bbf32,25,41),(0xb23d95ba69beeb5652d82,25,44),(0x96f984e8905114d3f2ea,25,52),(0x6b97a5f593486f2974046,25,55),(0x4193cdfb0e8986537d374,26,35),(0x2c509a1836769cd67ba62,26,44),(0x1fa07b5dab5ce0a3aba2a,26,51),(0x2fd00c28d04190541fcf4,27,34),(0x273061f5bd6a861c7a688,29,31),(0x406a5d96e52a08dd808e,29,38),(0x33014b6a52800a2a3e3a,29,40),(0x741839ade91630a613c,29,42),(0x46576156db631ce3e6a34,29,46),(0x537a15eaac629afc14d42,29,51),(0x346d8519bd4f8fa8686ca,29,53),(0x34f26f2de87f45dea7c24,30,32),(0x3f8b9705d5a3bcb363a46,30,44),(0x1c8b871088f1887356fd0,30,52),(0x5cda7647e0780ddf2cfc,31,32),(0x135b73ac7841bbc31720ec,31,34),(0x7e45b31c151f51ba434b2,31,44),(0x8f096ee1c1dd1e5ff581a,31,52),(0x369f2d8826cd7294cec8,32,32),(0x144e61f269724db3c36d4,32,33),(0x2537c6f05f4a7482d040,32,40),(0x16e0d82a304c70c694d9c,33,35),(0x38d164768d43d2348d0ba,33,44),(0x3b1434f79f4a0a977b668,33,48),(0xc4f7a883df9a94569da,33,51),(0x1b1a20255445cfc9dd59c,34,38),(0xfe8d450b8cc6db638970,35,39),(0x87752e66d1b8bc91e74e,35,41),(0x156f3028f4bddcafb32d8,36,38),(0xe3d0c29e87166b574062,36,40),(0x8af90c801d26102fdf46,36,42),(0x17330558c70b3a2dfa591,38,44),(0x3a85d8abb605a0fdf2dc,38,45),(0x2a855796c494a4c0369a,38,48),(0x9f0089e38ceacfe7e623,39,44),(0x638211ec6694bf173420,39,45),(0x20283174642a7ea898a0,39,48),(0x4926edb29edbe84243c,40,40),(0x27adc8d48fff9913b05a,40,44),(0x2aea9f7b75c5b5b982f7,40,52),(0x77c4e843a7596227e59a,40,53),(0xba56139b6a0afd25049f,41,51),(0x100b8951d776f6d7dacd8,52,53)]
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
theorem conclusion : AffineWireTree.Solves t11207 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11207

namespace W113Vega13.C00.N11208
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11208.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3f41b5821ac6a94c4d0,0x110101000120,[.raw 2 0x35ddfdf 21 0x12d0205350533052c0a22021d061902181e030f11]⟩,⟨2,0xfcda6c69c6042c20950,0x110201000110,[.raw 2 0x35fdfd7 27 0x12d020f340f3328301e2c01290a22061d1c180817041606124b17]⟩,⟨2,0xc4e0ffe791b22c5837e,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x767c42802688c3dfa48,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d02030405350533052c0a22021d061902180f0f]⟩,⟨2,0x8fc7d56770e27ac1248,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0xad65cda0a342410a264,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205350533052c0a220620021d02180f0f]⟩,⟨2,0x1c49da62ab40347ac52,0x1001210111001,[.raw 2 0x1f7757d 27 0xf340f3328301e2c01290a22061d1c180817041606124b17012d02]⟩,⟨2,0x7076322b866bd7b132e,0x1001010110021,[.raw 2 0x1f775fd 21 0x5350533052c0a22021d061902180f0f012d020304]⟩,⟨2,0x6a684208983a1eec85c,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x84e394768c7e6ee977c,0x1010010000112,[.raw 2 0x1df7fd7 8 0x134020130020904]⟩,⟨2,0x56854235438bd0b594e,0x110010000211,[.raw 2 0x35f7ff5 19 0x133020532052d052c0220021904180212050f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11208.length) := [(0x15492ceb686ca4dd014,3,39),(0xd06115609ea31ca964,13,29),(0x10d7a67c72b8c98f5b74,13,53),(0x26a84fa8a13d39ef1f76,14,44),(0xb5ed8f6fe7c36df8208,15,24),(0x3838beac305130f0ca0c,15,51),(0xa1ba65d3da8328772d8,16,50),(0xcc0f12b9c3b8271a68,17,25),(0xd4d73e337effe22308,17,29),(0x62c97db6327874bfa2,17,39),(0x158cc3bca0808f2805be,17,44),(0x2a08796016b058353b46,17,47),(0x93a7404288b3b881a8,17,51),(0x38c5626667632aa3e010,18,45),(0x6fb46fe4e91716ef1c0,19,25),(0x160fd38882e338907714,19,53),(0xcd6106518cef88cc69c,20,25),(0x13dbff23019a5af73eda,21,44),(0xc049f443c3e72cd2478,22,51),(0x2731aac47c502411ec44,23,34),(0x3235aabffd6d478321e,23,40),(0x4ed3864563962a30040,24,32),(0xc8426999d1d93c598e4,24,34),(0x3873558bdb060898ca6,24,38),(0x1478541bc435a2b38ba,24,40),(0x3b98f4f9fcb9d385f48,24,42),(0x321adb597da76364384,24,47),(0x5e9201d67bb8534f448,24,51),(0x1f3b2f163d3aac727d60,24,53),(0x2054cb2904ffc1b9580,25,25),(0x19c01fd604ac43bef7e4,25,29),(0x1ff7bc5640b95e87e38,25,32),(0x5c966a397f310eae70f4,25,35),(0x3bd017c47c68f2c1efc,25,38),(0x13f6a781c0dedc5cc6e6,25,43),(0x12ec8b7d8af5bfb0949a,25,44),(0xd4d61496e4a554ab24,26,29),(0x1cb1f0e9694bf4102e06,26,44),(0x18f76e27a811c1a01a92,26,51),(0x10a7e6ec90ced119dec8,26,53),(0xeceb3c7012c31c7b3fa,28,44),(0x1cfb34469d2762b02b42,28,51),(0xb7f3219ed590a7efb7c,29,31),(0xe041bf964a825401844,29,33),(0x28048b3940586b4dd02,29,38),(0x6dcb470b06ece807a6,29,40),(0x2a9f0f30990f8106d8,29,41),(0xe31998c2c8e93ea098,29,42),(0x8e5eac51b4ee3e278b8,30,32),(0x1d30f8d2719400309b38,30,35),(0x27bf2229ee995b99af8c,30,44),(0x4568d2297ef59d480d8,31,34),(0xc7339fad7c992336cc8,31,44),(0x139774b20b16af46a666,31,45),(0x14b87483617d19cc9a86,31,53),(0x1022e4e479b2662bce40,32,32),(0x7192d06abc031768f04,32,44),(0x3afc6a4640b85bc505d0,33,34),(0x1130d57f435a96f080b4,33,44),(0xeb56339ca1ab2dd7758,33,51),(0xc96399258edf2ed3e68,34,38),(0x8d5d0feb7ccd3f27a00,35,41),(0xcc0826356b1bba1f74,36,40),(0x6395f3b56e1f276e08,36,42),(0x9fcf61225a989ea68a9,38,44),(0xa9aaf8091a1793838cc,38,45),(0x51cfe5763ae2f6cb755,38,48),(0x5ab87be8d809e4a9d7e,39,45),(0xf58081993d6c7a6675,39,48),(0x1d4ca29e44496a6f467,39,50),(0x2475f0bf9cbbc77944,40,40),(0x34b4573e5ca5e6c4a97,40,44),(0x44619398bebee579939,40,45),(0x1b728aa9c7994375f4c,40,48),(0x707c5a18673ddc2d03d,41,50),(0xe27a246a8a864e0cc1,42,48),(0x4f017e25025711f7f7c,42,51),(0x169b028f7ef6f48c0b7e,47,47),(0x10d7bafa9575fc0f54dd,47,53),(0x1e94b6c2d298b9c633f,51,53)]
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
theorem conclusion : AffineWireTree.Solves t11208 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11208

namespace W113Vega13.C00.N11210
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11210.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xa34babd74391775a0,0x110201000110,[.raw 2 0x35fdfd7 31 0x12d02193305301e2c0128322432220a1d081a0219181812170a120a00691b]⟩,⟨2,0x3f53afe36fc6e0fb8,0x110101000210,[.raw 2 0x35ddff7 27 0x12d027d320f300a2f192c03280a230a22181a0619381814046417]⟩,⟨2,0x75ced05046ad228ae,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201350222020306]⟩,⟨2,0x9325e1d2cd6ee703c,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x395dee7b3f23b6c98,0x110100101120,[.raw 2 0x35df75f 10 0x12d0222020306013502]⟩,⟨2,0x8b3d7203f04f30fba,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020c04]⟩,⟨2,0x328816907bf0f492,0x110010000211,[.raw 2 0x35f7ff5 19 0x133020532052d052c0220021904180212050f]⟩,⟨2,0x6e4f9f47a515fb1da,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0xd0ff0990832bdaeee,0x1012010000111,[.raw 2 0x1df7fd5 19 0xf320531052c0a2b0a22021d08180f0f013402]⟩,⟨2,0x11f6acff60913ee292,0x1001011010021,[.raw 2 0x1f75dfd 10 0x13502012d0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11210.length) := [(0x326df3f123c1b8baa4,4,13),(0x1570e58faaab97fcec,4,17),(0x4590da25f51227cbd4,4,49),(0x3c4131978ef6485a50,12,19),(0xb69b5269f84c3e118,12,47),(0x221a4a983079d9cb0,13,53),(0xb44541b9f46ba4d80,14,34),(0x1f5a405832bc7727d8,14,44),(0x3f41acb6c198635a4,15,17),(0x2d3438bda51c3d043c,15,24),(0x52e6c37476fa091f4,15,26),(0x1a588abef8b5f5fd38,15,34),(0x8fda42046dec78a6d0,15,50),(0x556febde0a04e99c4,17,36),(0x12823cd746f01d1d36,17,45),(0x42d9536afe2902308,17,52),(0x48be1e9dd899ac4f6,17,53),(0xb65d93fe0cc0b8b0,18,34),(0x36895a60e7811bcf0e,18,52),(0x18ee2efc0d2cabb132,20,51),(0x2776d2556e2eb3e04,21,24),(0x61623e9d51c372d30,21,51),(0x478ae1be8d1d7d1f0,23,32),(0x12d9277f1327c87158,23,34),(0x1256ab0b6a7ef0ac8c,23,51),(0x5c2f616067de81234,24,24),(0x12417cf33185278d6c,24,29),(0x2a206d72242cbe5bc,24,32),(0x13dfef1efd1e91860,24,38),(0x1d2da46ada454d07e,24,40),(0x25da5a48b648d141c,24,41),(0xf404816f93eef53a,24,42),(0x16d20adefbb6224bcc,25,29),(0x2520d0af6ad8d3a50,25,32),(0x21e58a6a89985a184c,25,35),(0xdd387d300637be40,25,40),(0xa0336aec9e1541878,25,44),(0xde9b326a95228a808,25,50),(0x261988683e75daaab4,26,44),(0xd629ad5739d9b217a,27,51),(0x788e823ffc0511380,28,32),(0xdc03d0231713691ba,28,44),(0x5ba7cc4547c62fd28,29,29),(0xbe8a309bc4c433ad8,29,32),(0x189910223883055d0,29,38),(0xfbbdf8ecc40f8af0,29,40),(0x372310fd764dfc5752,29,50),(0x2a5f99addbaf5d078,29,51),(0x13b3f361c82195e2e,29,53),(0x3904dda0c272ff1180,30,35),(0xbcfb96f7e1688091c,30,44),(0x240ee5f3926b8ede38,31,34),(0x5ff07d238734f0c9c,31,44),(0x53a4161227bef66962,31,45),(0x15bbf2ae8bf06d1c,32,32),(0x15727a1c593a2afe2a,32,43),(0x4571678b60197d3a2,32,44),(0x395ae4380e180264e0,33,34),(0x2fa0b8569f72ca1be2,33,44),(0x1d802c2a75b5c91a2,34,38),(0x76746635a25db0866,34,39),(0x562f36b45ce724d60,34,40),(0x59975057434370bb0,34,42),(0x2d985b6b33d386040,36,38),(0x1982546b1cf68396fe,36,40),(0x513ac185d5afbc6b7,38,44),(0x219c6c26230ad2de3,39,45),(0x2182f5eef6819b423,39,52),(0x15d205463d974c1a,40,40),(0x45085e84e385f1beb,40,43),(0x5b2334ecb5fe31151,40,44),(0x77fd61aa5619058ca,40,51),(0x72a4b278069d47f9b,40,52),(0x7960a060750f93f80,41,50),(0x42f5eabad8ed2dee8,42,44),(0x18a93b244bef78bc5,42,45),(0xad5b8274640564e92,44,46),(0x54b0de62da945ca43,44,47),(0x15c8f66419aa5af7ab,47,47),(0x3260a8a4e8efc180eb,49,49),(0x1478d5b3c287f1c718,49,53),(0x77bd9da46ee06b35ac,50,52)]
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
theorem conclusion : AffineWireTree.Solves t11210 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11210

namespace W113Vega13.C00.N11211
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11211.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x10ef0180e6cc55d1187c,0x110201000110,[.raw 2 0x35fdfd7 31 0x12d02193305301e2c0128322432220a1d081a0219181812170a120a00691b]⟩,⟨2,0x352919952eed77b4e0b0,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020c04]⟩,⟨2,0x89c157a45d9f3498440,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0x1706e91dca6335b3579a,0x1012010000111,[.raw 2 0x1df7fd5 19 0xf320531052c0a2b0a22021d08180f0f013402]⟩,⟨2,0x53a54bb475795c9c6b9a,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0x682f6a66641f6db3dd9c,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0xaaa623d716011d6c59a,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020404]⟩,⟨2,0xc70086b54dac25aa41a,0x1010010200111,[.raw 2 0x1df7fd5 23 0x5350f32052c052b0a240a2204190418020f0a13013402]⟩,⟨2,0x7f215f83ef58280ab92,0x110001000211,[.raw 2 0x35fdff5 22 0x13202012a01290128012701261421141a461801af11]⟩,⟨2,0x1d7ec8c8cc105957f784,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x25ca41497e410fd1f454,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013502]⟩,⟨2,0x582e9b2f137b3a633a2,0x1201010111001,[.raw 2 0x1f7757d 6 0x12f02012d02]⟩,⟨2,0x2c12106e8de1907ad48,0x110100101200,[.raw 2 0x35df77f 19 0x135020a320530052d052c02190618020d050f]⟩,⟨2,0xe0446fe7a00905bbda2,0x1001011010211,[.raw 2 0x1f75df5 19 0xa320530052d052c02190618020d050f013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11211.length) := [(0x150150be34c6dc28ba0c,13,14),(0x222e244fe1755685d308,13,18),(0x770767d0bc70196e97c,13,31),(0xfd763784c16f966dcfc,13,33),(0x2e61b8a7877dfc16a462,13,44),(0x150150be34c6dc28ba0c,14,24),(0x3e5a8e8b7d391961c27c,14,44),(0x170fa32f5608e111f24,15,17),(0x4d7184ffdec9120b600,15,18),(0x1ced8e6d263168669868,15,24),(0x1b311874c58762ea6338,15,26),(0x13b2d35db40fd17ec32c,15,29),(0x5c4b7bcd9f694c2c7d2e,15,49),(0x1bc62e24bc6b0d58eda0,15,51),(0x9ac3146f80f9e8d07d4e,15,53),(0x9932cfe0ddbdc813f5c,16,17),(0x1676a4a180c253263acc,16,26),(0x2cd5471ef3a998268462,16,44),(0x314bd4ed1550ee8daa34,17,17),(0x1e290299b9e6ec43d3f0,17,19),(0x1b1abc568e6649b9090c,17,29),(0xc96a1cc2e4c75b35c8,18,19),(0xe0f9e3544be883cdc2,18,40),(0x2be8fe2efa404e516a,18,41),(0x15a11dae807a30cc3488,20,25),(0x398476a22646100bba0,20,26),(0x13de0783ce46d8d16cfc,21,29),(0x1748ec6b5111bd29d74a,21,52),(0x138d73efecf8efa31414,22,24),(0x1998b56c7f5c99eddae8,22,51),(0x6eabcb6fbad0619c8604,23,25),(0x3420cf073aafe5ac148,23,29),(0x1c8d80e88d9e6cddac38,24,26),(0xc60642bd9b79cbb3cfc,24,38),(0x4a2d76ba327e8c2c714,24,40),(0x11408e70ac35eb5ca0f8,24,41),(0x9e4d63e39119587fcba,24,42),(0x324d29fb951fe3d55844,25,25),(0x33f9db0dd44b4fd9c58,25,28),(0xc7f0419e29bcbfa04b8,25,29),(0x5f11083b6f7b8655fa8,25,39),(0xa50931a2bca25229700,26,26),(0x314a101aa3c8fd022190,26,33),(0x7f461defe1a0f4053224,26,44),(0x37e4e63a9d845067d0fe,27,51),(0xd758220828fe16d9408,28,32),(0xef81e274f8e2747efb8,29,33),(0x45209e25a8d615e0f54,29,38),(0x9b19b5cfccc1ccb6f34,29,40),(0x1255bf33778b12eba388,30,32),(0x3b5ca55c8a2f2a7084b0,31,44),(0x1a856be18d8133ca63c,31,50),(0x94cf5965fd770b0d0a4,31,51),(0x13f6c0da29ce3d80194,32,32),(0x111713e126a2d8da1b8c,33,33),(0x7dc7ccf47ddb132e34b6,33,44),(0x1c29b073e6009123cfe4,33,51),(0x11e644950cd7551338ae,36,38),(0x3a5d0051561c026d469e,36,40),(0x281cb30e4faaf4185642,36,42),(0x18c4cde5fdb90e8468bd,38,44),(0x9f30b33923549e1604e,38,45),(0x100a1a61b7aca5818a95,38,51),(0x1dda4fde98e668089e2d,38,53),(0x7a6211f3fb71529cdbf,39,44),(0x6f2409ba359283ac1f,39,45),(0x11dcd1f0e5ad773af69,39,48),(0x185c1955bb66af060504,39,50),(0x934fe03ff68638f8bcf,39,52),(0x2aaec1920cbbc3c1f3,40,40),(0x1324751e5db63f49d276,40,44),(0x2c8a836318f54711c68,40,48),(0xe8cbc9c1508817b164a,40,52),(0xec03f2ceca35ab6bff,41,48),(0x41ce6f3e951d1d7e99e6,41,50),(0x235cb47f49581bbbbc4b,42,44),(0x11d91c668fd8787f44e3,42,51),(0xad6d9a296b84b83c0ff,42,52)]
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
theorem conclusion : AffineWireTree.Solves t11211 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11211

namespace W113Vega13.C00.N11217
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11217.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x10c1ec7cd46117bdefcb8,0x2010010000111,[.raw 2 0x3df7fd5 8 0x137020133020b04]⟩,⟨2,0x5af5316f770a0da445a0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013302]⟩,⟨2,0x2fd7465a8cfbdfa26c72,0x1020010000111,[.raw 2 0x1ff7fd5 21 0x137020a340a33052c0a220620021d02181e0b0f11]⟩,⟨2,0xbd6f17b3664766117a4,0x1010010000211,[.raw 2 0x1df7ff5 21 0x13702053505340530052d0a23021d041804110a11]⟩,⟨2,0x9e741606b3cc29bc1a5a,0x1010010000112,[.raw 2 0x1df7fd7 8 0x137020130020904]⟩,⟨2,0x2b26ba59240902049388,0x1110010000211,[.raw 2 0x15f7ff5 23 0x131020538053405330a3205300a23021d061802110a13]⟩,⟨2,0x5848ae76a212d1054afa,0x110201000110,[.raw 2 0x35fdfd7 31 0x12d024b3701af30192f7d2c022a0229012832221e1d0a1a64181417029319]⟩,⟨2,0xb01524f103583bf2de66,0x10110002110,[.raw 2 0x3dd7fd7 10 0x1380201330132012f06]⟩,⟨2,0xd6883797823651ffae0,0x10110001120,[.raw 2 0x3dd7f5f 14 0x138020136013301320222020b0a]⟩,⟨2,0x526fb1527ed89ed7c10,0x10101200110,[.raw 2 0x3dddfd7 35 0x37385f375f340196335532413001be2d012a462301f02216201619261801b41b012f02]⟩,⟨2,0x33d41bbd87a62e262acc,0x110100101120,[.raw 2 0x35df75f 12 0x1350133012d022208013602]⟩,⟨2,0xece2d15887718f1c85e,0x10100101120,[.raw 2 0x3ddf75f 14 0x138013301320222080136020b04]⟩,⟨2,0xb3a24324e511be2ba23c,0x1001011010021,[.raw 2 0x1f75dfd 12 0x1360201350133012d022208]⟩,⟨2,0x407daa8fa53f81742396,0x1101011010021,[.raw 2 0x1775dfd 14 0x136020b04013801330132022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11217.length) := [(0x44fb510ebb5f54bc940e,11,39),(0x13d47582f04b36d04fb0,13,14),(0x11bc5f6bdc8f4695fbb4,13,22),(0xe65bbfcad1fe94f338c4,13,24),(0xae9794ce5592a4619230,13,26),(0x1737610e368cce1c50bc,13,27),(0x2686d8b54e759c237940,13,29),(0xfc73ca52c677f0066c8,13,47),(0x146486e58e93874ffde0c,13,50),(0x378e269ede3f46d42ad0,13,52),(0x145540180a1a4edafd214,13,53),(0x1dcc4d624a4bb1fb5b9d2,13,55),(0x15f0419d9f7844d205c6c,15,24),(0x2c9cefbcfc2ae72d774,15,26),(0x204b46cc45ee64d02532c,15,50),(0x58bafb416b8ebcb66578,15,55),(0x3a580264c33c0aafee4,16,18),(0x7e9d9f327cc1c75628d8,17,17),(0x302c255901903f3f66ea,17,45),(0x177445b892802f879f1c,18,18),(0x1384292af473bc70337cc,21,34),(0x16fb79cbc144f3198a04c,21,35),(0x19c2e769c7a3b1a36c50,21,56),(0x375cfefd50b2527259378,22,56),(0x3278a4f1ec2f3d4a6f7a,24,38),(0x1de4200d72b2547eaee8,24,39),(0x1abd8005cc9ed3a447b4,24,41),(0x105da3d8e97d16940a89c,25,29),(0x1a7b389f3b6c0eec6a98,25,38),(0x3dc43902c4a6e70789c,25,40),(0x6646f5dfbe343a1a1ff8,25,52),(0x570471bc2134c7777224,26,34),(0x2fc6202383198e2787358,26,35),(0xc855865c3d22c2956fb4,26,55),(0x1c5810a7101fb5c45368,27,29),(0xf38dddfc447ccb14c7a4,27,35),(0x303d9eaa7e5e5c58711b8,27,44),(0x14daa2a31f52f9a64b86a,27,45),(0x79a264e230b0f3bf2f60,29,32),(0x7f1bf4fd618ec5c0aa24,29,33),(0x26dfebe700ab2957353a,29,38),(0x2b68adb5b808b9a6508,29,40),(0x7b349918c077d6342d6,29,41),(0x13fb62ef3e6368e692d72,30,50),(0x145752dc15249fefe390,31,32),(0x250c426d93ce806fdb3fc,31,34),(0x10d9bf7359996b37e5d96,31,44),(0x13d05d757c74614284760,31,45),(0x126986633b35d6c22534,32,32),(0x50053761a36ecd9a204,32,33),(0x1d4cfa49f663f2efe7866,32,52),(0x1f4ab2322aa34e11b8e72,32,53),(0x11918c31242aa060156b2,32,56),(0x18bc079c691a82d1369e8,33,34),(0xa66198b9a948ba5fc2e,34,39),(0x76383db06ce8102d6412,34,40),(0x6a396656542f64305398,34,42),(0x19337080790a2e967f28,35,38),(0x5bc353be942628131726,35,39),(0x945e75e9a505fb94dd3a,38,50),(0xd378b0b340ea20302b8,38,52),(0xabf5eeae45109df253a,38,53),(0x29f8881176d6a95e53f,38,54),(0x31c18e6447ff956c1e08,38,56),(0x1ea07c018de20f49f019,39,45),(0x2df2a98c55d69ca57e21,39,48),(0x2fb9cd83adfb6cbee79,40,40),(0x1e7226df155d23a7755c,40,47),(0x281c6b67c7d7bf857985,40,48),(0x10f96cd41f2ed1a569ae,40,51),(0xad66c625786caf1d9cc,41,44),(0x737c9918cf511fd0d4a0,41,50),(0x1d7d01da1b4ee3e8116,41,52),(0x1d43fcb62696d2fcc2b,42,44),(0x41b67edb0d9945d43f8,42,45),(0x1b852cf1b690831fc3c,42,51),(0x2ab2f45f435437d027d5,42,56),(0xc709133430a1639b449b,52,52)]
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
theorem conclusion : AffineWireTree.Solves t11217 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11217

namespace W113Vega13.C00.N11218
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11218.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5ffbc0b2774db48,0x110201000110,[.raw 2 0x35fdfd7 31 0x12d024b3701af30192f7d2c022a0229012832221e1d0a1a64181417029319]⟩,⟨2,0x97be288d6e09dec,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013601350133022208]⟩,⟨2,0x6a613d1fe29eca4,0x10110201110,[.raw 2 0x3dd7f57 27 0xf350f340a330f2d052c1e2414231422022008180a011417013802]⟩,⟨2,0x41593c065ea1a0,0x1010010000211,[.raw 2 0x1df7ff5 21 0x13702053505340530052d0a23021d041804110a11]⟩,⟨2,0xc66d84528c61c28,0x1010010000112,[.raw 2 0x1df7fd7 8 0x137020130020904]⟩,⟨2,0x113b42550b8710b0,0x1001011010021,[.raw 2 0x1f75dfd 12 0x1360201350133012d022208]⟩,⟨2,0x7a7443d338ea75c,0x1112001000011,[.raw 2 0x15fdff5 23 0x138012d012c06053505340530052d0a23021d08180a0f]⟩,⟨2,0x60138a1d3fc4e00,0x1110010000112,[.raw 2 0x15f7fd7 21 0x131020a340a330f320f30052c0a22021d08180f11]⟩,⟨2,0x3381b32d0cf6800,0x110201001011,[.raw 2 0x35fdf75 33 0x130012d012c061e380a37143405310a2e1e2d14241e22061d04192418040f3719]⟩,⟨2,0x1958c547d724940,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11218.length) := [(0xbf746dbce399074,11,18),(0x65d6ac202072c44,13,24),(0x118d4c88e86be98,13,29),(0x6b542d69917d360,13,50),(0x4d263e50ee47a7c,13,54),(0xaa7a85c665c7dcc,15,24),(0x3b68a36411a95ec2,15,50),(0x1405ec2bbde9919a,16,50),(0x6557826a558a1e8,17,24),(0x3887a21436f957c,17,45),(0x6ba1fa5d813dd6a,17,53),(0x144cfa6f6178739c,18,34),(0xb9c7e753cfbbee,18,47),(0x2ba5a34fb54a78,21,24),(0x3340a0df61d6de4,21,29),(0xba96eecb63197c0,21,34),(0x29929e9fa6c4e10e,22,53),(0x16a33f61f868030,23,24),(0x1149e36c9d2f4bc4,24,25),(0x28fbe4b1fbdb852,24,38),(0x138e2d2c6c08b62,24,40),(0xc0786efc6ef37a,24,41),(0x26789f15a100d698,24,51),(0x4dc0939809dfaaaa,24,55),(0x4a3c9942511ec4a0,25,35),(0x144970a82a71ac82,25,44),(0x20af3e05ece7578e,25,50),(0x7065576f6405cb6,25,52),(0x9e3484187c77f88,26,29),(0xda736677897541c,26,44),(0x1012e17d922539ce,27,44),(0x643d8ec1f514cc0,27,45),(0x7ef52792164a850,28,34),(0xf01c60f7067b488,28,44),(0x32aebf2e636827a2,28,45),(0x5cb82b6733740c4,28,52),(0xca6770a0344ba4c,29,32),(0x2fcc0210fa1396c,29,33),(0xef186d6cd64cee,29,38),(0x1717618490937ea,29,40),(0x20b17f9c35b3812a,29,50),(0x2a02f20e2a572b1c,29,54),(0x16ec1a2711a658c4,29,55),(0xaae319a8f16b2f0,30,35),(0x11ecef3ba27a81ec,30,44),(0x31d0d20686f4052c,31,34),(0x150cb0b316ca6746,31,45),(0x17eb3fdce34e9f3c,32,35),(0x368315980401c82,32,44),(0x8cefae18e70a070,32,51),(0x24de309d22143190,32,52),(0x6b3d9911baf3bd4,32,53),(0x7de2e8bb1432410,33,34),(0x162556ec01b7981c,33,35),(0x6739a5d49e630ec,34,38),(0x2c8522126707682,34,39),(0x1afe8574a34d678,34,40),(0x568b07a43ca728c,34,42),(0x1fd7a87ea92af23e,36,50),(0xb21a704cfac3440,36,56),(0x1143de29532bbe7,38,44),(0x1322997d82a54c3,38,48),(0x36f614adeb8452d,38,53),(0x298befe575b9c62,39,45),(0x1bb80fb2acf48c0,39,52),(0xb75ca9b472d8dd,39,53),(0x1a48df293aa4b0f,40,44),(0x6df2df25f1a833e,40,48),(0x355ad7c76bd3a0a,40,52),(0xfaaf685b1ebc93,41,44),(0x2bdba9b3c49c89b,42,45),(0x16c1fc29e20db20a,44,47),(0x2e46ecfc2bb4b9a8,47,56),(0xc33831d783136bd,48,51),(0x90b251749af1227,50,53),(0x4edd772801204438,50,54),(0x5fd988de05ee61,51,53),(0x113128a77a3797ea,52,52),(0x366feb997c4f6bde,53,55),(0x19a051f211de2416,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t11218 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11218

namespace W113Vega13.C00.N11219
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11219.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2520ff0d8b8ebf88,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x411e31e55306918,0x110101000210,[.raw 2 0x35ddff7 27 0x12d027d320f300a2f192c03280a230a22181a0619381814046417]⟩,⟨2,0xbc891acad90670c,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x9731a4f4f2cb0c,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013601350133022208]⟩,⟨2,0x1762f3145f4a17cc,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102013302]⟩,⟨2,0x167916b5deb37218,0x1012010000111,[.raw 2 0x1df7fd5 19 0xf320531052c0a2b0a22021d08180f0f013702]⟩,⟨2,0x514736ea99a48f0,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13102013702]⟩,⟨2,0x12c8dcba3430a3d0,0x110100101120,[.raw 2 0x35df75f 12 0x1350133012d022208013602]⟩,⟨2,0x2776488eb593e7f0,0x1001011010021,[.raw 2 0x1f75dfd 12 0x1360201350133012d022208]⟩,⟨2,0x122bbb4ec1e8e0b4,0x1110010000112,[.raw 2 0x15f7fd7 21 0x131020a340a330f320f30052c0a22021d08180f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11219.length) := [(0xfc71f737f744b48,13,13),(0x1f103a53d1cf16ea,13,24),(0x26df51b3abd1e618,13,29),(0x744a0ed92ffb6dc,13,49),(0xbd595f3c346a1ff8,13,50),(0x25754023afef0314,13,54),(0x65e1a10ca74320,15,18),(0x6085a61fddec9fda,15,24),(0x120521f199722388,15,26),(0x135cea4f8c4441f8,15,29),(0x27bed67880f49ad8,15,44),(0x1928d72967cc9c38,15,49),(0xc6b8a11ab90147a4,15,50),(0x6b6e9d5be1a9830,16,34),(0x8d9290af3e30f4dc,16,50),(0xac04984c1257c04,17,45),(0x11457f0dd5a970,18,29),(0x9125ff02808b590,18,36),(0x2e40f8c72d77d808,18,53),(0x59942e16e362b0b8,18,55),(0x1ebc464ed6489e0,21,24),(0x1155fbe427b077f0,22,34),(0x39629ea3c143b030,22,53),(0x3672f083ae99edc0,24,29),(0x20cf0b96be27e70,24,33),(0x4988948034c3b37,24,38),(0x139b6ed8de9bde8,24,40),(0x295383690f95ea3,24,41),(0x1d3d6e0da2d9895,24,42),(0x285e2b7cb8f99d18,24,43),(0x526496bf35a39ceb,24,49),(0x4746ab56f546610,24,52),(0x81afc3f4adffba8,25,32),(0x8aa32d55047e360,25,35),(0x23dc66edc883b040,26,34),(0x53be559fb93306d8,26,44),(0x360c1739bbe0bea8,26,45),(0x23da553d1c5c4110,27,44),(0x97148a520319268,29,32),(0x7a3362505f4228,29,38),(0x2a7e6156a587444,29,40),(0xbff40b53e8cbd440,29,50),(0x9cf10bf3ef94fc0,30,32),(0xa822efe66a0de9c,30,44),(0x571d913779fc63c,30,50),(0xc393c5318ea02cb0,31,34),(0x61ae572471caceb4,31,44),(0xaaa128770053c4ec,31,45),(0x43e0f35546bfeba0,32,52),(0x9c1479fd48f1688,32,53),(0x12beab3b032d237c,32,55),(0x66353553f98de050,33,34),(0xc2e1f2036f3ac10,34,38),(0x104187b0f46b43c4,34,39),(0x9f1f3dd84ac1ae8,34,40),(0x948184938685030,34,41),(0xefd60263e804380,34,42),(0x8b44491581ccc2c,36,38),(0x26c896f86499b6cc,36,40),(0x1b68dce78235f0,36,42),(0x82e9d9e454cfe2a,38,44),(0xd02bbab5c6f4e6,38,52),(0x8110ea99dd1c6da,38,53),(0x99557b0d8e34ae8,39,45),(0x48a30473672ac86,39,55),(0x42e194f80b0fac,40,40),(0x1c2d9c95af6c914,40,44),(0xd322a8a1e4c056,40,47),(0x19ffda111eaccba,40,48),(0x5b1684c5fb370b6,40,52),(0x5ab61eb221200fa,40,53),(0x32d61e083c05260,40,55),(0x4d7ad565d4be9ba,41,44),(0x7dc6c2cbe27822a,41,50),(0x29af40299f125e8,42,44),(0x402abbf537658468,44,47),(0x7c5cd39281c8b2,49,49),(0x65d1e21aaae448b2,50,53),(0x68eb558671cfffe8,51,54),(0x14ba306b558961dc,51,55),(0x73a26df1f1ab9c14,52,52),(0x57f76ab6d0640b4,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t11219 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11219

namespace W113Vega13.C00.N11220
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11220.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x153e976baf2b8ae4e9f2,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x445348e1afae929989c,0x110101000210,[.raw 2 0x35ddff7 27 0x12d027d320f300a2f192c03280a230a22181a0619381814046417]⟩,⟨2,0x116aa49edc9ff233e7f16,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x63775409db673c89d93a,0x21011000011,[.raw 2 0x3f75ff5 12 0x13402013601330131020408]⟩,⟨2,0x63b269a001b63490db0a,0x120100101100,[.raw 2 0x37df75f 8 0x13602012b020404]⟩,⟨2,0xade072d4fb24dc7caa4c,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x1a7d3073d55f81a27b68,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013602]⟩,⟨2,0xe63789d04553eccf83e,0x1110010000112,[.raw 2 0x15f7fd7 21 0x131020a340a330f320f30052c0a22021d08180f11]⟩,⟨2,0x51891e7e2e45855f6e8,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x144db94d0f59faf1f498,0x21011010011,[.raw 2 0x3f75df5 12 0x13402040401360133013106]⟩,⟨2,0x11f0e74e538bf92b6298,0x1110001000211,[.raw 2 0x15fdff5 23 0x1330132013106053505340530052d0a23021d08180a0f]⟩,⟨2,0x1298df983c174babee58,0x1001011010211,[.raw 2 0x1f75df5 19 0xa320530052d052c02190618020d050f013602]⟩,⟨2,0x10a071aa3cd3659d4242,0x10101000112,[.raw 2 0x3dddfd7 21 0xa340a331e32052c1e240a22021d08180f11012f02]⟩,⟨2,0x21f6c10e6bae4d14a01a,0x110100101200,[.raw 2 0x35df77f 19 0x136020a320530052d052c02190618020d050f]⟩,⟨2,0x8204fe0be97c3d44c88c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x1ff33fbccbc6321da280,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102013302]⟩,⟨2,0x1941caa8575838611fec,0x12101000110,[.raw 2 0x3dddfd7 21 0xa340a330f320f2d052c0a22021d08180f11012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11220.length) := [(0x3285c24385abc0e63b88,13,17),(0x13e03a129db3422cefec,13,18),(0x1e82f9355523fccb74e8,13,33),(0x8916ff1bf2ffc49481c2,13,44),(0xd345c27081d649061d08,14,29),(0x9b91cb6f5e9c2330ba66,14,44),(0x74a9d3b3f92e60154f86,14,47),(0x56c8bce62b72dc173634,15,15),(0x350bf83652744c75c100,15,24),(0x40d18cec179cd70e1fc0,15,33),(0x10d7e068f51218442c98,16,26),(0x334eb871c5d4bfc339d40,16,50),(0x57acf1629cc7822c740c,17,47),(0x6680181aad213213d56,18,39),(0x13dba4f772d3cce8474a,19,50),(0x269c03e717f197b92b90,19,53),(0x295f1b5f768b151d1aa4,20,24),(0xbe717f5ce6eed2ca1430,20,53),(0x1b96a3cc53ed2964a3e8,21,24),(0x9a700f9c5fc65ee4ae40,21,36),(0x5357f6d42fb15a5e59b4,22,24),(0xcb0e3345b80446dde44c,22,53),(0x39e77edff88221ab95ac,23,25),(0x7d14ec79efae35150858,23,44),(0x630aad94727990b1b774,24,24),(0x66927dcef3965aa2330,24,27),(0xcb698a279e36ed24c08,24,30),(0x2b83484ba59993c4dc8,24,32),(0x1e35c91cf08839ed0e54,24,38),(0x34ad5eb47676123fbabc,24,41),(0x10de0b31f5208aeac236,24,42),(0x97df82c55551e3deb7ec,25,25),(0x867f6776b16fec1d1aa,25,39),(0x1bdac72a95df96e97bc4,25,44),(0xdb4ad40d82567ccbaf9a,25,51),(0xa357f72fe9821e371d40,25,52),(0x2a13b1add76ff0eb5724,26,26),(0x121ea8ec30ebdc65bee0,26,29),(0x34f285bf94c0b78f4214,26,33),(0x3b477b9636715acda316,26,45),(0x1861888a69fa30e7fa092,26,53),(0x648b81fcd0e961180148,28,29),(0x6662293a84a91b77c2c,29,38),(0x37fb0a50243815be252,29,40),(0x209a13ae465e2e5f8adfa,29,46),(0x8b637d881e7af4010ebe,30,54),(0x90349a7087aee2b85f04,31,34),(0x16a01e8104c4a335f585a,31,44),(0x2c532cb6055392ffc6f0,33,33),(0x300d8a76b7d4cea7ac1c,35,39),(0x55b51b85c7523082ced6,36,40),(0x20988d2395758fc16c5a,36,41),(0x2b5c55a5f7166766d51c,36,42),(0x61fd19a96956751b3cb0,38,44),(0x60bd38ef80c373dddf35,38,45),(0x26684b87defb1a2dfc20,38,48),(0xd8b6109ce90a3fa6c3d,38,54),(0x5bf32ba42c7023bc36b,39,44),(0x131ecb0b5b5b75a4630,39,48),(0x815ce9aceb2c534e0e5,39,50),(0x9cf8eae90305df25c09,39,51),(0x1bd53c2ab858ac9fd480,40,48),(0x6fc2e06be3e1b75b2a6,40,51),(0x1074744443a45edcd54c,40,54),(0x39b0f87b82319be0dad7,41,44),(0x111fcb0bd3ca9441e355,41,48),(0x5dbaaabe9976f2065075,41,50),(0x46df673c625da29eb7f,41,52),(0xeb13aedd55bad4d9e61,41,54),(0x1288e0453d1b58a8810,42,47),(0x8bb4c929adc3a2c997c,42,52),(0xdb3c82a5d87ea2d383a,42,53),(0xc9fd9320a98c0509ee6,42,54),(0xe5ca93f21152bbd58512,49,49),(0x608609c1bbdbfb4eece8,52,52)]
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
theorem conclusion : AffineWireTree.Solves t11220 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11220

namespace W113Vega13.C00.N11224
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11224.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x84cd431d2af78be0ad81c6,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x6380eaacd2a22cac427416,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x2c1baaaf85e124261e6fce,0x110201000110,[.raw 2 0x35fdfd7 27 0x12d0205385f37053605300a2f052c03280a22201a2a1802176417]⟩,⟨2,0x1cf701fa449d62b3fc8f98,0x10101000112,[.raw 2 0x3dddfd7 23 0x5380a370536053205300a2d021a061802160a13012f02]⟩,⟨2,0x10e6488d65fea79b8dc808,0x10101200110,[.raw 2 0x3dddfd7 25 0xa3819370536053305301e2d2823021a0e1804161415012f02]⟩,⟨2,0x1943033ad6c6bb43ad876c,0x1001012110001,[.raw 2 0x1f775fd 38 0x193802ac364b3501963001af2f02de2e042901283222322001b41901b418058a19012d020304]⟩,⟨2,0x10bbe50b6e1a2b2d93efc,0x1101010111002,[.raw 2 0x177757f 23 0x12f0205380a370536053205300a2d021a061802160a13]⟩,⟨2,0x3f2bfbbed744f960216cea,0x120101000011,[.raw 2 0x37ddff5 34 0x137021938193632323231192d7d2c012601fa234e20141d018a181c16300d01f51b]⟩,⟨2,0x29f299db9622ba39f0b232,0x1001010111201,[.raw 2 0x1f7757d 23 0x5380536413205300a2f0228161a1e1802164613012d02]⟩,⟨2,0x30c919ea52bfdca42b6902,0x1021010110001,[.raw 2 0x1f775fd 41 0x8e53808e53601af3204d83102de2f18291f2614a822461d01aa1c01aa1a03c2180eec19012d020304]⟩,⟨2,0x511fb89fa927dc41d366cc,0x10110201110,[.raw 2 0x3dd7f57 29 0x5380537053205300a2d0a2c0a230a22021e08180a1501350132012f06]⟩,⟨2,0x1207c2f2091f94e8162dd4,0x110100200110,[.raw 2 0x35dffd7 33 0x12d0222041e3878365a303c2f05263c23241f1a1a48192218021701f003029319]⟩,⟨2,0x294d7228e2e06626b30c84,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102013302]⟩,⟨2,0x1a4da2a4eb31a11a071e08,0x1120010000111,[.raw 2 0x17f7fd5 19 0x131020a340a33052c0a220620021d02180f0f]⟩,⟨2,0x94736871b96590cce10812,0x20011010011,[.raw 2 0x3ff5df5 25 0x1380205360532052d052c0a22021c0418021102100a0b0a15]⟩,⟨2,0x39e8b8fa2d74a5f668ec8c,0x1021001000011,[.raw 2 0x1f7dff5 27 0x1360201040a38053705340531052c14220820021f0a18280b1415]⟩,⟨2,0x1a12e6cceec7c9625f0f74,0x1001011210001,[.raw 2 0x1f75dfd 40 0x193802ac364b3501963001af2f02de2e042901283222322001b41901b418058a19012d0222020306]⟩,⟨2,0x28da5477a7d2458b89ec6,0x1001010111102,[.raw 2 0x1f7755f 23 0x5380536413205300a2f0228161a1e1802164613013702]⟩,⟨2,0x37e79b13254c35fcf49cd4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0xb683dacfd0ecb5806f6c,0x1001012111100,[.raw 2 0x1f7755f 29 0x23380f3623320530052f0127142306191c180811280b32032819013702]⟩,⟨2,0x41ee4bbf97e7d5dcdf2df8,0x10012010011,[.raw 2 0x3df7df5 23 0x13802053605320a300f2d0a2c0a2302190818140b0513]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11224.length) := [(0x2bbecea888ea53e351c64a,3,39),(0x5702b6f2a4ba01a82ef174,13,50),(0x2566eba275fc9145919412,14,44),(0xfe5c74f79fcc5776b80da6,14,47),(0xfafd6ac0187cf843e3eece,14,54),(0x722d25b3917bd17a83230,15,24),(0x3228e91c1311f9d66f20fc,15,44),(0x6fd9f3cc89c5f410faae34,16,31),(0x4ec4451d8d92adee49c1f4,17,17),(0x43fb78c57a13119f6d340c,17,53),(0x57450034f1057ba7152efe,18,48),(0x64056ad158fd98d2edc968,19,35),(0x93cd5622668d5b9ebdcc80,19,47),(0xa179b9bb2502f936637724,19,54),(0x75fd808cbbd425b5e98090,22,44),(0x71b0e95a7b9bcc60f48a30,22,49),(0x659d3bee7b6ddcb9d48058,22,56),(0x138e3486c47bb24c82bd9d4,23,54),(0x2f02ce64a3c8171e353160,24,38),(0x138a6025f52d1b77116680,24,40),(0x1b5c13b5e62d1008539df0,24,42),(0x153f1ff582c68441993608a,24,54),(0x2dca20b40425268c162008,25,25),(0x15e3e142d3e2ac9b6d07c4,25,29),(0x4a34435670d983f2a421ca,25,53),(0x14c8d34a037bcde28919b14,26,35),(0xe61c1760e94652daeec83e,26,47),(0x7a98a646909a792491576c,27,52),(0x4655cd763d0430221246ca,27,54),(0x1233a727b037f0e5afbc8e,28,45),(0x9a6aea1b9f1d7b358f3ce8,28,56),(0xb77f8b61de0e5e44cf2ff2,29,48),(0x170f43453fd0ae24952cfc,30,30),(0x7a3bea6aae35a163624b4,30,32),(0x51dea5856d18ca4ff6a4b4,30,52),(0x10e2511f60a1a34cd3953c0,31,34),(0x7963572a5ee12134a31ee,31,40),(0x43e2d9d48e2c289d7e598c,31,55),(0x12ccf663a4427056780fa0,32,32),(0xd47f39ee36f9b0eca75e0,32,33),(0x129a1a997626084381cda4,33,35),(0x1e16f7a5374186b33106e36,33,50),(0x16f2e0b9041b3f0f823ec9a,33,54),(0x6325fed65e0316b3dad9da,34,38),(0x7fea6898038bcc21e1928,34,39),(0x48e5e4c507871db399bd52,34,42),(0x4e3616f2cfd725d72fafbc,35,39),(0x2c1d03678396381e9f763e,35,41),(0x1d5c482d0b061254cb409c,38,44),(0x158da5e0f97efa726a8db2,38,48),(0xe7092e726d5f15e8cffb,38,50),(0x3a3672540906b87136a0d6,38,55),(0x10ef6f69fb5443dd3a62fa,39,44),(0x2b401d71766ddca57df5bd,39,45),(0x18ec9bbfac4af80763123d,39,50),(0x129fb7cb44900c870e1d0a,39,52),(0x12dd7c6ac625713bad4381,39,54),(0x151ef88649c244599499c5,40,47),(0x189ffd3786af8d03400e94,40,48),(0x10ac1bd926666a0f4eb701,40,50),(0xb97351757aaaa16dcfd14,40,52),(0x64f039ee738a7ab35e52,40,56),(0x5ffbf35451fce92c8347,41,47),(0x2354f0294c09fac6f0787f,41,50),(0x255c5077084f9ad40c0bd3,41,54),(0x1f049fb82db59174ade3a0,42,44),(0x591a2bcefd3aec3558becb,42,45),(0x32c65f601a74ad97d74d2b,42,47),(0x1ae5d0e969536f3edfc9e,42,54),(0x164cd15d126a2ee9ed9cd6,49,49),(0x29cec90afea40f66404c7,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11224 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11224

namespace W113Vega13.C00.N11225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x54cb0fd18d846262c6eec2,0x12011000011,[.raw 2 0x3df5ff5 8 0x134020138020404]⟩,⟨2,0x8c6d1f79c7d449eb86704,0x110201000110,[.raw 2 0x35fdfd7 31 0x12d0201d2370a360a3419313730232c08281e22061d4c1a08197418028919]⟩,⟨2,0x8715b5a1ef59d904e4f32,0x110102001110,[.raw 2 0x35dff57 31 0x12d020304283614350a341930192f322e0a220420021d1a191618060f5a19]⟩,⟨2,0x2e900044745eb7f06d696e,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x44b5f790d2d4f4d86b6f6e,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x5ba979e43954538bc80f8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x2ddaf337987654370b798,0x1001010111102,[.raw 2 0x1f7755f 23 0xa3605310530052f0a2e0220021c081a08181913013702]⟩,⟨2,0x231275e5750c0c85bb42a4,0x110100201110,[.raw 2 0x35dff57 33 0x12d0222020306283614350a341930192f322e0a220420021d1a191618060f5a19]⟩,⟨2,0xb0ee9dfbb12d2462341e0,0x10101000112,[.raw 2 0x3dddfd7 23 0xa37053605340532052d0a240220041a04180a13012f02]⟩,⟨2,0x272389262b64af559aa22,0x1101010211011,[.raw 2 0x1777d75 25 0x12f0201040a37053605340532052d0a241423022008180a13]⟩,⟨2,0x3590564e5c44cbd6903c8,0x120110101110,[.raw 2 0x37d7757 14 0x12d022202070203080136020404]⟩,⟨2,0x353b6bc1e57c9b6997ec8,0x1021001010001,[.raw 2 0x1f7ddfd 14 0x136020404012d02220207020308]⟩,⟨2,0x432b63bddf30b2a8720a6,0x1120010000111,[.raw 2 0x17f7fd5 19 0x131020a340a33052c0a220620021d02180f0f]⟩,⟨2,0xc5061c1673f646a45b07e,0x1021010110001,[.raw 2 0x1f775fd 31 0x143614340a310530052f28220220021d04190618060f1e041e19012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11225.length) := [(0x9ba7baaa61e9a9bf7ff32,3,39),(0x1800df2b01e6e3100c6f8,13,16),(0x32ac51c1ec2097268b7e98,13,19),(0x152c481d70d4e6174c8af8,13,26),(0x1a31f44e6bbe20ee8837a0,13,32),(0x3c4eaf3c027925e1fc168,13,34),(0x32cf6f4cbbd744522c32b4,13,35),(0xdf29dc321a103ee0a58aaa,13,44),(0x10012ee05050581250b452,13,51),(0x1ff0ad2d39c5b78754e178,15,15),(0x59eb8f74456f8e6a746c0,15,26),(0x43e9ba3c9eb59257fe3b4,15,27),(0x39eaa9fde8bb62ca5f788,15,28),(0x1b46cefe682afc88ed624,15,29),(0x2b43b1c641c7d7c8b565d6,15,46),(0x699c5b04619032415b4b34,15,52),(0x6b362cd6540d90b0fd47a,16,47),(0x6ad62f2b35a16e40df3aba,16,50),(0xb557fc6d030fc27999b964,17,45),(0xb7506ed9e0086b769d40c0,17,47),(0x5f73577acaf67448111002,17,48),(0x23d6a4e8d67b65d1f1f14c,18,48),(0x83b326fa512ce0b3864e0c,20,50),(0x8a5879113a3539e23afd6,22,44),(0xcddcc5ccec98be9ec54a2,22,49),(0x1a66018d10eea0f9763b6e,22,52),(0x831a9de238449ccc6bf9a,23,50),(0x7b0c3a1b5f7b4b97e357ac,23,54),(0x3d8518e68278a01fa31124,24,24),(0x1b3c407f925cc68ce9580,24,27),(0xb85a9abef19ec01059ad6,24,38),(0xe7499da4f8228877fd8a4,24,40),(0x49fe4ad3bcfd4104556c78,24,56),(0x3c218901687eac44a17538,25,32),(0x7295678e96218baf7dd87c,25,34),(0x29389450874bc2d3296c4c,25,35),(0x3658b3b10329157ad2a85c,25,54),(0x2674e0097c5414922f8a40,26,35),(0xc1f54f2c5955a92b25f92,26,47),(0x1e6824d09f80f6297afe98,26,49),(0x26445dd158cf30a542f576,27,55),(0x2f47a6079f8fa39e643fe4,28,52),(0xa4ced0b183d4b1952adc36,29,46),(0x8b08970bee91247b71c9a,29,52),(0x26371642295159bb530fe4,30,32),(0x2ee0c01d3b77ae8f9b061c,30,34),(0x6a56c8836f72aece3c48c8,30,44),(0xc1b593b60739d87f9a7d74,31,34),(0x3905bb78791bcb7876435a,31,44),(0x2a844d6faf35a2fefa6152,31,47),(0x45b572a8cc1b54ff785e9a,31,49),(0x1ae68810183a6506ca1b4,31,54),(0x1cd8d9fb357a10ceda058,31,55),(0xdda69772c02ea303b795c,32,32),(0x2a2aef0f0e587c32623028,32,33),(0x42703d6244399822a8f68,32,40),(0x96ebdd1c0f702a8e258280,32,44),(0x219e9cb98ae73341284f54,33,48),(0x620824773e6936a0be777c,33,50),(0x32e6d773c173af892e7174,33,54),(0x252f5edfe7cfef3c2c7fe2,33,55),(0x99c112abcd3b4c8df70d4,34,40),(0x831ec1de29f37f62e310c,35,39),(0xd248d32855d80aefb117c,35,41),(0x19135bfe44793926eed77c,36,40),(0x2922c9798c2f5f18b9098,36,42),(0x5a5ae642872b5357e7bae,38,45),(0xfaf3e7be68192209b8ac8,38,55),(0x8191e756239abc6c97f35,40,44),(0x1ec4d43f0934deea6b99c,40,48),(0xbad954bcc8b4399ac92a1,40,50),(0x9628521473e0f764babaf,40,52),(0xcda462734f012fded96a6,40,55),(0x2a35796b515f9b360304,41,49),(0x3c0aad6a5615b68bc6404c,43,54),(0x6e8a071fc696b5a9b18083,47,47),(0x24c2b871f29df1d0cfc04c,52,52),(0x907b9000c748762be84ba,54,54)]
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
theorem conclusion : AffineWireTree.Solves t11225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11225

namespace W113Vega13.C00.N11226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xb51bbde68e7a58986781de,0x11021000011,[.raw 2 0x3d7dff5 12 0x134020137012f012d022408]⟩,⟨2,0x12e278bd1d62ad7e61a2552,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x8a28deee9db567caaa5b80,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x6fd97295e0f44220fa9658,0x110102001110,[.raw 2 0x35dff57 31 0x12d020304283614350a341930192f322e0a220420021d1a191618060f5a19]⟩,⟨2,0x56e4c2858878315c1920d2,0x112101000011,[.raw 2 0x35ddff5 27 0x5360a3405320a300a2f192d0a2c0a22021d061802130f17013702]⟩,⟨2,0x9c0d7996adb9ef2355f4e0,0x110101002011,[.raw 2 0x35ddff5 10 0x130012d012c06013702]⟩,⟨2,0x70620b965296f2451ea074,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1370224040134012f012d06]⟩,⟨2,0x16a8800cb7b1bf0f3bfac9e,0x1000210111100,[.raw 2 0x1ff755f 29 0x13702240405360a3405320a300a2f192d0a2c0a22021d061802130f17]⟩,⟨2,0x4d3c0588c5e8a68de24d4e,0x10110201110,[.raw 2 0x3dd7f57 20 0x1370134012d0224022202030c01350132012f06]⟩,⟨2,0xca0aafba9b314c81714a38,0x1010010001112,[.raw 2 0x1df7f57 31 0x1370132012c0224080536053405320a300a2f0f2d0a22021d021906180a15]⟩,⟨2,0x17bad0a300b7b323efce76,0x10121000011,[.raw 2 0x3dddff5 12 0x1340224040137012f012d06]⟩,⟨2,0x250bca9b34add4adff5140,0x10101000211,[.raw 2 0x3dddff5 29 0xa360a34053205300f2d14240a220221041a04180f150137012f012d06]⟩,⟨2,0x1c9207101831855f5103a8,0x10101000112,[.raw 2 0x3dddfd7 25 0xa360a34053205300f2d14240a220221041a04180f15012f02]⟩,⟨2,0x24a249fa2c0b182735e00e,0x11201000011,[.raw 2 0x3d7dff5 31 0x536053405320a300f2d0a2c0a22021d021906180a150137012f012d022408]⟩,⟨2,0x3dd67f594253c3b3a2a482,0x1001012110001,[.raw 2 0x1f775fd 31 0x283614350a341930192f322e0a220420021d1a191618060f5a19012d020304]⟩,⟨2,0x6475a69596e1fa23952df4,0x21011010011,[.raw 2 0x3f75df5 20 0x13402040401370136012f022d0224022202030e]⟩,⟨2,0x182bf0fbdfac7eb85f70cc6,0x2111001000011,[.raw 2 0x357dff5 16 0x1350132012f012d012c0a0137022404]⟩,⟨2,0x9474906e3b7b97ad902a00,0x1020100101100,[.raw 2 0x1fdf75f 22 0x1370136012d0224022202030c0134012f012d020408]⟩,⟨2,0x9821a2cf04590ab566c864,0x1001010111201,[.raw 2 0x1f7757d 23 0xa3605320530052f0a2e021c081a0818020f1913012d02]⟩,⟨2,0xb608a28c501cd48e63a2fa,0x110201001011,[.raw 2 0x35fdf75 21 0x130012d012c060a3505310a2e0a22021d08180f0d]⟩,⟨2,0x83957db1b45bb259947280,0x110101001012,[.raw 2 0x35ddf77 31 0x130012d012c0605360534143205310530052f0a22021d04190c18020f0f17]⟩,⟨2,0x8ef0df9a23fa38309e315a,0x1001011210001,[.raw 2 0x1f75dfd 33 0x283614350a341930192f322e0a220420021d1a191618060f5a19012d0222020306]⟩,⟨2,0xd365ef78defa7f48cfff74,0x110110200110,[.raw 2 0x35d7fd7 18 0x12d02220207060137013501320130012c0a]⟩,⟨2,0x73a969bf9a2a9cd6c08eb4,0x1020010101110,[.raw 2 0x1ff7757 31 0x137012d012c022402230a0536053405320530052f052d041d0418020f0a13]⟩,⟨2,0x16612a503bc779340e8aba,0x121101010001,[.raw 2 0x375ddfd 31 0x536053405320530052f052d041d0418020f0a130137012d012c022402230a]⟩,⟨2,0x8488753574cae979450c54,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11226.length) := [(0x3cd59379ffc248e062da80,11,42),(0x5e45cb43e3c52df2c15c9c,13,13),(0x39279359b95b1ac31af0f0,13,29),(0x38129dd52983d3b358e1e02,13,44),(0x639fcfc4ccee5de16ede3e,13,54),(0x3ba2770186534f4bba50692,14,47),(0xace097fc2a2891d8b264a,14,54),(0x1a05f8e62980e3363eeab2c,15,16),(0x3c47ba56ba970a547bfc74,16,16),(0xfdb6f6a2cfd9b9e84e378,16,26),(0x16e445094e039a2ddc6c2c,16,32),(0xf13c5e6f8b58a421b982f0,19,47),(0x32bedc911f78a292b742818,22,49),(0x44d131c65b1c74fee3b2c96,23,54),(0x2da3e6fd8d70fd7468fe770,24,24),(0x61df4d94ce278da5d45e22,24,40),(0x13f67d618f3b62c3724d2e,24,42),(0x14cec8d1fe7639ba737dc80,24,53),(0xaabae6e6d71cbdea1231a6,24,54),(0x9baaa097f6f4f25cb84084,25,25),(0x5b411b8b61eb62d6e85c,25,39),(0x6e6a41215018cebb31082,25,41),(0x1645c6888dd0be2aebe9a92,25,53),(0x1852a917be9645de7cca14a,25,54),(0x5c14a81917d449322b76ba0,26,35),(0x20e6c75f5b7944481c563be,26,44),(0xd30ac33782d6f9879ab6a,26,47),(0xa2dabd5676df3dd8118764,27,48),(0x3b53c7aec041a295a38867a,27,52),(0xb80b4d9d1db38af4c738c4,27,54),(0x192094998a8e441ecf35cc0,28,52),(0x1d4874bcc0986fa0f831ae4,29,29),(0xe9ca7368560d3fe47da538,29,32),(0x843633c9e4481d792f6a4,29,38),(0x2e9bd4d0dc11b04f2a081ec,29,48),(0x17387831c8faf61fef19588,30,44),(0x9ed289ac10489cb74d232c,30,52),(0x64b29ef5df6fcc3f25b00a0,31,34),(0x2f579eec4ee409724211f64,31,44),(0xbe19704fe3119ed2a9cc86,31,50),(0x146aca2101f77e15c9f9e78,31,54),(0xaa22ca34cebdeb709a6ab4,32,33),(0x3af3027d4793d94885ba1b4,32,44),(0x8d173d0ca5d1dafa778afe,33,49),(0x6cde983fd46b0be43247eca,33,50),(0xc89ca5d6086bc05256003c,34,38),(0x2ed698b377b0814f06bef0,35,39),(0x14d52edfbb18ff954d712d8,35,41),(0xdb6facb75d4875e7ec40de,36,40),(0x8924e5f6407ace0893724c,38,44),(0x9add665af436d51ffcfad1,38,45),(0x794765a3a3f28bf93434ca,38,48),(0x93d2f7e198717d9aa0e413,39,45),(0x49f297b7da41a05ae54933,39,48),(0x92912a9bfb6e27fbdb96f7,39,50),(0x6739200db123858e87f756,39,52),(0x630d46b5c6dc7ef6a4060c,39,55),(0xa1e0d9965072c0709d18f4,40,48),(0x324b4060a5789cca37e904,40,50),(0x3b4a4236c3d36b203e1aa4,40,52),(0x1bff38f54b24013e500418,41,45),(0xba394cbe8d25d149d16c2c,41,50),(0x58a5f6021fa40f24703cfb,42,45),(0xf9954509f1a8ed19a34f6,42,48),(0xb29bac78633cb3a1b430ee,49,49),(0x16a575916cd7e87993cfef7,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 112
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
theorem conclusion : AffineWireTree.Solves t11226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11226

namespace W113Vega13.C00.N11229
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11229.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x24c9911a2a6449fad4,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102013302]⟩,⟨2,0x208cba175eb0dc9906,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201370222020306]⟩,⟨2,0x12f9b79ff9f73823fe,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x13232d506a82935468,0x110101000210,[.raw 2 0x35ddff7 27 0x12d027d320f300a2f192c03280a230a22181a0619381814046417]⟩,⟨2,0x144f5eec7c5c260c82,0x1001010110021,[.raw 2 0x1f775fd 12 0x13702220401380133013206]⟩,⟨2,0x462264c45c9f474e,0x110001000211,[.raw 2 0x35fdff5 22 0x13202012a01290128012701261421141a461801af11]⟩,⟨2,0x20bf3c7e9c7e0ae6e,0x210110001110,[.raw 2 0x3dd7f57 10 0x1380201350132012f06]⟩,⟨2,0x28739aa33d113102e,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013502]⟩,⟨2,0x34f54ff949b51e326,0x1001011010021,[.raw 2 0x1f75dfd 12 0x13702013801330132022208]⟩,⟨2,0x137a75c476ff2a3bde,0x1012001000011,[.raw 2 0x1dfdff5 25 0x1350132012c0605380534053205300a23021d0818140b0a11]⟩,⟨2,0xa7a59efa9e4f312ca,0x1120010000111,[.raw 2 0x17f7fd5 19 0x131020a340a33052c0a220620021d02180f0f]⟩,⟨2,0x1739e15c707b0632c0,0x1112001000011,[.raw 2 0x15fdff5 25 0x1350132012c020b0805380534053205300a23021d08180a0f]⟩,⟨2,0x6f0c835b6ccfdb7cc,0x1110010000112,[.raw 2 0x15f7fd7 21 0x131020a340a330f320f30052c0a22021d08180f11]⟩,⟨2,0x121d90fd7173c0164,0x1001010111201,[.raw 2 0x1f7757d 27 0x7d320f300a2f192c03280a230a22181a0619381814046417012d02]⟩,⟨2,0xb317ce9bf96f9d1fe,0x120110111100,[.raw 2 0x37d755f 31 0x53805360f340a310530052f0a220820021d0618040f191701350132012c06]⟩,⟨2,0xdb4e090df3ec69d54,0x110100101120,[.raw 2 0x35df75f 12 0x13801330132022208013702]⟩,⟨2,0xd72f809e4f7d3a460,0x1001210110100,[.raw 2 0x1f775df 21 0xa3505310a2e0a22021d08180f0d0130012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11229.length) := [(0x601e8bec7dd819acb0,4,13),(0x1f12a0442ff439715c,13,29),(0x1a2bfecfbb1dfc2960,13,34),(0x4fd9182fe9b8364364,13,35),(0x341a6f8d2c6182a9b4,13,44),(0x29af7f88c960723c32,13,50),(0x817af62adbdb650e1c,15,34),(0x33b54a660335f6adc,15,49),(0x3bbb95c880d279f0ec,15,50),(0x544fb836b8b925571a,16,50),(0x257d6a9ab69aab768,17,29),(0x3a32da83266b99c40e,17,47),(0x4f0fa4a3b32dd96d68,17,56),(0x152ea38cc105e9d538,18,29),(0x273172532c90396748,18,47),(0x3fdd5beb0fc5c942ce,21,56),(0xa505ffd48b8d5f58,22,29),(0x358592a0ade19a1118,22,56),(0x52e43d11b80402e17a,23,53),(0x2a77e37fe3def01898,23,56),(0x234e69770ac9bcc0e8,24,24),(0x2476c31c0221f8036,24,39),(0x3ce765f535d8e838c,24,40),(0x3f4151e8974ec9d4c,24,41),(0x2be7aa3452798b3752,24,43),(0x33b24d515e256e5322,24,49),(0x2052ace7599344ba8a,24,53),(0x22b332ad0bc02ba4cc,24,55),(0x591b327a13d1b5f08,25,25),(0xab5935366b98eb950,25,32),(0xa546f9a9a4dc69af08,25,35),(0x9b978a3cc9c80ede4,25,52),(0x23190a800e1a992796,25,53),(0x6c9a767aae3a8e183c,26,34),(0x9630de48ca1618468c,26,35),(0x2830aa4dd741c13a22,26,44),(0x8d461b0c49a1dee82,26,56),(0x1bbe7b512c3543b608,27,53),(0x4b80d645903d825964,28,34),(0x225f7e6509c9579bc,29,29),(0xafe7e0e18fd928d34,29,32),(0x1ed75e13fd2a94dd8,29,33),(0x24dfc3d12be74da858,29,49),(0x93974ce08196494e02,29,50),(0x51becbff110ae48256,30,52),(0x9043ccd1d2d7fec50,30,56),(0xa51291f074a72753c,31,56),(0x57fbd20e33c827f80a,32,48),(0x1dbda4581141bd26ce,32,52),(0x3f0f53ddef15f50b2a,32,56),(0x4f1e0a5f4286588168,33,34),(0x1b7c52da34997f55ac,33,56),(0x13a972e5775b07f8c2,34,38),(0x7be72bada0c2bc4e0,34,40),(0x276b5377356fd3692,34,41),(0x8aa8d492214fb33d4,34,42),(0x18d53f6e2a5bf19886,36,40),(0xd650cf897629ae90,38,52),(0x87bfc86f6a372375,38,53),(0x7bd74d7171a8a45b1,39,45),(0x31674a429d80eab30,39,48),(0x85faf1e95a84715c6,39,50),(0xd28a4471848d562,40,40),(0x76602eb59d00a3f54,40,44),(0x38ad556cc828d821e,40,48),(0xbc24dcefc01f1b5d9,40,50),(0xfdc915bb892cccb16,40,52),(0x8faeba60b26f63a4e,41,50),(0xbfeb90cc123ab8dd,42,56),(0xbc0404e7cddb2765c7,44,46),(0x47808b2a9aa8966d81,44,47),(0x2488bd58b9d21884e6,47,50),(0x8226a194b674755e3b,49,49),(0x47808b2a9aa8966d81,52,52)]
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
theorem conclusion : AffineWireTree.Solves t11229 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11229

namespace W113Vega13.C00.N11231
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11231.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0xe0fe20a,0x110101000210,[.raw 2 0x35ddff7 25 0x12d020538053428320530052f052c01280c1a1218020f2815]⟩,⟨2,0xe9b36c0,0x1110010000112,[.raw 2 0x15f7fd7 21 0x131020a340a330f320f30052c0a22021d08180f11]⟩,⟨2,0x5378fde,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102013302]⟩,⟨2,0xd716f9,0x110110201110,[.raw 2 0x35d7f57 27 0x5360534052d052c14220220021f021e021802100a0b1417013802]⟩,⟨2,0x63c196b,0x1001210110100,[.raw 2 0x1f775df 21 0xa3505310a2e0a22021d08180f0d0130012d012c06]⟩,⟨2,0x12a4f0f5,0x1001011010021,[.raw 2 0x1f75dfd 10 0x13702012d0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11231.length) := [(0x5f7ed,0,0),(0xbf2bf,0,1),(0xbf59e,0,2),(0xbf6cb,0,3),(0xbedba,0,4),(0xbf4be,0,5),(0xbf4c4,0,6),(0xbf6ba,0,7),(0xbf11b,0,8),(0xbf3f3,0,9),(0xbf381,0,10),(0xbf6ff,0,11),(0xbf125,0,12),(0x5f928,1,1),(0xbf303,1,2),(0xbf376,1,3),(0xbf1f7,1,4),(0xbf381,1,5),(0xbf3a5,1,6),(0xbf2bf,1,7),(0xbf2f0,1,8),(0xbf3be,1,9),(0xbf3de,1,10),(0xbf350,1,11),(0xbf334,1,12),(0x5f573,2,2),(0xbf76b,2,3),(0xbf88d,2,4),(0xbf4d9,2,5),(0xbf4da,2,6),(0xbeab1,2,7),(0xbf6ca,2,8),(0xbf40e,2,9),(0xbf383,2,10),(0xbec1f,2,11),(0xbf0ac,2,12),(0x2e823a9,2,34),(0x5f376,3,3),(0xbf712,3,4),(0xbee33,3,5),(0xbee0a,3,6),(0xbf598,3,7),(0xbf257,3,8),(0xbf073,3,9),(0xbf202,3,10),(0xbf384,3,11),(0xbfa3d,3,12),(0x135efe0bc,3,45),(0x5f4dd,4,4),(0xbf530,4,5),(0xbf50d,4,6),(0xbfa9e,4,7),(0xbf00e,4,8),(0xbf3e9,4,9),(0xbf3d3,4,10),(0xbfa69,4,11),(0xbf135,4,12),(0x5f874,5,5),(0xbf0dd,5,6),(0xbf41d,5,7),(0xbf2f2,5,8),(0xbf1ef,5,9),(0xbf276,5,10),(0xbf31d,5,11),(0xbf5e1,5,12),(0x5f87b,6,6),(0xbf405,6,7),(0xbf2ef,6,8),(0xbf1f6,6,9),(0xbf28a,6,10),(0xbf32c,6,11),(0xbf5cb,6,12),(0x5f482,7,7),(0xbf6b1,7,8),(0xbf45b,7,9),(0xbf39f,7,10),(0xbead2,7,11),(0xbf1b9,7,12),(0x218bad23,7,44),(0x5f8a5,8,8),(0xbf30b,8,9),(0xbf334,8,10),(0xbf674,8,11),(0xbf3b6,8,12),(0x5f90c,9,9),(0xbf276,9,10),(0xbf355,9,11),(0xbf48a,9,12),(0x56dc5383,9,45),(0x5f95d,10,10),(0xbf32b,10,11),(0xbf378,10,12),(0x5f605,11,11),(0xbf2d1,11,12),(0x70d8995d,11,24),(0x41131b03,11,32),(0x32e80f9a,11,45),(0x9d49451e,11,48),(0x281dd066,11,54),(0x5f759,12,12),(0x1d87d93b,13,24),(0x874ee16,13,29),(0x6dd2751,13,44),(0x6fc73bfd,13,50),(0x12427aca,15,24),(0xa3a7b9e,15,29),(0x1a7a3b55,15,34),(0x185c02d3,15,50),(0xbc2e4,15,52),(0xf82547,15,57),(0x96b66d4,16,24),(0x13c5eb39,22,34),(0xe5f0a22,24,24),(0x19d99c16,24,35),(0x1f7b2c7d,24,45),(0x2425e805,24,49),(0x45620fb,24,52),(0xc9660d7,24,53),(0x2b38a06,25,44),(0x19382a71,26,44),(0x4292b12,27,34),(0x10bcc1bb,27,44),(0x6b5b972,28,34),(0xf780f03,29,35),(0x2766ec41,29,47),(0xdce4513,29,52),(0x2be70b6b,29,53),(0x3843ce5,29,54),(0x40930a45,31,34),(0x31ba49b,31,44),(0x36460df6,31,45),(0xd2cfe9d,32,44),(0xcdad8c7,32,45),(0x14759df5,32,48),(0x1111c547,32,52),(0xc7f89ff,32,57),(0x88b2b48,33,44),(0xb646ae8,33,47),(0x448c7fe,34,38),(0x8b0533b,34,39),(0x29c7e7f,34,42),(0x9fdf07c9,34,46),(0xbf0dde5e,34,47),(0x151b4ae7,34,49),(0xb2570e6b,34,50),(0x16014e3b,36,47),(0x257c807,36,50),(0x19724bb,38,52),(0x556275,38,54),(0x626962,38,57),(0x1309086,39,45),(0x2828cc8,40,52),(0x399b79f6,44,46),(0x65e6a6ac,44,47),(0x1d824ac2,44,52),(0x23d2c232,44,54),(0x151fd8ac,45,47),(0xff935af7,45,50),(0x487139e7,45,52),(0xc803cf8,45,54),(0x31336327,47,50),(0x34f0d91b,47,57),(0x7b57b1,49,49),(0x2013099a,50,54),(0x2624b87a,51,52),(0xcedfa90,52,52),(0x5b08503,52,53),(0x23002373,52,54),(0x578e1b07,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x585e548,![3,-4,0,2,-1,-1,-1,2,3,-2,2,0,-3]),(0x3d550,![14,-13,8,-40,5,-13,-13,1,3,-4,5,-1,27]),(35133,![19,1,-28,4,37,-3,-3,-40,15,7,2,-31,-7]),(65432,![16,12,12,-40,22,-20,-20,13,1,-15,-11,-1,20]),(0x13f548,![19,1,-39,2,34,3,3,-40,16,-2,-2,-38,2]),(0x2c0152d,![0,0,2,-4,2,-1,-1,0,-2,0,0,0,3]),(0x5f0d4,![4,1,21,-40,15,-14,-14,-4,-19,2,0,0,26])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 54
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
theorem conclusion : AffineWireTree.Solves t11231 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11231

namespace W113Vega13.C00.N11232
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11232.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x289fc76eeb2fcba5dc2,0x110110201100,[.raw 2 0x35d7f5f 10 0x1390203040138020104]⟩,⟨2,0x13d405384e5a9865c00,0x110101000210,[.raw 2 0x35ddff7 25 0x12d020538053428320530052f052c01280c1a1218020f2815]⟩,⟨2,0x220db55b8c6f2b1268a,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x2459abd45fffc11d424,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x2aa5e13503749c698a2,0x110120101100,[.raw 2 0x35df75f 8 0x139020304013702]⟩,⟨2,0xd478a03a57ff2c5afe,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0203040137022204]⟩,⟨2,0x10e20a3119895eb237a,0x1001010111201,[.raw 2 0x1f7757d 25 0x538053428320530052f052c01280c1a1218020f2815012d02]⟩,⟨2,0xd00318bff6c6927962,0x1001010110021,[.raw 2 0x1f775fd 10 0x137022204012d020304]⟩,⟨2,0xe45e01507176f7077a,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102013302]⟩,⟨2,0x280a9b45ef17e83d33a,0x110201001011,[.raw 2 0x35fdf75 25 0x130012d012c06053905351e3205310129021d02191c182811]⟩,⟨2,0xe0a2046b0bf2209306,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013502]⟩,⟨2,0x671cf5aa0ceef3925a,0x1110010000211,[.raw 2 0x15f7ff5 23 0x13102053405330a320530052d0a23021d08180a030a13]⟩,⟨2,0x3b8b7fffcb49ede515c,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x137020139020304]⟩,⟨2,0x285de4f7b3eadcee42a,0x1001012010011,[.raw 2 0x1f77df5 12 0x13702013901330132020308]⟩,⟨2,0x88f8a4cd605cc06042,0x10110201110,[.raw 2 0x3dd7f57 29 0x5360f3405320f2d0a2c1e241423142202200818140314170138020b04]⟩,⟨2,0xe4ccee2ae153e486e4,0x110210001111,[.raw 2 0x35f7f55 25 0x53905360a3205310a30052d0f2c021f021d06180f15013502]⟩,⟨2,0x18f30890819d7a5894c,0x1021001000011,[.raw 2 0x1f7dff5 29 0x1350132012c060a3905360534052f052c022104200218020f0a041415]⟩,⟨2,0x2153d50e4377f3ec570,0x1001210110100,[.raw 2 0x1f775df 25 0x53905351e3205310129021d02191c1828110130012d012c06]⟩,⟨2,0xb21df25eaaec5c4c76,0x1001010110102,[.raw 2 0x1f775df 31 0xa3914380a340f320f310530052f021d041a0e180a041e170130012d012c06]⟩,⟨2,0x1b28dc8cac67ca1ad02,0x1120010000111,[.raw 2 0x17f7fd5 19 0x131020a340a33052c0a220620021d02180f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11232.length) := [(0x9258212c2a3f60a12a,11,39),(0x95796cf3da91dbbcd6,11,42),(0xb2ecb59927ddf014e62,13,44),(0x3bf24479d0e36fca872,13,55),(0x94c137879b20fb5e6c4,13,56),(0x2b27ed8dabd47597c84,15,24),(0x114fb8732d918601e9c,15,29),(0x5103f97b58f55a34da6,15,44),(0x1ea75b79c3b67151e60,15,49),(0x74f11ddba7ba79e7af0,17,34),(0x313d7b4b060f5cfa586,17,45),(0x372ebcc17aeab923a0c,17,47),(0x53ee257566bd8800e18,18,29),(0x24958bbb7a2ca80d994,18,34),(0x93a966d91492d3b548,18,45),(0xbd9120163046604b9e,20,44),(0x2bacb619671e1a5cc8c,22,24),(0x7b534578c810ea971b2,22,47),(0x122b51d1a7f7df14f7a,24,38),(0x10792ae95e2b0a974a,24,40),(0x10619a0b779b86ca77e,24,41),(0x31ad8bd773f76d30f0,24,42),(0x1a8c492f2532770559e,24,49),(0x73ba6ae0c09bc17ef44,24,56),(0x22d88bf87b4227c9248,24,57),(0x18e270def10021585e0,25,25),(0x7006a78a4394a31b5ac,25,52),(0xcfccc5e5a9f841c9334,25,53),(0x5bd2082459a78f4e152,26,44),(0x55781c5d40775f0d5e4,26,49),(0x7c869c4f9f44039e0cc,27,44),(0x1c6e12b04e93e84c424,27,45),(0x1fe1999af5f26480a8e,28,47),(0x9907a90181d684e9ca,28,57),(0x1184948a8b128387304,29,29),(0x5e2ab083e127541db7c,29,32),(0x23feafc91e8e61f9c,29,33),(0x67b2a0a35fea84561e,29,38),(0x4b6af8542c1091cb94,29,40),(0x5c6206c33058645d8ac,29,49),(0x58d7432a8142ca1f99c,30,35),(0x89dcdd689645cf1ffd8,30,52),(0x3e67251c041f45b9ee8,31,34),(0x27d94a4e738887aff74,31,35),(0x56a70cfb17235f56a64,31,44),(0x361237890157d81dd00,31,57),(0x7f8420fb0b4e7effe4,32,32),(0x2bdc944da81992ff454,33,44),(0x6afb066e117db6f418,33,49),(0x9bcdde27d9cbc69e904,33,50),(0xcd71e962019ecbcd22,34,40),(0x1dd7a1f9374a072b3cc,34,42),(0x1026dc332ecd6d805cfa,35,54),(0x1c36676558a1a4b4aba,36,40),(0xce282a8d35c9f59251,38,44),(0x8908d87ed19599cc4e,38,47),(0xff24a43023cb32f180,38,50),(0xec602fb8c4354122d1,39,45),(0x5ce2c7f90caa402fb0,39,50),(0x4fee7ece6dcfac5f44,39,54),(0xa2c4426c89174456bd,40,48),(0xb245ded645ae5df60f,40,57),(0xe4f3ab0032ccb6bd3f,41,44),(0x39f0708eecfc2f79c01,41,50),(0x46b21049f58dd904c4,42,44),(0x97699825cd2f6102ef,42,45),(0xf4c827fcb5a31a8b380,49,49),(0x124e05bcde5603a4d85a,50,54),(0xf7bee9873c9cf2e014d,52,52),(0xc7a8a930371cc8c2ef,53,55),(0x3d78054fc217e7ab146,54,56),(0x1e85c1e849bc50931107,55,56)]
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
theorem conclusion : AffineWireTree.Solves t11232 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11232

namespace W113Vega13.C00.N11233
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11233.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x337c49c6675238f5db432a,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0xf4fde261646135652bf5ba,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x7983d210336ad53397a15e,0x21011000011,[.raw 2 0x3f75ff5 12 0x13402013701330131020408]⟩,⟨2,0x868cc535b692d0c65955f8,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0x74decab1e7023bbdaffa84,0x120100101100,[.raw 2 0x37df75f 8 0x13702012b020404]⟩,⟨2,0x609c4299d5733b1cfd7aa4,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102013302]⟩,⟨2,0xf15869713fd18240969896,0x110201001011,[.raw 2 0x35fdf75 21 0x130012d012c060a3505310a2e0a22021d08180f0d]⟩,⟨2,0x324eb627edb91437670d58,0x120100111100,[.raw 2 0x37df55f 8 0x137020404012b02]⟩,⟨2,0x6966b80d42d8c9dd36477a,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013702]⟩,⟨2,0x2ce44e911b8df9d32e6492,0x110210001111,[.raw 2 0x35f7f55 27 0x5370536053405320a310a30052d0a2c021f021d06180f17013502]⟩,⟨2,0x11f30270eb46cf6f4e5082,0x1120100101100,[.raw 2 0x17df75f 12 0x13701330131060134020404]⟩,⟨2,0x1fd9a9962bc4e92708040,0x1120100111100,[.raw 2 0x17df55f 12 0x13701330131020408013402]⟩,⟨2,0xdcba36d1b88083b003f7c,0x1021001010011,[.raw 2 0x1f7ddf5 14 0x1350132012c0204080137020704]⟩,⟨2,0x1df277f187196f23862660,0x1110010000211,[.raw 2 0x15f7ff5 23 0x13102053405330a320530052d0a23021d08180a030a13]⟩,⟨2,0x1df98d9d7cd0a73e82a76,0x1110010001211,[.raw 2 0x15f7f75 23 0x131020304053505340a320530052d0a23021d08180a11]⟩,⟨2,0x21b27c9b869350df789264,0x1021001000011,[.raw 2 0x1f7dff5 31 0x1350132012c060a370a3614340a320530052f0220021d06180a0f0a041e17]⟩,⟨2,0x18a7fe53da4e7af7a36dd2,0x1001110110200,[.raw 2 0x1f575ff 19 0xa3505310a2e0a22021d08180f0d0132020304]⟩,⟨2,0x39431f8791d30907db9dc0,0x10110001112,[.raw 2 0x3dd7f57 29 0x53705360a34143205300f2c1924011d091805040f1501350132012f06]⟩,⟨2,0x1eda991282aee1c8668be2,0x1001210110100,[.raw 2 0x1f775df 21 0xa3505310a2e0a22021d08180f0d0130012d012c06]⟩,⟨2,0x19bf54dc5ff1b9596889fe,0x1201010111001,[.raw 2 0x1f7757d 6 0x12f02012d02]⟩,⟨2,0x1242d9aee5b09279c8ac42,0x1001110111020,[.raw 2 0x1f5757f 10 0x1360135012c06013202]⟩,⟨2,0xde1515a3bcde8c57e7118,0x1001011010211,[.raw 2 0x1f75df5 19 0xa320530052d052c02190618020d050f013702]⟩,⟨2,0x4e142910102088cc12deb6,0x110100101200,[.raw 2 0x35df77f 19 0x137020a320530052d052c02190618020d050f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11233.length) := [(0x10f5090737055f07fbded0,11,39),(0x2e04e50ce9f60276ad9328,13,13),(0x1bec1f4c77242cf0a6ebdc,13,17),(0x7b3d88ce38c145b773b9f8,13,18),(0x91dc50bbcb44ceb896df90,13,29),(0x22bc7624be8ff7aacf23fc,13,33),(0xdca3d385ee003391210696,13,44),(0x2dc3250643743da992e680,14,29),(0xf4072420d8ac214127a074,14,44),(0xe087bbfaafef7bf81b3626,14,47),(0x114bd2d312bef5a2ad21196,14,49),(0x4d38a3c14ecb4340c626d0,15,15),(0x17c7e33ee0d1a517123d4,15,24),(0x7cd7240902be7aafeca7e0,15,44),(0x81c680c2bdfaaf1fa9d928,15,49),(0x1140719a09e97389d00da16,15,55),(0x21d6d1368c38b35d76f478,17,29),(0x646148c50b999bfa4f23d8,21,36),(0xe3fceca2d1127cfc72c504,21,44),(0xa46ee790fd4aaed30e99c,22,24),(0x11e89b8a38ff4510886cb34,22,54),(0x424a580843dca6a3d8a1b0,23,52),(0x3ffdaa34c26c6534054652,23,53),(0x370ed38f0f6b47d55b64a8,24,38),(0x134225ea8fcb5458ddf52,24,39),(0x166837fc4a402b4adcc934,24,40),(0x25a0593c4f2c44c9d63a22,24,41),(0xdd78b6d6ddcd97c0e75d0,24,42),(0x9866c504fd6e64aa1383e8,25,25),(0x4d902ef2313ca633ecd10,25,39),(0xda144f1074152694704f08,25,51),(0xbc42ef9c2ace5aba256f0e,25,53),(0xd58b69cb1c92b2d4110fb8,26,44),(0x25109594fc89c8dbe7f10,26,49),(0x29fd5d51b42ad219a0b2b6,27,44),(0x19da806acccf484c47b2c8,27,47),(0x149147798a8bdb872a02ff8,27,52),(0xc451b4975fe299d62933de,28,48),(0x311275348e2881f78f137c,29,31),(0x834fd281f974a91d8348,29,33),(0x1640c3767e3fb59fe6d862,29,38),(0x8b99f76f96e596481a182,29,40),(0x20b6ce995c72bf1b85f2c10,31,34),(0x7c20e920b89674b0955432,31,44),(0x16cedbb267f2a527c050e,31,55),(0x14940e5cb6cbfe51d9644a,32,55),(0x61dc88145d79bad7c8dd38,33,33),(0x1184bef144db9973179df82,33,49),(0x1310db6d1bb908715e2c632,33,50),(0xab37b4ca8106fae53a50a,34,38),(0x7f820de0ab51385ccc90d0,36,40),(0x124daca1d6882e85be9ae5,38,44),(0x1098778953dd837287cd16,38,45),(0xb42274ccb89fb3c849fc9,38,54),(0x1d431faf58c5eedb99ad87,38,55),(0x5cada9af9ba6320269706,39,45),(0x36968703524ce27b2184ba,39,50),(0x104bd1b705ffa4f73dd0e8,39,52),(0x24a1591377ccd29f6cf2e4,40,44),(0xd7b19e3fe2c7d97a182b1,40,52),(0xee7ce740714b706801cdd,40,55),(0x21ebd3863e4e7a4ebc70fc,41,44),(0x379a369b9f81d36ca7f350,41,48),(0xbb3bb24a28e04eccc91c2f,41,50),(0x576843b4458e0453fd579,41,52),(0x150a2cfec2f39812b23d5,42,45),(0x7f5fd933899994609064c,47,47),(0x8a6a006ea49af8d829092c,52,52),(0x1baf0e61647763db9c1d8f2,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11233 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11233

namespace W113Vega13.C00.N11234
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11234
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11234.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x20493,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x4c0ab,0x110101000210,[.raw 2 0x35ddff7 27 0x12d027d320f300a2f192c03280a230a22181a0619381814046417]⟩,⟨2,0x2c874,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x3526b,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x215fe,0x1001010111201,[.raw 2 0x1f7757d 27 0x7d320f300a2f192c03280a230a22181a0619381814046417012d02]⟩,⟨2,19492,0x110011000211,[.raw 2 0x35f5ff5 19 0x12e0205340a330f32052c0a22021d08180f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11234.length) := [(6538,0,0),(12111,0,1),(13019,0,2),(12536,0,3),(12281,0,4),(13240,0,5),(13205,0,6),(12944,0,7),(13364,0,8),(12901,0,9),(13392,0,10),(12275,0,11),(12560,0,12),(0x850a2,0,29),(7211,1,1),(13056,1,2),(13795,1,3),(14018,1,4),(12171,1,5),(12200,1,6),(12581,1,7),(12309,1,8),(12720,1,9),(12009,1,10),(14350,1,11),(13395,1,12),(0x4b40a,1,50),(6346,2,2),(12893,2,3),(13012,2,4),(12762,2,5),(12878,2,6),(12905,2,7),(12780,2,8),(12966,2,9),(12847,2,10),(12948,2,11),(12969,2,12),(6703,3,3),(13657,3,4),(12531,3,5),(12515,3,6),(12730,3,7),(12417,3,8),(12739,3,9),(12304,3,10),(13667,3,11),(13218,3,12),(0x3da276,3,45),(6996,4,4),(12439,4,5),(12412,4,6),(12608,4,7),(12302,4,8),(12685,4,9),(12126,4,10),(14033,4,11),(13292,4,12),(0x3b222,4,29),(0x3b776f,4,34),(0x1c05d,4,40),(6592,5,5),(13189,5,6),(13063,5,7),(13168,5,8),(13033,5,9),(13279,5,10),(12304,5,11),(12715,5,12),(6572,6,6),(13062,6,7),(13175,6,8),(12989,6,9),(13251,6,10),(12296,6,11),(12704,6,12),(6493,7,7),(13037,7,8),(12970,7,9),(13086,7,10),(12647,7,11),(12828,7,12),(0x2ce32,7,32),(26125,7,38),(30068,7,40),(0x135e67,7,43),(0x12cb5d,7,45),(0x26d5b4,7,50),(0x4bd3b,7,51),(6570,8,8),(12970,8,9),(13288,8,10),(12147,8,11),(12651,8,12),(6477,9,9),(12994,9,10),(12657,9,11),(12860,9,12),(0x27cd3,9,24),(6714,10,10),(12003,10,11),(12566,10,12),(0x28ebba,10,44),(7079,11,11),(13397,11,12),(0x41f07,11,45),(0x316326,11,47),(6557,12,12),(16593,13,24),(0x6508c,13,44),(45429,13,45),(1699,13,48),(0x50efd,13,50),(0x8e169,15,34),(0x2e2d1,15,44),(0x78232,15,48),(2590,20,24),(2457,21,44),(20560,23,29),(66587,24,24),(56835,24,26),(4126,24,27),(0x2822c,24,29),(0x368d88,24,34),(21087,24,38),(0x22aaa,24,44),(0x150381,24,47),(0xd4699,24,49),(0x3e0c6,25,29),(0x29328,25,32),(0x246c5e,25,35),(7207,25,38),(0x20799,25,43),(0x5fa7a,25,44),(0x7fe21,26,44),(75685,29,32),(10982,29,38),(10073,29,40),(0x1c183,29,46),(97419,29,47),(0x19277,29,48),(0x8c834,29,50),(0x30259,29,52),(88654,30,32),(62188,30,45),(7981,32,34),(0x11c6b3,32,35),(2005,32,39),(5822,32,40),(0x746ca,32,44),(22804,32,45),(0x1bd8c4,34,46),(0x25cb69,34,47),(0xed069,34,48),(0x51e259,34,50),(0x715de,35,43),(0x4dd853,35,44),(0x65ae46,35,45),(75958,36,38),(0x8ae36,36,49),(0x8fe3f,36,50),(70641,38,45),(15107,38,48),(55171,40,44),(44271,43,43),(0x13c639,44,46),(0x2160f,44,49),(0x12cb6e,45,45),(0x3c4db,45,46),(0x20454,46,49),(0xaa616,47,48),(0x14b4ad,47,50),(0xf4c50,49,50),(0xd4451,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1074,![20,-40,-3,-24,-33,17,17,8,19,6,25,-38,-14]),(25284,![4,-3,3,2,-2,-2,-2,0,1,2,-2,4,-2])]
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
theorem conclusion : AffineWireTree.Solves t11234 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11234

namespace W113Vega13.C00.N11238
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11238.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,81460,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d0201350130012c020408]⟩,⟨2,0x228b2,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x3504d,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020133020304]⟩,⟨2,29148,0x1001010200110,[.raw 2 0x1f77fd7 19 0x1350205310530052c0a240420041c02190f0f]⟩,⟨2,97529,0x1001010100120,[.raw 2 0x1f777df 12 0x135020130012d012c020408]⟩,⟨2,0x2d0cb,0x2100100111100,[.raw 2 0x37df55f 8 0x133020304012b02]⟩,⟨2,74941,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,0x29658,0x1001010111021,[.raw 2 0x1f7757d 12 0x1350130012c020408012d02]⟩,⟨2,4185,0x1001210111001,[.raw 2 0x1f7757d 19 0x5310530052c0a22021d041804170f0f012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11238.length) := [(17303,0,0),(35260,0,1),(34878,0,2),(35617,0,3),(34868,0,4),(34540,0,5),(35230,0,6),(34587,0,7),(35102,0,8),(34858,0,9),(35175,0,10),(35228,0,11),(34784,0,12),(25801,0,40),(0x10e872,0,46),(17307,1,1),(35357,1,2),(32888,1,3),(34340,1,4),(35229,1,5),(34086,1,6),(34888,1,7),(35356,1,8),(34850,1,9),(35401,1,10),(34266,1,11),(35683,1,12),(17425,2,2),(34658,2,3),(34803,2,4),(34924,2,5),(35308,2,6),(34790,2,7),(35111,2,8),(34884,2,9),(34887,2,10),(34476,2,11),(34987,2,12),(0xb1544,2,36),(0x85a52,2,45),(0x2ffd50,2,50),(17426,3,3),(35212,3,4),(35864,3,5),(34618,3,6),(35972,3,7),(34781,3,8),(34801,3,9),(36138,3,10),(34773,3,11),(34625,3,12),(0x739af,3,35),(65714,3,51),(17399,4,4),(35004,4,5),(34842,4,6),(34834,4,7),(35300,4,8),(34724,4,9),(35841,4,10),(34929,4,11),(34820,4,12),(0x47e29,4,29),(17295,5,5),(35104,5,6),(34626,5,7),(34991,5,8),(34927,5,9),(35017,5,10),(35444,5,11),(34777,5,12),(16861,6,6),(35122,6,7),(35022,6,8),(34869,6,9),(35600,6,10),(35691,6,11),(35160,6,12),(0x105423,6,44),(17288,7,7),(35255,7,8),(34729,7,9),(35604,7,10),(35405,7,11),(34634,7,12),(0x7a7dd,7,32),(17219,8,8),(35314,8,9),(33940,8,10),(34998,8,11),(35123,8,12),(17404,9,9),(35379,9,10),(34785,9,11),(35022,9,12),(0xb0455,9,25),(0xb3496,9,36),(16803,10,10),(35613,10,11),(34474,10,12),(17034,11,11),(34615,11,12),(0x6206b,11,24),(17595,12,12),(15988,13,29),(40373,13,32),(45080,13,33),(0x4ab23,13,48),(0x41375,14,34),(0x2ab37,14,53),(0x51f98,15,44),(26445,18,29),(0x3acad,22,46),(76707,23,44),(72265,24,25),(0x1f7971,24,34),(10061,24,35),(13558,24,40),(0x8b838,24,44),(89961,24,45),(0x8af83,24,48),(0x19010,24,49),(97448,24,50),(0x1e7e9,24,51),(0x23943,24,53),(0x246eb,25,32),(0x1e37b1,25,35),(0x3434f,25,43),(0x1145a7,25,44),(0x2cf29,26,44),(0x387c8,26,51),(0x35a79,28,46),(25793,29,32),(0x98bfb,29,43),(0x271f9,29,48),(57301,29,51),(0xa67e4,32,34),(0xc51d8,32,35),(0x1466eb,32,44),(0x48ebf,32,45),(93467,32,46),(0x5ff78,32,48),(82845,32,53),(3878,33,40),(0x2d980,33,51),(0x90e3f,34,46),(0xa25f3,34,51),(0xf0cc9,35,36),(0x20c81,35,43),(0x1926a3,35,44),(54343,36,44),(10470,40,48),(12978,42,46),(0x347ab,43,44),(0x33336,43,53),(0x1ae6b7,44,44),(0x192d8e,44,46),(0x4a6af,44,49),(0x32a14,45,45),(0x111966,45,46),(0xc21b8,45,53),(0x62373,46,49),(0x689d6,46,51),(0x4eda6,47,51),(0x22b07,48,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(157,![16,-28,-15,-33,-13,24,5,10,20,-13,33,-40,-3]),(31772,![1,1,-1,1,4,-1,4,-1,-2,-2,-1,-4,2]),(15382,![4,-1,0,-3,1,-3,-3,0,3,-2,-2,2,4]),(96289,![1,2,1,2,1,-1,-3,-1,0,0,-2,4,0]),(1482,![5,16,11,18,5,-6,-31,-5,-1,1,-18,40,1]),(166,![7,-35,12,-28,-10,7,-40,3,8,-4,30,8,13]),(350,![7,-34,-12,40,14,9,9,18,-10,-4,22,16,-23]),(327,![28,-13,4,-24,23,25,-3,39,-33,17,-40,-5,4])]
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
theorem conclusion : AffineWireTree.Solves t11238 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11238

namespace W113Vega13.C00.N11239
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11239.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,2567,0x1001210111001,[.raw 2 0x1f7757d 19 0x5310530052c0a22021d041804170f0f012d02]⟩,⟨2,71237,0x1021010111001,[.raw 2 0x1f7757d 21 0xf350531052c0a2b1e230a22021d08180f11012d02]⟩,⟨2,19653,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x4b94b,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x393bd,0x2100100111100,[.raw 2 0x37df55f 8 0x133020304012b02]⟩,⟨2,0x20925,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020133020304]⟩,⟨2,0x20ac6,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,15364,0x1001210111000,[.raw 2 0x1f7757f 8 0x13202012d020004]⟩,⟨2,79928,0x1021010100110,[.raw 2 0x1f777d7 21 0x5310f2d052c0a2b1e230a22021d08180f11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11239.length) := [(5050,0,0),(12259,0,1),(11954,0,2),(11048,0,3),(10708,0,4),(11259,0,5),(11200,0,6),(10900,0,7),(11202,0,8),(10884,0,9),(11399,0,10),(10476,0,11),(11627,0,12),(0x404d7,0,46),(5204,1,1),(10897,1,2),(11393,1,3),(11587,1,4),(11278,1,5),(10741,1,6),(11593,1,7),(11247,1,8),(11597,1,9),(11044,1,10),(12339,1,11),(10978,1,12),(5211,2,2),(11583,2,3),(12412,2,4),(11025,2,5),(11541,2,6),(10839,2,7),(11084,2,8),(11514,2,9),(10853,2,10),(11504,2,11),(11356,2,12),(0x4180b3,2,34),(0x41d254,2,50),(5678,3,3),(11110,3,4),(11213,3,5),(10820,3,6),(11127,3,7),(11226,3,8),(11166,3,9),(11304,3,10),(11667,3,11),(11388,3,12),(0x69bde2,3,45),(0xb96d0,3,46),(0x14fd61,3,47),(5070,4,4),(11377,4,5),(10196,4,6),(11506,4,7),(11370,4,8),(11016,4,9),(11549,4,10),(11892,4,11),(11189,4,12),(0x90b8c,4,44),(0x3aceb0,4,45),(5611,5,5),(11606,5,6),(11193,5,7),(11229,5,8),(11251,5,9),(11234,5,10),(10873,5,11),(11233,5,12),(5658,6,6),(12216,6,7),(11607,6,8),(11243,6,9),(11591,6,10),(10969,6,11),(10683,6,12),(0xae268,6,35),(5488,7,7),(11194,7,8),(11157,7,9),(11198,7,10),(10059,7,11),(11363,7,12),(0x2c14a6,7,53),(5619,8,8),(11217,8,9),(11229,8,10),(10915,8,11),(11218,8,12),(5554,9,9),(11312,9,10),(10955,9,11),(11320,9,12),(0xb02db,9,34),(0x7155d,9,46),(5592,10,10),(11036,10,11),(11261,10,12),(5616,11,11),(12054,11,12),(0xa31c3,11,26),(0x8706d,11,46),(5596,12,12),(47185,13,25),(73263,13,53),(51011,14,25),(0x635b4,14,34),(31073,15,44),(0x20fd4,21,35),(25689,21,44),(0x22ed3,22,44),(0x44356,22,46),(0x4446b,24,25),(0x1fd4be,24,34),(23732,24,40),(0x7e50d,24,44),(0x47b8d,24,47),(30681,24,51),(0x26be6,25,29),(0x2c4ada,25,35),(4785,25,38),(0xbda35,25,44),(43940,25,51),(0x5d4ce,25,53),(4518,26,40),(0x6c2e9,26,44),(67413,26,47),(10531,26,49),(0x2a70e,26,51),(95791,28,35),(0x3d120,29,35),(0x3d70d,29,36),(3664,29,40),(0x1e23c,29,43),(0x76cb6,29,45),(0x1c8b9,29,48),(2536,29,51),(0x608b1,30,35),(0x138fc4,32,34),(85988,32,35),(0xc5c8b,32,44),(0x4436e,32,48),(51502,33,47),(0x2b36a,34,46),(0x5a06e,34,47),(0x9569a,34,49),(0x4d5da,34,53),(0x1bd38a,35,43),(0x21770a,35,44),(0x293dc4,35,45),(0x1e909,35,46),(0x27f49b,35,53),(4651,40,44),(0x187804,43,44),(0x76211,44,46),(0x11db78,44,53),(0x1b959a,45,46),(48787,45,48),(0x7f85e,45,52),(0x35a3f,46,49),(0x69ae3,46,51),(0x3c69e,47,53),(0x7e68a,48,51),(49798,49,53),(0x62f34,50,53),(0xccf52,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46897,![2,-3,-2,-3,-2,2,1,1,2,-2,3,-4,0]),(627,![16,-20,14,0,-19,5,-31,20,5,4,5,40,-11]),(1963,![40,-28,-38,8,35,-4,16,1,-4,13,-11,11,-6]),(2220,![4,5,14,11,4,-5,-35,-11,-5,-1,-3,40,9]),(24529,![2,-2,1,-4,-2,0,0,0,0,3,-2,0,2])]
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
theorem conclusion : AffineWireTree.Solves t11239 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11239

namespace W113Vega13.C00.N11240
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11240.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x13dfe8f2edf1cee,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0xf3ea40bc574412,0x2100100111100,[.raw 2 0x37df55f 8 0x133020304012b02]⟩,⟨2,0x1ddb1f77bdd4c82,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,0xe9a77c3cc89090,0x110201001011,[.raw 2 0x35fdf75 21 0x130012d012c0605340533021b02190418020d0a0d]⟩,⟨2,0xd7d5c338b1278e,0x1001210110100,[.raw 2 0x1f775df 21 0x5340533021b02190418020d0a0d0130012d012c06]⟩,⟨2,0x2468fcb18ce2e6,0x1021010111001,[.raw 2 0x1f7757d 15 0xf34052f021a0217060d0a0b012d02]⟩,⟨2,0x24e0031b19b480,0x120100111100,[.raw 2 0x37df55f 12 0x134012f012d020408012b02]⟩,⟨2,0x10a7568761f951e,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020133020304]⟩,⟨2,0x50fff0946b582c,0x1001210111000,[.raw 2 0x1f7757f 8 0x13202012d020004]⟩,⟨2,0xb5886f08865062,0x110100201100,[.raw 2 0x35dff5f 26 0x134012f012d06012a01290128012701261421141a461901af11]⟩,⟨2,0x142506e3808953a,0x20100101100,[.raw 2 0x3fdf75f 22 0x13402012a01290128012701261421141a460d01af11]⟩,⟨2,0x2d670834169904,0x10100201100,[.raw 2 0x3ddff5f 27 0x1340205330f2f052e061e021d021a081904130211020e040d2317]⟩,⟨2,0xd2d755dcd5ba1e,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x144da1de2d1606,0x1021010001011,[.raw 2 0x1f77f75 26 0x12c024b347d337d2e022903265a20321d1e191418141502ac15]⟩,⟨2,0x679b77243a2ec0,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b020134012f012d020408]⟩,⟨2,0x6b597b8143e776,0x1001011210011,[.raw 2 0x1f75df5 26 0x12a01290128012701261421141a461901af110134012f012d06]⟩,⟨2,0x215fa8bc716f90,0x1021011010011,[.raw 2 0x1f75df5 21 0x534052b022102190218040d0a0d0134012f012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11240.length) := [(0xf2e0f1c3d7b3cc,1,26),(0x5df09d8abcf9280,11,26),(0xc8e2a1852f4c90,13,13),(0x2cd5e9f379e838,13,23),(0x396086020c610,13,29),(0x144a397ae6b76fc,13,33),(0x43d828cc53b324,13,44),(0xf721a9fe72b0b6,14,44),(0x48f71246655a20a,14,50),(0xae6065834dedc,15,29),(0x1e4d35478103e3a,15,52),(0xaa42432599e026,16,52),(0x183f84e6e66ac84,17,25),(0x1e0046870f09a8,17,29),(0x1c28a2122e49eb8,17,34),(0x6d0793363c173ca,17,45),(0x38686033aa60444,17,47),(0x16ad7b342394bce,17,50),(0x1b2856c163f78a,17,51),(0x5d7a4f40efeea8,18,25),(0x151895f480b2934,18,47),(0x51522b032fa6f8,21,44),(0x210d85743ef37f4,23,25),(0x137653cd646b15c,23,29),(0x1bf18ce4a7ed19a,23,44),(0x52cdba2f707d42c,23,52),(0x237a3e14a9ff640,24,24),(0x962b32eac2c8,24,40),(0x5900df8bc26c4d0,24,47),(0x32a56da90e72f4a,24,49),(0x43391a0706d86d2,24,50),(0x3ae4b004b00a63e,24,51),(0x491cfb0b3f59a46,24,52),(0x1602f66e64a5608,25,25),(0xae4a2bb3afab14,25,29),(0x333e53f9a8091c0,25,44),(0x3fe70d5b1412c2,25,48),(0x1939eacbfd1bfb0,26,34),(0x703f6c31c8c612c,26,35),(0x64efe307b591bfa,26,44),(0x98aefbb756e9f92,26,45),(0x486c7b5370b47a,26,48),(0x17672deadbc540a,26,50),(0x1967c9312131910,27,47),(0x12d001232123a14,29,31),(0x21f393290c5d44,29,33),(0x2e680556dc8fa0,29,38),(0x239d690f58212,29,48),(0x40e71317677ada,29,49),(0x10f36d1964b5b28,29,51),(0x3f3b0d94badd50a,30,52),(0x19648ab953c9de6,31,46),(0x5ecb37601150ec4,31,47),(0x1b1710256a09570,31,51),(0x1861fcaec457adc,32,48),(0x4bfde88d8944dc4,33,34),(0x19675f22d1e6f18,33,35),(0x672ecd121d4490c,33,44),(0x4063e3318aafdaa,33,45),(0x546b615dd0d6156,33,48),(0x5ca2aa7617b5cc,33,50),(0x18190a7ea63f38a,33,51),(0xa0a26e0433971a,38,44),(0x9a8db3f514a92,38,51),(0x8e3eba5e865a36,39,46),(0x220f35af6d4254,40,44),(0x12783e4f916a1c,40,52),(0x2448c52038edfb,41,46),(0x67ff76894b773c,41,52),(0x22db0a42be3e10,42,46),(0xbc45f8fc82c322e,45,45),(0x1e9232aaf4fecd6,45,51),(0x76b6ffcd9cd06f,47,47),(0xd8123ef021f452a,47,51),(0x38c6863598987e4,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t11240 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11240

namespace W113Vega13.C00.N11247
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11247
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11247.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2f054f38e05c75f50,0x110201000110,[.raw 2 0x35fdfd7 31 0x12d020a390a3805370530142c012832242822061d081a10180e170812551b]⟩,⟨2,0x18e4dd342ff7f3012,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d020a370f320f30192c0a230a2204200a1a06191e013715]⟩,⟨2,0x3716d9bef3b94895c,0x110020000111,[.raw 2 0x35fffd5 8 0x139020132020604]⟩,⟨2,0x82e2b33d26ac0ff4,0x1001010100120,[.raw 2 0x1f777df 25 0x136020a3705320f300f2d192c0a2406210820021d04191e15]⟩,⟨2,0x12d94a188f973efb0,0x1001010200110,[.raw 2 0x1f77fd7 19 0x1360205310530052c0a240420041c02190f0f]⟩,⟨2,0x108fd03cc446217b6,0x11010000112,[.raw 2 0x3d77fd7 8 0x138020130020c04]⟩,⟨2,0x1242d607811248f6a,0x1011010000112,[.raw 2 0x1d77fd7 6 0x13402013002]⟩,⟨2,0x7703ecdb73ff5d82,0x1011010001021,[.raw 2 0x1d77f7d 23 0x12c020a370f360f30192d0a2204210620061904181913]⟩,⟨2,0x147bc93d44e562208,0x1001010110021,[.raw 2 0x1f775fd 10 0x135022204012d020304]⟩,⟨2,0xa8b083b48695a08e,0x110100101120,[.raw 2 0x35df75f 10 0x12d0222020306013502]⟩,⟨2,0xb4b0dddda751c20a,0x1001011010021,[.raw 2 0x1f75dfd 10 0x13502012d0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11247.length) := [(0x6edf9dfe0b64611c0,12,25),(0x4a17716c276fb0740,12,33),(0x11ab02425ab32c72c,13,32),(0x7eb4eaaa8654d246c,14,35),(0x3fd05a8b79f8d8da2,14,44),(0x56ee5c70aafebb4a2,14,50),(0x17f4fc7aee57a1648,14,55),(0x1187c5992b36db2dc,15,18),(0x1c634d54afa7ee9a8,15,32),(0x545d560415af807a2,15,52),(0x16ca8d4ade7281984,15,56),(0x2e349f78ee16d861a,15,57),(0x16ca8d4ade7281984,16,49),(0x7b8a6739d699dd56,16,52),(0x48fe1a1484d0321fc,17,34),(0x262a87b64f328e2c8,17,35),(0x4c4f1f7691d97bfec,17,44),(0xb239aeda083e30514,17,45),(0x3e9b0e9f5abdc3fc4,17,50),(0xe81788aba97c42f4,17,54),(0x78b4a94e9a084869e,17,55),(0x738c0aab654cc3d4,18,40),(0x1e9907c652b7ff426,18,45),(0x11fa38eceb3893dd2,18,50),(0x1291cdedb80c43002,18,55),(0x16f1d55970d66e374,19,57),(0x2b822aea0456e7eec,21,36),(0x88418f9db199e9c36,21,50),(0x14cb91561cc58a2e2,22,45),(0x112252688f09b032,22,55),(0x18235199f930b4848,23,24),(0x196c6ca72106800a,23,40),(0x117500428e5ef4852,23,44),(0x18b8a92b22e716530,24,24),(0x76f832e22e3149dfc,24,36),(0x1b0116d161098e274,25,32),(0x578a3b304177d0dee,25,43),(0x836e8afc812b0408,25,44),(0x1a7872687f1ffd46a,25,52),(0x18e63f5437c7612ba,25,53),(0x1d6f5089183ab7404,26,32),(0xc748cad3b85fa45bc,26,35),(0x2663caa3473f5ab26,26,45),(0x15ec411777ec58dfe,26,49),(0x209e4d586562061d6,26,55),(0x33dc6693c22f6191c,27,35),(0x29332c36fd6b2521a,27,45),(0x1ebb235df742b56,28,57),(0x4fd59bc18dcec4b24,29,53),(0x190d03a18288f3522,29,57),(0x4ac054475ddfedb0,31,32),(0x1773ef1c43a51587c,31,34),(0x94f80f58e5d7ddbf0,31,44),(0x7399eddfcb4048008,31,45),(0x11002c8a4a69084aa,31,54),(0x6497304b4e43e598,32,33),(0x4462fa26d271b628,32,38),(0x18fa1cb813afae70,32,41),(0x19f6fcc33fb22183c,33,44),(0x493b2f6a77f8aa9ea,33,45),(0x33683278a74de8bb2,33,49),(0x94ae5c89b5f5bfac,33,55),(0x2ca86b5745a49a52,35,38),(0x8dbe505a4f2aea54,35,39),(0x4f51cc76e06b8cc0,35,41),(0x38be36696b0a0fb2,35,42),(0x1b5b2ffc20a52ebd6,36,38),(0xdbb6cd0ad5de1e40,36,40),(0x94c05381a0aaac5b,38,44),(0x33d4b5948f12cd8e,38,56),(0x6ff902d34407d4f,39,44),(0xdf7c797a80f3e30c,40,48),(0xd16eae63e2f1e7e6,40,56),(0xed87441cd84978c6,42,45),(0x85a76aff7a4046f8,42,57),(0x170b224cb25382a0,43,53),(0x18fdd0160dc63549b,49,55),(0x4efb5cc0109bc7264,50,56),(0x9abcfe8e0a3a23045,52,55),(0x973b6803c5132c472,55,57),(0x395c955f9a18138a2,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t11247 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11247

namespace W113Vega13.C00.N11248
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11248.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x87d24d13fe1d52c928,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,0x10d25a12366e6d0fac58,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0xf62f9da2f5d9db290cc,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102013902]⟩,⟨2,0x6053be16e5db5e6639e,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0xbbf4c4567d5dfe0790e,0x110201000110,[.raw 2 0x35fdfd7 31 0x12d020f3805370a300f2c012828241422021d061a0c180617021304123c1b]⟩,⟨2,0xe4bc1a41f7b7817a102,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d020a370f320f30192c0a230a2204200a1a06191e013715]⟩,⟨2,0x12681e5a24e0aad45e18,0x1001010200110,[.raw 2 0x1f77fd7 19 0x1360205310530052c0a240420041c02190f0f]⟩,⟨2,0x428c0c2ba6c89f2005c,0x1001010100120,[.raw 2 0x1f777df 25 0x136020a3705320f300f2d192c0a2406210820021d04191e15]⟩,⟨2,0x1ff79d7bbcf889d9aba,0x12010000111,[.raw 2 0x3df7fd5 8 0x138020139020b04]⟩,⟨2,0xd64549d38a484702730,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1310201390138013006]⟩,⟨2,0x937db389de4bfff7fe6,0x1001010110021,[.raw 2 0x1f775fd 10 0x135022204012d020304]⟩,⟨2,0x266b84a463c9309d8d0,0x1001210111001,[.raw 2 0x1f7757d 31 0xf3805370a300f2c012828241422021d061a0c180617021304123c1b012d02]⟩,⟨2,0x28f44bb318d3d0c65d4,0x1011010001021,[.raw 2 0x1d77f7d 23 0x12c020a370f360f30192d0a2204210620061904181913]⟩,⟨2,0xc5fa3d97d3c168cf52c,0x1001011010021,[.raw 2 0x1f75dfd 10 0x13502012d0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11248.length) := [(0x11468a00add11bd6c368,13,32),(0x10114f577363860dba5e,13,53),(0x1f3e47a3682141fa9034,13,56),(0xe6b73a2c1b1bbfe3a04,14,32),(0x59f015e7794c03e8fa20,14,34),(0x195ec648269d24443734,14,44),(0x9fb180cc5c6bc97695c,15,32),(0x800a2f0a13754de6df4,15,48),(0x20b3c0a283a078868d22,15,49),(0x28b478a0c23fb4c0b190,15,52),(0x3e3e0655a86e4d9f54e8,15,56),(0x102515b40dcf233e8ab0,17,32),(0xa31168ca6efc0d18c30,17,35),(0x464817955cb1c29bc740,17,44),(0x55f596b5363d48c20742,17,45),(0x4395de4269822f9e7c48,17,50),(0x4028e5925a31e0554658,17,55),(0x245f36f41a7bbda77aa,18,40),(0x2e0e21cc071386b72652,18,45),(0x3e231adb6253e471dd46,18,55),(0x348354ca1346feb814c,19,32),(0x57d9a61c284e94fc74a8,19,35),(0x2410669853f3285afada,21,50),(0x793f8b1d58304e1bef8,22,55),(0x27a0ac10e54ab6a0bbc,23,24),(0x385fb9f65ed14beb4e34,23,36),(0xf919131be6b3cebe6cc,23,44),(0x4afa4070012de986208,24,24),(0x30a3f6c73eb27998db0c,24,36),(0x1a32ef7fbd7c951750a8,25,44),(0x1fac798bfc6bddee4c8,25,52),(0x1d90a0b6cee8d7370ff2,25,53),(0x521d697858d49dbcabbc,26,35),(0x1c7c3e5e8314e0af48e6,26,49),(0x1fd28f64cfe7d3f5587c,27,35),(0xb54cf177f2303065342,27,44),(0x2f506c5f20970712e094,27,45),(0x13eeee39278bdd17e7aa,29,53),(0xeb8289f9bf829696ff8,30,49),(0x8c801d60d4556a02ac,30,52),(0x2d658d368d5460e2fb38,30,56),(0x35e2315ca38f425405a4,31,44),(0x28fc79b0b5bf611e7e38,31,45),(0x1b83e9a79289940bc5e4,31,49),(0x130751e46ed23783762e,31,54),(0x580eb938d005a46b75c,32,33),(0x43f9b68bfc84001444,32,38),(0x2a809bf4acfa6d2c6910,32,47),(0x71af1c35ab9402b0ea,32,55),(0x12cd65de668ecfb86a76,33,45),(0x107631b1413a7fc10b1a,33,49),(0xaa446350cdf7d9ab5b2,33,55),(0x11622ca6cfb16f42f0fe,34,46),(0xe1f777eebcf03fbc858,35,38),(0x588fe3a0b002de87ce0,35,39),(0x839fcd3aa4fa17431e,35,42),(0x130dbd9e8d2fbf5699c6,36,38),(0x3c19e29e71c466555b8,36,40),(0x25fee6c6892b3a08ef2,36,42),(0x1f6f6eacf6295cb1eba,38,44),(0x128393fc10c0c7b22fd,38,48),(0x37d9e74d74468d45d08,38,56),(0x8d65d1d848d10f1394,39,44),(0xc92d56112676eb48ad,39,54),(0xfcf2238ec2448a0e43,39,57),(0x22d9957cc87d86ff17,40,40),(0xb02c750b883da687ebb,40,48),(0xd4bd72b8a3675bc5159,40,56),(0x687b441991dc6212430,40,57),(0x1bddcbda7356820eb6e,41,49),(0x301d09f049a5dbd2cff,41,56),(0x352e2feefb46120fedf,42,45),(0x3d5543d401cc00b84647,44,51),(0x12a7196ab184c9529ee,44,53),(0xe74d576b8bf6e2fc3520,52,55),(0xdbc692c96ac1f8f8673,53,53),(0x49d9ae3fdc0294bdf36f,56,56),(0x16edd69b6b0ecc4e82d1,57,57)]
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
theorem conclusion : AffineWireTree.Solves t11248 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11248

namespace W113Vega13.C00.N11250
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11250.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xd376a41044ab19e72018,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,0x10fdde28e9a55aed3966a0,0x110201000111,[.raw 2 0x35fdfd5 10 0x1340130012d06013202]⟩,⟨2,0x83395c9952c4bef21bfaa,0x110101000120,[.raw 2 0x35ddfdf 23 0x12d020f380a370f330a320a2c282204210a1a06193213]⟩,⟨2,0x33f2da3dde52b185eac634,0x210010000111,[.raw 2 0x3df7fd5 8 0x139020138020904]⟩,⟨2,0x395f2722cb32605436961c,0x1001010200110,[.raw 2 0x1f77fd7 19 0x1360205310530052c0a240420041c02190f0f]⟩,⟨2,0x2c2777c0be089bf6defa,0x1001010100120,[.raw 2 0x1f777df 27 0x136020a3914380a3305320a2c0a240a220a210220061d02192317]⟩,⟨2,0xa32642ab629226820f14,0x110020000111,[.raw 2 0x35fffd5 28 0x139021938643519337d32192d0427012628200a190a183217029317]⟩,⟨2,0x1d6503a5888083f810fdfa,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x1326d5c5a4c132b0a8a50c,0x1001010110021,[.raw 2 0x1f775fd 10 0x135022204012d020304]⟩,⟨2,0x107727d40734373cbcc618,0x100120111100,[.raw 2 0x37df55f 25 0xf39053805370536053305320a30052d042006180f15012b02]⟩,⟨2,0x4de3d8f99fcaed6f6923c,0x1001210111000,[.raw 2 0x1f7757f 10 0x1320201340130012d06]⟩,⟨2,0x27665b45a1178e532fdd16,0x1011021000011,[.raw 2 0x1d7dff5 25 0x12b020f39053805370536053305320a30052d042006180f15]⟩,⟨2,0x93c0fa40340977ee45da2,0x1011010000112,[.raw 2 0x1d77fd7 6 0x13402013002]⟩,⟨2,0xcf71322a54817ac109c18,0x1011010200110,[.raw 2 0x1d77fd7 21 0x14360534052c0a2b0a220620021d020f1411013002]⟩,⟨2,0x1b725029a888ae0ac7bbcc,0x110101011021,[.raw 2 0x35ddd7d 27 0xa3914380a3305320a2c0a240a220a210220061d02192317013602]⟩,⟨2,0x54e9793b6650f139407de,0x1011010001021,[.raw 2 0x1d77f7d 23 0x12c020a370f360f30192d0a2204210620061904181913]⟩,⟨2,0x5497b738545fe8607872,0x1001210111001,[.raw 2 0x1f7757d 31 0x143905370a340f301e2c012832243c220a1d081a181816170812731b012d02]⟩,⟨2,0x2209480b69376b21b9a9a,0x110101211001,[.raw 2 0x35ddd7d 19 0x5310530052c0a240420041c02190f0f013602]⟩,⟨2,0x96f4ca398c2f40e9b8a2c,0x1001010101021,[.raw 2 0x1f7777d 12 0x1360130012c06012d020404]⟩,⟨2,0x74be1ed9a17394e66a8b8,0x1001011010021,[.raw 2 0x1f75dfd 10 0x13502012d0222020306]⟩,⟨2,0x4465d74ed65c77da59b14,0x110100101120,[.raw 2 0x35df75f 10 0x12d0222020306013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11250.length) := [(0x25e075492760894fbc24cc,14,44),(0xbd507e4ec33a34019b5f6,14,45),(0x43114fe5f6878d2008bc8,15,18),(0x41176600edbffaa2bd2dc4,15,24),(0x1e4430b614219a56d87880,15,33),(0x39a2b17cc4ffd7bb9bfd22,15,48),(0x212e3c4c5f7d71ab6692b2,15,52),(0x93ba2a54613cc2a3b181ce,15,57),(0x1d6760985bcd675053e608,17,29),(0x8d1af8fe1b44f40c948c70,17,34),(0x1af91bfe0f8565eeb9db76,17,44),(0x6bec929c6b34dd68b8611e,17,45),(0x29f8cec563ffb3c96fdcf8,17,50),(0x6e2a3732b1a57571738a76,17,55),(0xd5b01971c36e8bb36d9c32,17,56),(0xa278184ddee3858ac1b80,18,29),(0x6b310a7c23994ce48d5de,18,45),(0x16ffe2a27c010616399cd6,18,50),(0x32b9ecf7e5ded6891a99b0,21,25),(0x11b855223b4254c4d6d01c,22,32),(0x337dd82fa867450522abec,22,56),(0x3c157b835894528f01788,23,29),(0x20a266045620ede4a50778,23,32),(0x30cb122bd39de199b9e2e,23,40),(0x91923c39a615bf8183e0,23,45),(0x2ed39cd774e7a80d25e58,24,24),(0x13c6c919479239220a150,24,42),(0x71bb014bff3ab3d57471a,25,43),(0xd8a7021af6822e60e958a,25,52),(0x502e67991083596d97c26c,26,44),(0x33291e9fb364f328b73d8a,26,54),(0x6465cc7cd7fc0f6146db6c,26,55),(0x436734b47d9fb20e06060a,26,57),(0x2a3c04d1f496537e1ccf0c,27,45),(0x25f8328ace9a8b0b78378,28,40),(0x59cf9616b4c030ccf35c8,28,50),(0x8a32be2cba18fe08e8a54,29,31),(0x1151e065096a8fff00bc8,29,40),(0x4aa4646dbbc195ed2a7c10,29,53),(0xdca3f8c28a30585e322a,29,56),(0x65ac50f5d6999e771c618,30,32),(0x6199fc9684206088a96340,30,52),(0x1466df41486553e834d0ac,31,32),(0x86f8ce82ef314f55ba1bde,31,44),(0x49ee29331060f3fb32065a,31,45),(0x2d3185cad1a4bb91ca10a8,31,57),(0x1a15c59308e1e4c43855d8,32,32),(0x7b7370a4ffc848bd34e40,32,33),(0x28528257caf6e66371aec,33,33),(0x293ffc3ce134068105a4bc,33,55),(0x26caacf8a5334e03287560,33,56),(0xf9467fd996707ff23b660,33,57),(0x18808592391bbb500f86f4,34,38),(0x46353f5045fc5264747a8,35,39),(0x1167a44d6c9934eeeb8e42,36,38),(0x40cf9ed7051dd05242439,38,44),(0x508d7889f1cc17d5ae5a2,38,45),(0xd6eba0053519cc605797,38,48),(0x78716090285906f23ed69,38,51),(0x39e6b6a2672e2a33de168,39,44),(0x114d8307a9bef795dbb85,39,51),(0x9e637586d4f07ef636022,39,54),(0x15e8f7fc6f105d9ac4ca,40,40),(0x18fb5d5e305fefa27ab47,40,43),(0xb87493c11c7131b0bd938,40,48),(0x13c4c76f69004cccbe4f6,40,57),(0xdb2b0988330831593783,41,51),(0xd93c7be9f2c04e5f31632,41,57),(0x5cad2cb9173abe0481ec1,42,57),(0x22799ede65978dceb7d69,51,51),(0xf7be200b5329f5f96fc040,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t11250 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11250

namespace W113Vega13.C00.N11251
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11251
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11251.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x18f07,0x110201000111,[.raw 2 0x35fdfd5 10 0x1340130012d06013202]⟩,⟨2,55877,0x110101000120,[.raw 2 0x35ddfdf 23 0x12d020f380a370f330a320a2c282204210a1a06193213]⟩,⟨2,0x1f117,0x1001010200110,[.raw 2 0x1f77fd7 19 0x1360205310530052c0a240420041c02190f0f]⟩,⟨2,0x2ab68,0x1001010100120,[.raw 2 0x1f777df 29 0x136020a380a370a330530052d0f2c14240a2208210620041d02192319]⟩,⟨2,0x36be6,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,3891,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0x30512,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102013902]⟩,⟨2,36070,0x1001010110021,[.raw 2 0x1f775fd 10 0x135022204012d020304]⟩,⟨2,77668,0x1001011010021,[.raw 2 0x1f75dfd 10 0x13502012d0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11251.length) := [(2794,0,0),(5017,0,1),(5202,0,2),(4855,0,3),(5165,0,4),(5555,0,5),(5275,0,6),(5388,0,7),(5583,0,8),(5470,0,9),(5799,0,10),(5149,0,11),(5244,0,12),(0x278a4,0,40),(3123,1,1),(5524,1,2),(6019,1,3),(5763,1,4),(4775,1,5),(5619,1,6),(5125,1,7),(4881,1,8),(5019,1,9),(4593,1,10),(5447,1,11),(5513,1,12),(2717,2,2),(5364,2,3),(5822,2,4),(5067,2,5),(5508,2,6),(5175,2,7),(5091,2,8),(5386,2,9),(5355,2,10),(5246,2,11),(5468,2,12),(0x6c182,2,32),(0xacdab0,2,35),(0x34f636,2,36),(0x6faca1,2,44),(0x505ad8,2,45),(0x42f377,2,55),(3395,3,3),(4982,3,4),(5185,3,5),(5446,3,6),(5556,3,7),(5173,3,8),(4789,3,9),(3993,3,10),(6072,3,11),(5429,3,12),(58517,3,44),(3493,4,4),(4480,4,5),(5722,4,6),(4596,4,7),(4488,4,8),(5565,4,9),(5601,4,10),(4842,4,11),(5665,4,12),(2976,5,5),(5305,5,6),(5703,5,7),(5975,5,8),(5165,5,9),(5589,5,10),(5246,5,11),(5290,5,12),(2976,6,6),(5130,6,7),(5251,6,8),(4597,6,9),(5137,6,10),(4376,6,11),(5931,6,12),(2875,7,7),(5673,7,8),(5246,7,9),(5210,7,10),(5608,7,11),(5212,7,12),(2963,8,8),(5109,8,9),(5507,8,10),(5170,8,11),(5264,8,12),(3229,9,9),(5901,9,10),(6155,9,11),(4688,9,12),(3303,10,10),(4769,10,11),(5217,10,12),(3586,11,11),(4481,11,12),(0x37d069,11,44),(0x161bd2,11,45),(2967,12,12),(0xa8ff4,14,35),(43796,14,44),(91462,14,45),(65172,14,55),(43095,15,35),(36889,15,48),(76942,17,32),(0x2f865,17,35),(0xb0fce,17,36),(7697,18,32),(0xa514c,18,45),(0x55db4,18,55),(0x49487,19,35),(0x292c9,24,24),(0x5333e,24,32),(0xb1ae0,24,36),(0x21f9f,26,45),(0x43a36,27,35),(0x6be1f,27,45),(20266,28,35),(6061,28,49),(5418,29,38),(4886,29,40),(0x306d1,29,46),(0x18f74,29,49),(0x1d9cd,29,56),(0x26d73,31,45),(27103,32,32),(0x84f9b,32,46),(0x7c70d,32,49),(0x72f89,32,52),(20224,32,53),(3831,33,35),(0x44e42,33,45),(0x40ff7,33,55),(31295,34,38),(68125,34,40),(0x1a9e5e,34,46),(0x42926,34,49),(0x15d136,34,54),(11467,35,42),(0xeda2b,35,47),(0x1719d5,35,52),(0xf1093,36,51),(0x318da9,36,52),(0x55bb3,36,54),(20765,40,46),(17167,40,48),(7240,40,51),(0xcc7e5,43,51),(0x26254,44,46),(0xac1b5,44,48),(0x78a78,44,51),(0x172528,44,52),(33240,45,45),(0xb38dc,45,46),(0xac13b,45,49),(0x17c11c,45,52),(84450,45,55),(0xac729,46,49),(15039,48,50),(0xa6858,48,55),(0x351dc,48,56),(0xa77b8,49,49),(0x35b705,50,52),(0x25344d,52,55),(0x737b2,53,53),(0x9a678,54,54),(6032,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(318,![15,-28,-5,-40,-2,13,-6,0,13,16,39,-16,-5]),(122,![2,-10,-10,10,-34,12,-25,16,12,17,-6,40,-23]),(408,![5,-5,-9,9,-40,26,16,16,27,-39,-10,-28,15])]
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
theorem conclusion : AffineWireTree.Solves t11251 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11251

namespace W113Vega13.C00.N11255
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11255
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11255.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2da7ef5702caff8e5f04c,0x1001010100120,[.raw 2 0x1f777df 12 0x136020130012d012c020408]⟩,⟨2,0x111c852d39dc74c351982,0x1001010200110,[.raw 2 0x1f77fd7 30 0x13602323732316430322c0129042864221e2128200a1d0a1c141901e119]⟩,⟨2,0xade58313f6371bd18980,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d0201360130012c020408]⟩,⟨2,0x1a0dcf1ef26eb6fdf8fee,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x6810df1fadcb2c39dfe2,0x110102000110,[.raw 2 0x35dffd7 10 0x12d0201370135012f06]⟩,⟨2,0xe3a6828841c59e3aa010,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x1ef7d4a35305167b3fac4,0x110021000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x264371044a67d41b2d990,0x110012000011,[.raw 2 0x35f7ff5 19 0x13a020a370535021d021a021804110a0c0f0f]⟩,⟨2,0x2c735693f565ff7093c94,0x11010000112,[.raw 2 0x3d77fd7 8 0x139020130020c04]⟩,⟨2,0x310ba2f18a6fc5f83512,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,0xc627fd077f437430a75c,0x1011010001021,[.raw 2 0x1d77f7d 12 0x12c0201360130012d020408]⟩,⟨2,0xfa3d5fe956fe406186a6,0x1001010110021,[.raw 2 0x1f775fd 10 0x135022204012d020304]⟩,⟨2,0x5bfcabe427e67424c3e2,0x1001010210011,[.raw 2 0x1f77df5 12 0x1350222040137012f012d06]⟩,⟨2,0x112138c88bad21b6adf7e,0x1011010000112,[.raw 2 0x1d77fd7 6 0x13402013002]⟩,⟨2,0x172cfd9a49dc139cea0b6,0x1001012010011,[.raw 2 0x1f77df5 10 0x135020137012f012d06]⟩,⟨2,0x1fa4873aafe73e86d950,0x110101211001,[.raw 2 0x35ddd7d 30 0x323732316430322c0129042864221e2128200a1d0a1c141901e119013602]⟩,⟨2,0x10b862a36191f3caacb2a,0x110100101120,[.raw 2 0x35df75f 10 0x12d0222020306013502]⟩,⟨2,0x5a76758fea28e22b5b52,0x110102101100,[.raw 2 0x35df75f 10 0x137012f012d06013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11255.length) := [(0x2c32113adf554293d81d0,12,17),(0x2ed73a78632cda9161b20,12,18),(0xe88499a98057460665e8,13,18),(0x1f53f7c9a161f4b24078e,13,44),(0x9f9aa75fb9ccb19dc9204,13,53),(0x1c23fd855b0ea622d140,14,29),(0x8599c7ac23fefe34eba30,14,34),(0x1feda439afbb9dcff1eaa,14,58),(0x25fec113b21e0f5907684,15,24),(0x3601236bdfb0cbc0af48,15,32),(0x465427b1f777c6cb1992c,15,49),(0x623701eb87a12073814f0,15,52),(0x2c99b13b6c316a5794a90,15,55),(0x2c0db0b0c3f005e27cbbc,17,19),(0x1d77cd58ca50bc59c2d94,17,35),(0x868242ef0870c7a0d99ba,17,44),(0xc317451214e1c87ac1672,17,45),(0x4f30c91e8b61fa3bf0e4,18,18),(0x86c01326b1433d017604,18,29),(0xa4a118133632afc3b60a6,18,50),(0x6cb185cf83c2c8ce24738,21,36),(0x31d4be6b2cb6e91c3598,23,29),(0x3f4e6ff9006b7a466e870,23,34),(0xb0ca5f805e871de0d1d78,24,36),(0x2a15ae8ceb9d6715e58e6,24,52),(0x31d7f6223b5d3185741c8,24,55),(0x6274ac0130673dd05ea5e,24,57),(0x3f70cbd97c54000af5af2,25,49),(0x30471709ac7a5e8f3d016,25,52),(0x455d8d5f714360baa808e,25,55),(0xd2ba4f57d4361afeccb2,25,57),(0x9411ac45157100c156d44,26,34),(0x489c89f01b3f7eabbe4e0,26,35),(0xfc2f3295c75b9222052a,26,44),(0x1dd01ba59047081ceffec,26,49),(0x834d355a5d2c6adc4728,26,55),(0xfffa4ace92cedaf47f68,27,34),(0x174ab6152326b825b19c8,27,58),(0x90785e6e5e7670aceffc,29,31),(0x66cc100e279aa8db7d0,29,40),(0xf759113faf6c329612c6,29,45),(0x8c5e038f3cdc1eeb83cc,29,55),(0xa57a53e1159d5b0919fc,31,34),(0xaadd5112354d75064bc0a,31,44),(0x60d31819f769507d41e62,31,45),(0x25289205bb8f81f761aec,32,32),(0x230337270f40dc234dac,32,33),(0xab8bd8fb43cff9376432,32,48),(0x2bdbfc2e5104956624044,33,36),(0x17af00320b11376c7d52e,33,44),(0x258950e9ad31a275d9924,33,45),(0xd4dcbc8ae55154e3d55da,33,49),(0xd766e7e060794df427c4,33,55),(0x1664c29c530f04df5c970,34,38),(0xfee5290cb32158397280,34,42),(0x726c4217c85f6c370baa,35,39),(0x10615af2ccd1a902bb156,36,38),(0x75901022af82182cee5a,36,42),(0x15fa4c679d556e1f77fddc,36,57),(0x7f7e35724749d3059f6a,38,44),(0x4207bed2100cb7dd0319,38,48),(0x3214c5f9a2d242a62f75,38,58),(0x472c9434910e66aa6bfc,39,44),(0x6f0d5efe669ceaba6e1c,39,58),(0x1d21040ff057f190b,40,40),(0xc960428c4aa9dcfc0437,40,48),(0x32a52660cd22c838586c,40,53),(0x1ee4dd9432e43d1d824e,40,58),(0x32a50500e2bb45f35bb3,41,49),(0x4abdf978f063c275fc6,41,55),(0x2abec75db71765551bfc,41,57),(0xc044e946d928356e0723,42,58),(0x1e010874de0b888b2a569,44,51),(0xda6d1337f512d60b8b395,54,54)]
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
theorem conclusion : AffineWireTree.Solves t11255 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11255

namespace W113Vega13.C00.N11256
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11256.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x95618ff5a2524aa87634,0x12011000011,[.raw 2 0x3df5ff5 10 0x13802013a012f012d06]⟩,⟨2,0xb229d4ff80ddba32e820,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d0201360130012c020408]⟩,⟨2,0x31db05e2959f6518f4cc,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x66553b5c2db8adf8462,0x110102000110,[.raw 2 0x35dffd7 10 0x12d0201370135012f06]⟩,⟨2,0x5cc278720afa63cbf4b8,0x11011000012,[.raw 2 0x3d75ff7 10 0x13802013a0131013006]⟩,⟨2,0x3884918fdcb298b356cc,0x1001010200110,[.raw 2 0x1f77fd7 30 0x13602323732316430322c0129042864221e2128200a1d0a1c141901e119]⟩,⟨2,0xb31728c2ccc95459ad76,0x1001010100120,[.raw 2 0x1f777df 12 0x136020130012d012c020408]⟩,⟨2,0x495ef0e40db5cb86c732,0x110211000011,[.raw 2 0x35f5ff5 12 0x138012f012d022408013a02]⟩,⟨2,0x616e925ce7a64cc4af38,0x112011000011,[.raw 2 0x35f5ff5 10 0x138012f012d06013a02]⟩,⟨2,0x2c8debd551eb8b0c064a,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x2f797b2416446eb83fe2,0x1001010110021,[.raw 2 0x1f775fd 10 0x135022204012d020304]⟩,⟨2,0xd16481310fdd44cb4642,0x1110010000112,[.raw 2 0x15f7fd7 10 0x13102013a0138013006]⟩,⟨2,0x5e4e21d82eec7938736e,0x1001210111001,[.raw 2 0x1f7757d 19 0x5310530052c0a22021d041804170f0f012d02]⟩,⟨2,0x80ee931fdc4ab0eeccd6,0x1001012010011,[.raw 2 0x1f77df5 10 0x135020137012f012d06]⟩,⟨2,0x141606e047cdfc90068c,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,0x40e802771cfdb3a371de,0x110100101120,[.raw 2 0x35df75f 10 0x12d0222020306013502]⟩,⟨2,0x25a230958c8a9721d1ee,0x110102101100,[.raw 2 0x35df75f 10 0x137012f012d06013502]⟩,⟨2,0xbd63684a14d330eb500,0x1101012010011,[.raw 2 0x1777df5 10 0x135012f012d06013702]⟩,⟨2,0x21e6efc343c8773670b0,0x1011010001021,[.raw 2 0x1d77f7d 12 0x12c0201360130012d020408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11256.length) := [(0xbd9e106aecd51dc278d6,12,53),(0x623a70e39889090bfe5c,13,18),(0x1f385cd2f3867e1f02118,13,53),(0x868083751332a1d8dccc,14,36),(0x3eb59db2c06e93e18294,14,49),(0xc46cd0c9904efd40b336,15,48),(0x147f5094b2c25c51c04ea,15,49),(0x13c74eb299b2446e2eee8,15,55),(0x130cc27800b47f1cec3ba,15,57),(0x4183da5ba0732d35546c,16,17),(0xf0c40e8f9a487f34b4a2,16,57),(0x8681f0081f00ed8fbd90,17,18),(0x5ef2c293e28e4685d9f0,17,29),(0x5172361360dae2d1aa8,17,33),(0x3760e8d791524bd09d208,17,45),(0x11372456ee62afec93e62,17,48),(0x12dfd9d35fed9809f54ae,18,47),(0x1ce852109b893c39ea3f6,18,50),(0x1dd90680dc96126ac59a,20,48),(0x612f28e49c756326dca8,22,47),(0xde7d9eeffc5d9b97c3fa,22,48),(0x14da5d1853d44a903f068,23,36),(0x37f1870c3a13e2d385f0,23,49),(0x107d8b20eea67b27c0d98,24,24),(0x2fefde16e314517cdd64c,24,49),(0x14fe02faf4d80120c7534,25,35),(0x54b84f8b73155b1c962,25,40),(0x1c7b96d42cdcb46b5cb44,25,49),(0x10dd41956492d78822c56,25,55),(0x38562f7d2609ac50b8184,26,35),(0x27c8861e3de758372168,26,44),(0x647f28fc6236709bf750,26,47),(0x253748efbd3acf4de2a6e,26,49),(0x40268132c89abd83accc4,27,34),(0xcbb9012b44586e69b6a,27,49),(0x4564f03a8ae818272da,29,38),(0x28b738fee392dca39a5a2,29,46),(0x14324a3794e1deaed3d76,30,44),(0x5e4cb1e986692a09c49a,30,57),(0xd78e3d7a662853683580,30,58),(0xa6a9fbe32f2a3fcec7f0,31,34),(0x2adb89e0f863b1d3f6db8,31,44),(0x2898e6383fe7ca2d34da6,31,45),(0x31d8b2862848be1e6e2e,31,49),(0xa89b81a72b1fb12e5284,32,32),(0x1c0ebebfd6985f5148,32,40),(0x8710e8a07616c7700592,33,44),(0xa99dc0dc05c2bf1e1e70,33,45),(0x1db65b00f80140a7185b8,33,49),(0x7e3c0d097dd52a1907c8,34,38),(0x6c837184fe705b385e0e,35,39),(0x4108711744cc1583c398,36,38),(0x444201af908880e73e86,36,42),(0x4b727a2d924be3182ec9,38,44),(0x103f4215f259020da634,38,48),(0x58fe59bd9eac4322432,39,45),(0x699397cbb8069d24e48,39,48),(0xd605342b9d1952570f,39,58),(0x258e2739f87b178ece99,40,48),(0x2a32cc1363bde6a249ed,40,53),(0x4b6d001b5a924962110f,40,57),(0x8f73aa00e7779a829b3,41,53),(0x1e482b55c7dd75ac7b9e,41,56),(0xcc437912c2f4ecd4f22,41,57),(0x4d33b4aafb41ba1b0148,44,51),(0x44ac91d56a11456c03504,44,53),(0x39745534aae7452d8e913,46,49),(0x14439e819ad6c5dd44bc4,47,58),(0xc43e543fd93ff444b1ba,49,49),(0x2a8473c8db49107bc03b4,50,55),(0x9a2c38031bbf30cdb3873,53,58),(0x393276faccd7c1be9dd4e,54,54),(0x17b9a83da18f88abe736c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t11256 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11256

namespace W113Vega13.C00.N11257
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11257.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x179b1a8ef9a3da7c45a4,0x11012000011,[.raw 2 0x3d77ff5 25 0x138020a390537053605350a31053002210220021804111415]⟩,⟨2,0xcc71ac8988dc4611c40,0x1001010200110,[.raw 2 0x1f77fd7 30 0x13602323732316430322c0129042864221e2128200a1d0a1c141901e119]⟩,⟨2,0xb97dd57408db376c440,0x1001010100120,[.raw 2 0x1f777df 12 0x136020130012d012c020408]⟩,⟨2,0x38150409b22396db5c,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x9c7e5a42f05fecd3910,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d0201360130012c020408]⟩,⟨2,0x2bbce6fc4620f05c870,0x1001010110021,[.raw 2 0x1f775fd 10 0x135022204012d020304]⟩,⟨2,0x5317a5286b36bd47c38,0x1001210111001,[.raw 2 0x1f7757d 19 0x5310530052c0a22021d041804170f0f012d02]⟩,⟨2,0x5688be5f120156b5d4,0x110101011021,[.raw 2 0x35ddd7d 12 0x130012d012c020408013602]⟩,⟨2,0x7e98275ae954e9a544c,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,0x95a190790107ff28ff0,0x1120010000111,[.raw 2 0x17f7fd5 21 0x13102053905380537052c0a230220041d04180a11]⟩,⟨2,0x174417496d2eff02404,0x1001010101021,[.raw 2 0x1f7777d 12 0x1360130012c06012d020404]⟩,⟨2,0x344a03c4a857f9c1e14,0x1001012010011,[.raw 2 0x1f77df5 8 0x135020137020b04]⟩,⟨2,0x102b541cae2239de2e4,0x110101010120,[.raw 2 0x35ddddf 12 0x12d02040401360130012c06]⟩,⟨2,0x45652420a3e65927918,0x110101001021,[.raw 2 0x35ddf7d 12 0x130012d012c060136020404]⟩,⟨2,0x15b5573c00ad74516ec,0x110101201100,[.raw 2 0x35ddf5f 10 0x137020b040135022204]⟩,⟨2,0x121d51f62a842bb1200,0x110101211001,[.raw 2 0x35ddd7d 30 0x323732316430322c0129042864221e2128200a1d0a1c141901e119013602]⟩,⟨2,0x7f8ae0844419fddec8,0x110102101100,[.raw 2 0x35df75f 8 0x137020b04013502]⟩,⟨2,0xd3ba2242eb72cabe9c,0x1101012010011,[.raw 2 0x1777df5 8 0x135020b04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11257.length) := [(0xa27fae87426404cdc,4,40),(0xce5fb22f5d123940ad4,13,44),(0x42fd23c11c7bfe3b428,13,53),(0x1642ff0a942795a907f0,14,34),(0x4376404fd5151b8a7b0,15,24),(0x255f16edeedeb90cbf8,15,32),(0x420302677104f798c260,15,52),(0x6fe1d1a9b99a3a3e110,15,55),(0x14fc9533e86897b90950,17,29),(0x324fdd864b41527d978,17,34),(0x82927c46df4b97c5d10,17,44),(0x592455204bc926ad09c,17,45),(0x121fb8eadbb702c8e500,17,49),(0x4afde5a610408e1809e4,17,57),(0x2753ff8caeaea2c4f98,20,24),(0x1f947e740d70e01a7458,21,49),(0x91152117cf27a5dd8d8,22,24),(0x11213a8c3068dae45b30,22,47),(0x83fd0e039a054842bb0,22,53),(0x60b22b667aaf9a5acc0,24,24),(0x22d3d4a86031e09cb8,24,26),(0xa528df45ae258571f90,24,29),(0x62415fccae5f06d83c8,24,31),(0x1bd95082d801fedac50,24,34),(0x19aa39cb1e809f419dc4,24,56),(0x59b5a1ca0612b64f630,25,25),(0x2299b4a032146ba85378,25,35),(0x24053ca550f166853c08,25,52),(0xe3a6c186c12d35a1b4,26,26),(0x8bbac69f2bd134eef1a,26,54),(0x530fe09476a2ca62378,27,29),(0x178f53a0df8a8753d2e8,27,34),(0x65696930f3c63d3eba6,27,54),(0x1998058c169115096564,27,56),(0xb1bedc060d230c756a4,28,48),(0x6c4cf1af9b0dbe06630,29,31),(0x116bb653791452d4b2d0,29,46),(0x4a071fc02c10364bd4,29,48),(0x18e69601678bf58bebcc,29,53),(0x9419d163229a637db4c,30,56),(0x2fefd8300a5d744f2320,31,44),(0x2b367edc1bc5f4ceb32c,31,45),(0xad336457762492d91ec,31,54),(0xd6ee9ca1885b85a5968,32,32),(0x16eb950fb642d6d57c,32,33),(0x46c6783d16ba8531268,32,57),(0x9041dce3421a922a752,33,44),(0x872bbd5f9b4fba51dea,33,45),(0x33373608b9ea5469741c,33,49),(0x1cc7b1b3e6cecae36f06,33,57),(0x54a022210e1a638ee9c,34,38),(0x3f0ccafbfe49c7dda8,34,42),(0x317235c970a4b630bec,35,39),(0x219b386ef63d7d96f2c,36,38),(0x7b1cee2303b58432870,36,40),(0x15aae9e83ab341379454,36,52),(0x199542d525952282930,38,44),(0x4de15896d5652eecb08,38,48),(0x7269ecd8ded91a81c,38,49),(0x1aaac41bfc4b5e1f67a,38,56),(0x2e15b9cd29d7874d66d,39,54),(0x2fa7155294ec47ffc01,40,48),(0x223a2a0796ceb86547a,40,49),(0x51f31b188ce04720fd,40,53),(0x636545d7f0626a20a83,40,56),(0x1b7a128da4f8b60b253c,44,53),(0x128614f136d560b3ce9,45,45),(0x2dc475f80a2186a8b490,47,47),(0x4d8db8c9ff280360dc8,47,51),(0x1477f746520bf3b22c10,51,51),(0x14390db4dc0eac78ee6a,52,53),(0x9f89063f9c0af6367566,52,57),(0x145d8944276a8f0f3209,54,54),(0x1a1b53c7bce77438a98c,55,57)]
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
theorem conclusion : AffineWireTree.Solves t11257 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11257

namespace W113Vega13.C00.N11258
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11258
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11258.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1c51de2d715406e2,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x554cbb6737b7d6c,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x1b721b75cff25d80,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d0201360130012c020408]⟩,⟨2,0x6205dd8fb00e90e,0x1001010200110,[.raw 2 0x1f77fd7 30 0x13602323732316430322c0129042864221e2128200a1d0a1c141901e119]⟩,⟨2,0x21bc6fcaef36d10e,0x1001010100120,[.raw 2 0x1f777df 12 0x136020130012d012c020408]⟩,⟨2,0x19a14ac93c7dd4c0,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x735da622133fb72,0x1001010111021,[.raw 2 0x1f7757d 12 0x1360130012c020408012d02]⟩,⟨2,0x313806ebffce95e,0x1001210111001,[.raw 2 0x1f7757d 19 0x5310530052c0a22021d041804170f0f012d02]⟩,⟨2,0x11c1c3e7fdc5d254,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,0xc1df6520409fb2,0x1001010110021,[.raw 2 0x1f775fd 12 0x13502220401380133012d06]⟩,⟨2,0xc7c4a088f6d9a4c,0x1001012010011,[.raw 2 0x1f77df5 8 0x135020137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11258.length) := [(0x70025d78d514fbb8,9,54),(0x99d6e2015ed775f0,11,48),(0xf15fb8acfb00138,13,44),(0x366a27e05d336098,13,53),(0x7b6630d32496dd04,14,34),(0x153b6e2e950c4360,14,36),(0x32d3d3373b6de5b0,14,44),(0x21383cdade76ce34,15,52),(0x7872979c7794d2c,17,29),(0x2c525f485d23f900,17,45),(0x105b8330110891ea,17,54),(0x30e06ae00278e368,18,53),(0xbcafb741cc332d4,21,35),(0x8217e60cc8a3b88,22,46),(0x1eaebf06321c894,24,31),(0xcc168e93ddc6bbb8,24,34),(0x412c85c330a0f834,24,36),(0xd98eb0b90d2762,24,47),(0x5b4b571065ebf294,24,48),(0x2598439db5f69d30,24,50),(0x6d280eec5ad02c4,25,32),(0xd67d11d15f5e0bdc,25,35),(0x397aecb169a83656,25,52),(0x44c4c455a288dca2,25,55),(0x5e00414e59cebbb0,26,44),(0x2ebf56cdf38319b2,26,45),(0x2110179c5b400d68,26,47),(0x94b5f309473bc0c,26,49),(0x1f1d636d526affa4,27,34),(0x31d66389c9fb2ade,27,45),(0xc23540da447060a,27,49),(0x2a252a89154377a,27,54),(0x22c435eac84cff8e,28,46),(0xc6b29f8632aae0c,29,35),(0x6236cb94a4064c,29,38),(0x39a155b54db69d6,29,40),(0x17041b381c9459d2,29,47),(0x1d76941868a37606,29,48),(0x195b6ffcad7d78bc,29,53),(0x341a25b607423b92,31,45),(0x3dbed54bf8df8bf6,31,47),(0x261c7e9ebe2e072,31,49),(0xc23540da447060a,31,56),(0x40fc4030df42d78,32,34),(0x319e70ce7ed1da98,32,35),(0x319e70ce7ed1da98,32,36),(0x81f51e871712dd9a,32,44),(0x3c920073f2c147b2,33,45),(0x28c1a087d194744,33,49),(0xd0fc34c1f7c2144,33,56),(0x44dff0b9063690a,34,38),(0x54130bb3f2257e2,34,46),(0x70a3a0d96a581698,34,55),(0x2f1b19c201b3020,35,40),(0x9e88b63e6173fec4,35,52),(0x37215b2f4daf1a06,35,55),(0x196cdac776218d7ec,36,52),(0xc673d230137071,38,44),(0x180e960688dcf41,40,46),(0x55182cc28ed4e5,40,51),(0x2688303a9908a13,40,52),(0x3db448a8204ceb1,40,53),(0x9ef7718a6f9b012,40,55),(0x915a50529da6ba86,43,51),(0x676e78786e8b09e,44,46),(0x3fbf2e2c69d33b0b,44,51),(0xa21b566d993612b5,44,53),(0x6b33b2e161990a9,45,48),(0x21e94fc908532b73,46,49),(0x13fc932e656a545,46,55),(0x75220d4143233538,47,47),(0x2f0ef73614e0f1d5,47,50),(0xd54243f6475767c,47,54),(0x93e841325abaef1f,47,56),(0x1d891207db03c5e1,48,56),(0x2df76c0a5beabeeb,49,52),(0x85d0e631328cde9e,50,52),(0x3f6eddee32460f8f,51,55),(0x369996cb93189f9b,53,53),(0x54919f157c5837f9,54,54),(0x1e5852221ab18f19,56,56)]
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
theorem conclusion : AffineWireTree.Solves t11258 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11258

namespace W113Vega13.C00.N11262
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11262.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x15ebad265eaa9e1f37a,0x11021000011,[.raw 2 0x3d7dff5 21 0x139020538053705310a300220061802100a0c0f11]⟩,⟨2,0xa14a9f6cb0f491fe90,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,0x8e8f1a476ebd8aff88,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x4a9ba1385c3b144b80,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d020a370f320f30192c0a230a2204200a1a06191e013715]⟩,⟨2,0xa716b1ef5ccf9ee356,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x22d9c342f17b6fc704,0x1021010000111,[.raw 2 0x1f77fd5 12 0x1340201360132012d022308]⟩,⟨2,0xaad8ef5e1c5985b4d8,0x1011010000112,[.raw 2 0x1d77fd7 6 0x13402013002]⟩,⟨2,0x254b4d7b0c9943c68a,0x1011010200110,[.raw 2 0x1d77fd7 12 0x1340132012d022308013002]⟩,⟨2,0x311cfec3e417891046,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0203040135022204]⟩,⟨2,0x60ca5eb0ef60701fe,0x1021010100110,[.raw 2 0x1f777d7 12 0x1340132012d022308013602]⟩,⟨2,0x840d3cedec4a3be0,0x1100120111100,[.raw 2 0x17df55f 21 0x538053705310a300220061802100a0c0f11013902]⟩,⟨2,0x959e52b8f75db61342,0x120101011001,[.raw 2 0x37ddd7d 12 0x1360201340132012d022308]⟩,⟨2,0x5a97041e1b30e18c00,0x1001010110021,[.raw 2 0x1f775fd 10 0x135022204012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11262.length) := [(0xb1ad594331ee6a441c,12,22),(0x1676eec907cbcc77a8,14,45),(0x810a0add621e8e9484,14,55),(0x8f6be89c1503b83b8c,15,24),(0x242d73da3f5fd04c7c,15,26),(0x10a5146796752452c40,15,34),(0x22e26c612557c9208fa,15,49),(0x1d2ece81ea801020262,15,54),(0x12ade80202cc398beea,16,52),(0x37536e43ca1370df68,17,29),(0x256849d5f37e00b6534,17,34),(0x94d184a0e691de8f6,17,39),(0x19403936c9abe103a28,17,44),(0x1eb0de2da776853f6,17,45),(0x3777b202614feb5f3c,17,50),(0x31420d0a6cb3f7db68a,17,55),(0xd86da1ed72d2a1d572,17,57),(0x7b195511cd251b2eb4,18,18),(0x55dfcadb21bc027880,18,25),(0x5b51b2bf0e0a221f50,18,57),(0x22cafe4b083783066e,21,44),(0xe7fa1612af7b14f240,22,55),(0x185c2e4585f660ab7b0,22,56),(0x18a9ac0449ce67d679e,23,44),(0x32c91996e90446e56ac,23,45),(0x149b44facf7dca2eb38,24,24),(0x16b96acf654251041c0,24,34),(0x28914fbc0eac6cc8bc,24,40),(0xaa3890b929d0b949e,24,42),(0x92d7b4ee58ff4be7c0,24,55),(0xe45af5eb8e4e79cd9c,25,32),(0x2f9e3824e4016c0984a,25,43),(0xe44393777889314af4,25,44),(0x1e5e1c312f392511ba,25,54),(0x12ce8d26b96547d39dc,25,57),(0x56eced20e1e1a8ba14,26,32),(0x3b754d9f7af59f4cd30,26,34),(0x152b090cc12f9cfba6c,26,35),(0x420221acd11c2840d8,26,44),(0x26712c0d6139115de4,26,49),(0x1ba168d533e200221c6,26,55),(0x137583e0392daa806a8,27,45),(0x1116106a237ff42eb6,27,49),(0xf961d9ee685333e53e,27,55),(0x10b7a84fe588284eee8,28,36),(0x32ea6e6520b76b6c5a0,29,36),(0x15fc34a44f98362a0d6,29,48),(0x1d5bf04892c2dcdf366,29,53),(0x1da31cbdbc71cbb3a6c,29,56),(0x1d6836656c5cbbb34d4,30,35),(0x2e0eb6cf1428f038834,31,34),(0x338f143400fc803fca4,31,44),(0x137cd3262980f4633ee,31,45),(0xb0bd31ba98f68e870,31,49),(0xdbe3ae04d1a723c080,31,55),(0xfde45143c5de32dff4,32,33),(0x418cf3d18af15b315b8,32,36),(0xc0298ddf68f927c75c,32,44),(0x2db309acc51dfc20c30,33,35),(0x15e50c56e0b99c239f8,33,44),(0x182fdfe3a1b73f2b46e,33,45),(0x14e07610d88c29f8ade,33,55),(0x57e3304f534fe86b12,34,38),(0x43603ac8933e45a862,35,39),(0x19f6922b3cf63e3504,35,40),(0x7432643abace5602ce,35,41),(0x265ecada94e847d004,36,38),(0x639ab6d7c427d441350,36,52),(0x30e57bd4f3185c871d,38,44),(0x5d9939b8476a7e2409,38,45),(0x5a1ed8c49125215292,38,48),(0x8654fd1929cc482b4,39,44),(0x57d6a18afb9d052f23,39,45),(0x6f2021fe2803e5580,39,57),(0x40d5cb70d43b6395fe,40,48),(0x6541ee12665e41d4fa,40,57),(0x37b8a56635157fbce1,41,48),(0x40927dd75205fa27db,41,49),(0x54c905d646aca34c5,43,43)]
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
theorem conclusion : AffineWireTree.Solves t11262 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11262

namespace W113Vega13.C00.N11263
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11263.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x25f1a792a83b6f264c64c,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,0x8733c7f5db0f3fd35e2b0,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x5d1caf4c493334a6577a2,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d020a370f320f30192c0a230a2204200a1a06191e013715]⟩,⟨2,0x29fd5ee9bedbea5fa0920,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x4fadef1fe39d7a29d7740,0x1021010000111,[.raw 2 0x1f77fd5 12 0x1340201360132012d022308]⟩,⟨2,0x35de3880001248ab76ef8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x2cc72cace36f3c74e658e,0x1001210111001,[.raw 2 0x1f7757d 19 0x5310530052c0a22021d041804170f0f012d02]⟩,⟨2,0x2052da58f6b6d702fa00a,0x1011010000112,[.raw 2 0x1d77fd7 6 0x13402013002]⟩,⟨2,0x1fd47167e1d6dc7866672,0x1011010200110,[.raw 2 0x1d77fd7 12 0x1340132012d022308013002]⟩,⟨2,0x5aa4d5104cd79abf7f6d0,0x120101011001,[.raw 2 0x37ddd7d 12 0x1360201340132012d022308]⟩,⟨2,0x7fe44984f2d5f52e5d7a4,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x1a53840eead3b5323646,0x1021010100110,[.raw 2 0x1f777d7 12 0x1340132012d022308013602]⟩,⟨2,0x4d288fba6bd6b4c062b48,0x1001010110021,[.raw 2 0x1f775fd 12 0x13502220401390133012d06]⟩,⟨2,0x274d8318fcbcfa52a41de,0x11011002011,[.raw 2 0x3d75ff5 6 0x13302013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11263.length) := [(0x633d3f69783831f075c6c,0,40),(0x37aed18ba6effc2ae758,13,48),(0x95d0ffd581debe5be4d20,14,34),(0x3890113ce0c033ed42b98,14,50),(0x1158a886738fbb7747904,14,55),(0x344a4de63dd6220c7bddc,15,34),(0x6289331ed502bd2ec2e1a,16,56),(0x188540a074722d8fc6d0,17,39),(0x2f5eea76526dad99b699a,17,44),(0xdb1c1ceda2f5f75920b7a,17,45),(0x40f580fe312697341be1c,17,50),(0x1b6e4d6ab321d90f99f24c,17,55),(0x563facb739f7ee79a5652,20,56),(0xbcd18c4c0176c0cefdd68,21,44),(0x810501267ab2a5a92ff38,21,45),(0x1a943ce385ad74617ece8,22,56),(0x444760d840eb59ba01d9c,24,24),(0x1c9c5bb2945baeb6d94,24,39),(0x1651c0694dea2065fdee8,24,40),(0x15fbdb303fb6a9c02c158,24,42),(0x95088a4a145f986abad04,24,55),(0xa97923659d274db0d45c6,24,57),(0x13d30197cf2f38b28d338,25,28),(0x740424334e86a154d5774,25,29),(0x2c7ef9552a53d993e7b64,25,32),(0x3cd21a131f6baa5943ce14,25,35),(0x1e82e165bfc87b51f533b2,25,43),(0x7873d146621c196a8df80,25,54),(0x2087fe77295c02dad1d140,26,34),(0x1acf6e811fb4e22f29e04,26,35),(0x117ede5bf8db59f99a7008,26,44),(0x5943a5d05d29445def5de,26,57),(0x15ecf373f28a9870141884,27,34),(0xd39ea0736485618b7f438,27,45),(0xae6d724ff8d9d3ca4520,27,55),(0xdba81960de41aeedc8da6,28,56),(0xb0409c48bbf0e9569d2c,29,32),(0xbc454178a1f8e5c1a58ae,29,48),(0x10d7b5dd4ba62f7ccbaa98,29,54),(0x3b4114489375f92e72b5a,29,56),(0x5de9ec236b24862d02248,30,35),(0x927a24b6357573b06d392,31,44),(0x6c9b9679bc9b4d70e4c5e,31,45),(0xe8da11c7e8a7ba3b2ee78,31,55),(0x102394f252fbf8afbbe70,31,57),(0x60c052a19495085693254,32,32),(0x4480bfb8f661bc76217d5c,32,36),(0xf092911cdca3641673240,32,44),(0x794f10832962701c983b8,32,50),(0x9ec3190a9cca986b0f3d4,33,34),(0x16f3e797e80b50ec649cf8,33,35),(0xc69f28d7d568e92408b76,33,44),(0xab388ac87a4ee32285a88,33,45),(0xe28135f6511cf4007453e,33,55),(0xa33b968adab907288468e,33,56),(0x415dbbfde965517993e3c,33,57),(0x3f11e5d29ee779bceee4c,34,38),(0x88322ae758fbf98024afe,34,46),(0x1a2d3f6541c3cba6d5f62,35,39),(0x1986e7c53db8b508bc9d4,35,41),(0x2c5f6b0d1967fcc9d40da,38,44),(0x2ce4216e64854ee85768b,38,48),(0xbebd8d637423f6a2783e,38,51),(0x20d5e1a3b7c66aa77f1f0,39,45),(0x69366d4bc50281bbda04,39,51),(0x780afa192c09713402c8,39,56),(0x11b1c3bc927f7e29e24e4,40,46),(0x136f3aff9175120118223,40,48),(0xf340c203b336216348ae,41,52),(0x81fee03c3a57f46e896b,41,54),(0xb846979a9ffa4682b6,42,42),(0x1de913e0f7de22525d6452,43,43),(0xe0c053962b9e40fab7e8b,43,51),(0xc07c013849462b12553c8,44,51),(0xb86dc74b4221b1fec01af,47,55),(0x1c2eff25a87c44b51adb3f,49,49),(0x626fe7072c15fda5a5f82,55,55),(0x2858f45dcf75edb755c18,57,57)]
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
theorem conclusion : AffineWireTree.Solves t11263 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11263

namespace W113Vega13.C00.N11265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2c4e1ca2752ef77a222a,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,0xf37b64acab52e7454fa,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x211eec7a911cabff193c,0x110201000110,[.raw 2 0x35fdfd7 31 0x12d0223391e3823370532232c01290a24018c220a1f021b1818381701cd19]⟩,⟨2,0x2056f3bfed7d3c6481ca,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d020a370f320f30192c0a230a2204200a1a06191e013715]⟩,⟨2,0x8b1cfe8dfa4a878068c,0x120100111100,[.raw 2 0x37df55f 19 0x5390537052d052c142208200218140f012b02]⟩,⟨2,0xbcdd0f3fa8743191618,0x1001210111001,[.raw 2 0x1f7757d 31 0x23391e3823370532232c01290a24018c220a1f021b1818381701cd19012d02]⟩,⟨2,0x26dd5a1fa991e1234a2,0x120101011001,[.raw 2 0x37ddd7d 12 0x1360201340132012d022308]⟩,⟨2,0x18137b604adfc3d39f74,0x110101021001,[.raw 2 0x35ddf7d 19 0x13602053905370f2d052c1423041906180a0f]⟩,⟨2,0x887a8ba9a5331f3fd06,0x1021010000111,[.raw 2 0x1f77fd5 12 0x1340201360132012d022308]⟩,⟨2,0x1f757457dc5c74046510,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205390537052d052c142208200218140f]⟩,⟨2,0x127f371de751522429aa,0x1011010000112,[.raw 2 0x1d77fd7 6 0x13402013002]⟩,⟨2,0x3965a90af82dd6d98ec,0x1011010200110,[.raw 2 0x1d77fd7 12 0x1340132012d022308013002]⟩,⟨2,0x1189f50cba81cd8b2f4e,0x1001010110021,[.raw 2 0x1f775fd 21 0x5390537052d052c142208190218140f012d020304]⟩,⟨2,0x1396f0b02cef7f7774aa,0x1001011020011,[.raw 2 0x1f75ff5 19 0x1350205390537052d052c142208200218140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11265.length) := [(0x170a57ec1a7f6f9551d2,0,40),(0x1dfe6c60aa652c3ebc8,12,39),(0x804c982398440ba805b4,14,34),(0x269c343768edc4c6185a,14,44),(0x3120f94266b9041f2956,14,45),(0x14aa35b147df6b706e20,14,50),(0x280939b8e71fbc2767f8,14,55),(0x6428324afb512ecf87a6,15,57),(0x1ea805ee7b75441fbcc,16,24),(0x9edea2defe0f0552a50,16,49),(0x3445edd4b0f072362d6,16,57),(0x2071e1d58aac4f8bb8,17,39),(0x3a2f6ffa1624d2c140d6,17,44),(0x45109a8b110557e4e9ac,17,45),(0x211b47314cc98ecc6c4,17,48),(0x6f04bf7decf2362e0074,17,55),(0x6ef7ed5f842a56734c,18,18),(0x15a972926999122a622c,18,25),(0x36e6b3642adaccf10214,18,55),(0x1b4f8b82b6e6b8388fb4,19,35),(0x41dab332d00613aa391c,21,34),(0x287e0e21ccee7cf56a,21,50),(0x5cf35e5917b0dffeac18,21,55),(0x1cbdf698eaeb70ce850,23,29),(0x3662d836ec21fb91eacc,23,34),(0x11d4fb0d1f07c201c5c,23,40),(0x2cd71f5dd2b051564dfc,23,44),(0x45d17a435ea2cd8a3c68,24,24),(0xa2918b8ce9f249a15e74,24,34),(0x1e5ed782ae3e5f560d4,24,42),(0x1974dc9fce883251264,24,44),(0x3b46eaae40b018fa4d2a,24,49),(0x3e0ed47d5d5e358ba440,25,35),(0xa57a4359e417f2bcbf28,26,35),(0x65b79ff62a5763365270,26,44),(0x5c1b2dc518814f52edee,26,45),(0x762bea075bbb21a7dcf0,26,55),(0x3968158ad9dcfc580526,27,45),(0x339fe72158ea64ad2a4,28,36),(0x10a1d5e9ca333a5f81fc,29,36),(0x27b7a8b7bf83c154a940,29,48),(0x57c03c6464211fd9137e,29,53),(0x2c677c6461bbe6757c04,29,54),(0x837722a96d2db7a7f990,30,35),(0x11310dc3e9b484f0d58,31,34),(0x71605c8b298f3e1d71d4,31,44),(0x76ed3d24a5b646a0ca72,31,45),(0x43c1f7ad6c3412c7aff8,31,55),(0x1156bd16eca69d8203e,31,56),(0x34e88ce3dcf88e8233d0,32,34),(0x4a8284c9d1c0c73c5d5a,32,48),(0x54c9c2e02de195d24d10,33,34),(0xe5a9398a4c20d773a540,33,35),(0x1999ce84e995c6c84f28,33,44),(0x7c9331b372f9ceca294a,33,45),(0xf8e19a3bc6a6a226d52,34,38),(0x1163cf7dcfae3b749f4e4,34,46),(0xb96a06ca191bc6f5fc4,35,39),(0x5c60571e582ab61175e,35,41),(0x635373287aa1e2017ec,38,44),(0x9c96dcb2cea0c448863,38,45),(0xba304f54b5d505f1d9b,38,48),(0x569ecf15b9c25edcf3c,38,51),(0x479934700ca34724659,38,56),(0x4bd647bb5ddffdc16d7,39,43),(0xa2afdea4cb487e2ae2d,39,45),(0x251230673f4e3cd3f3e,39,53),(0x4c7a4ee19aa171a0d7,40,42),(0xd6eb6eb08ce968409f,40,43),(0x455c82016a44bd6bd23,40,46),(0x573f09f9997f3c950f8,40,51),(0x11ac29a04bf539b5a20,40,52),(0x20c79f237c151310cc6,42,43),(0x49d67efabf5d2d17924,42,45),(0x3843b064e575f39e1904,44,53),(0x75ebc49ede1fa22b5ab0,46,55),(0x634b25cb5ec96353a720,49,55)]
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
theorem conclusion : AffineWireTree.Solves t11265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11265

namespace W113Vega13.C00.N11266
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11266
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11266.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x41f62afc847c,0x1021010000111,[.raw 2 0x1f77fd5 21 0x134020339013704360132012d012c042202200511]⟩,⟨2,0x51f85ead0804,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,0x5e70234015c0,0x110201000111,[.raw 2 0x35fdfd5 10 0x138012e012d06013202]⟩,⟨2,0x19aa5d4abd7c,0x110201000110,[.raw 2 0x35fdfd7 40 0x12d0202933802ac3702933601963401962c04290128322409b0226e1f0a1d01e61802e8170bc31b]⟩,⟨2,0x195ce23d83e0,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d0205390f370f321430232c142208200e1a08191e014615]⟩,⟨2,0x3353f9154cb4,0x1021010100110,[.raw 2 0x1f777d7 21 0xf3905371434052d052c1422082002181411013602]⟩,⟨2,0x77775ba2190,0x120101011001,[.raw 2 0x37ddd7d 21 0x136020f3905371434052d052c1422082002181411]⟩,⟨2,0x1276630faf18,0x1001210100110,[.raw 2 0x1f777d7 23 0xf390f38053705340a2e142d1422021f08181413013602]⟩,⟨2,0x77775ba2190,0x1001011010021,[.raw 2 0x1f75dfd 10 0x13502012d0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11266.length) := [(0xa8386939d600,2,15),(0x318eb18f2c960,2,44),(0x45add9c3bf83e,2,55),(0x2e310e1719968,14,34),(0xbd4530860762,14,44),(0x15e47320a21ce,14,45),(0x10d1cb50cc9c2,14,57),(0x3df942325fc8,15,24),(0x27ff7dfe90d0,15,35),(0x9e567d348e5c,15,46),(0x7172902cd14c,15,52),(0xb97325145f8,16,35),(0x1bcd77ed5ee4,17,44),(0x28c1ed0fde58,17,49),(0xb3975759e8de,17,55),(0x40181d638efc,17,57),(0xe9b859683c0,18,44),(0x75949024b004,18,49),(0x15b26d1eebc0,19,35),(0x832b60be6ff4,21,45),(0x2ce3ed07bd10,21,49),(0x57c35e702370,21,55),(0x8105a2228958,21,57),(0x2569bdc28674,22,49),(0x108945cf658c0,23,35),(0x4f6a4df772e8,23,44),(0x2b65b3b4278,23,55),(0x3e51a20f8da4,23,57),(0x86f7164d739c,24,24),(0xaf8d8677b60,24,32),(0xe21c860ac62c,24,34),(0x73518a33d3f4,24,44),(0x12c12273882a2,24,45),(0x20d893bd6938,24,50),(0x274f2e91de86,24,57),(0xdba5f2686284,25,54),(0x25554ca2a7d0,25,56),(0x4e5a76846cb8,26,32),(0x181fb2ec909d0,26,35),(0x13e7dfbe37d72,26,44),(0x1369cdb9a8742,26,45),(0x65fffd170206,26,55),(0x47f7f984228e,26,57),(0xab7859ba0810,27,34),(0x429c6da110c0,27,44),(0x36757b69ee8,27,45),(0xbedcbf921bb0,27,54),(0x11fd3fb3c1b4,27,55),(0xd35d070068f0,27,57),(0x1c69e134eb78,28,34),(0x121f8874dac40,30,35),(0x9aef257def74,31,45),(0xcd012901e490,31,54),(0x381a81e785f0,32,32),(0x98c34f5f31f0,32,34),(0xb7926ff98940,32,36),(0xd09439d707c8,33,35),(0x19962b4db9d0c,33,45),(0x9e567d348e5c,33,49),(0x68928a0462a0,33,55),(0x12d7f259c798,34,42),(0x283aa12c5b88,34,52),(0x36625fdcb98,38,45),(0xe2a7cf23f28,39,45),(0xe21403c854c,40,54),(0x456a82497bb8,44,52),(0x3e3ceeebbc84,46,54),(0x1b47c3afd5fb3,46,55),(0x14772977bef4c,50,52),(0x161b67638066e,51,54),(0x1c05986af57c,51,55),(0xa4f05e5d3d35,52,55),(0x5bbee54d3f1e,52,57),(0x795ad8019904,53,55),(0x97066af2c76,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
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
theorem conclusion : AffineWireTree.Solves t11266 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11266

namespace W113Vega13.C00.N11269
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11269.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x26053,0x110201000110,[.raw 2 0x35fdfd7 29 0x12d0232391938019630642c012a022902280a1d0a1a50180a1301c817]⟩,⟨2,0x342f9,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201350222020306]⟩,⟨2,0x21c54,0x1001012010011,[.raw 2 0x1f77df5 8 0x135020137020b04]⟩,⟨2,4707,0x110102101100,[.raw 2 0x35df75f 8 0x137020b04013502]⟩,⟨2,48934,0x1020010000111,[.raw 2 0x1ff7fd5 14 0x1390201360132012d022302090a]⟩,⟨2,0x38132,0x1010010000112,[.raw 2 0x1df7fd7 8 0x139020130020904]⟩,⟨2,90733,0x1021010100110,[.raw 2 0x1f777d7 12 0x1340132012d022308013602]⟩,⟨2,38215,0x10101200110,[.raw 2 0x3dddfd7 21 0x5391437142d1422021d061902180a011911012f02]⟩,⟨2,63565,0x10102101100,[.raw 2 0x3ddf75f 8 0x137020135020b04]⟩,⟨2,16357,0x1001011010021,[.raw 2 0x1f75dfd 10 0x13502012d0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11269.length) := [(697,0,0),(2011,0,1),(1717,0,2),(1432,0,3),(1670,0,4),(1516,0,5),(1591,0,6),(1429,0,7),(1479,0,8),(1834,0,9),(1254,0,10),(1591,0,11),(1947,0,12),(553,1,1),(980,1,2),(1477,1,3),(1045,1,4),(2001,1,5),(1628,1,6),(2086,1,7),(2092,1,8),(1219,1,9),(1717,1,10),(1590,1,11),(1060,1,12),(387,2,2),(1103,2,3),(1511,2,4),(1706,2,5),(2038,2,6),(2216,2,7),(1757,2,8),(1369,2,9),(2139,2,10),(1597,2,11),(1238,2,12),(454,3,3),(1758,3,4),(1480,3,5),(2031,3,6),(1951,3,7),(1477,3,8),(1662,3,9),(1898,3,10),(1586,3,11),(1647,3,12),(0x4ac265,3,35),(18800,3,40),(0x5f1c6,3,54),(846,4,4),(1527,4,5),(1635,4,6),(1783,4,7),(1550,4,8),(1316,4,9),(2244,4,10),(1602,4,11),(1259,4,12),(813,5,5),(1539,5,6),(1421,5,7),(1560,5,8),(1811,5,9),(1171,5,10),(1594,5,11),(1854,5,12),(653,6,6),(1326,6,7),(1522,6,8),(1529,6,9),(1543,6,10),(1584,6,11),(1520,6,12),(0x1d8d7f,6,45),(532,7,7),(1358,7,8),(1849,7,9),(1167,7,10),(1589,7,11),(1976,7,12),(767,8,8),(1834,8,9),(1084,8,10),(1597,8,11),(1903,8,12),(662,9,9),(1820,9,10),(1581,9,11),(1221,9,12),(837,10,10),(1604,10,11),(1935,10,12),(808,11,11),(1581,11,12),(0x30dc1,11,15),(19426,11,38),(6568,11,44),(571,12,12),(0x126c65,12,56),(0x2ab1f,13,45),(61026,14,34),(0x879ca,14,50),(0x2be66,15,45),(0x5a90a,15,56),(0xead9f,17,35),(0x3c3ee,17,44),(92517,17,45),(0x83704,17,49),(0x1536c1,17,50),(41571,18,49),(8763,18,50),(0x20255,19,47),(87199,19,49),(0x1e243,20,47),(0x30569,20,56),(0xa5312,21,45),(0x33ba5,22,45),(99,23,45),(0x389a0,24,35),(0x57568,24,44),(0x3045f,24,54),(0xfa711,24,57),(0x38904,25,44),(51331,25,57),(0x197b3,26,35),(0x1cb07,26,44),(0x2f4e2,26,49),(0x1c938,26,57),(0x2ef49,28,45),(55851,28,56),(0x23fb2,29,47),(11812,29,51),(0x47158,29,56),(35932,30,44),(0xa3039,33,45),(50563,34,38),(1200,34,39),(0xc9e8f,34,46),(0x31ca9f,34,47),(0x4bc26f,34,55),(0x14741f,34,56),(0x25a0fd,35,35),(0x36fb0,35,44),(0x2c9fc7,35,53),(0x114c60,35,56),(28752,38,45),(71971,38,48),(74548,38,50),(4282,38,53),(68443,38,56),(10889,39,44),(36534,39,45),(46839,40,48),(15618,40,51),(88217,40,53),(13668,41,47),(9408,41,56),(0x15edd1,44,46),(0x7658b,44,48),(0xf1f73,44,51),(98043,44,56),(0x714bd,47,57),(0xf6096,49,49),(0x369ec,49,57),(0x3ff2f,50,55),(21683,52,56),(0xa4a5f,53,57),(0x58eeb,54,54),(0x413ed,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(592,![3,0,-38,-40,-15,11,18,25,12,2,-5,0,0]),(851,![17,-40,-8,20,-10,9,-6,15,13,-26,33,0,-34]),(604,![3,25,-29,-40,-26,16,10,13,17,11,-35,0,11])]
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
theorem conclusion : AffineWireTree.Solves t11269 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11269

namespace W113Vega13.C00.N11270
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11270.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,53412,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x55f97,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201350222020306]⟩,⟨2,66920,0x110102101100,[.raw 2 0x35df75f 8 0x137020b04013502]⟩,⟨2,0x24942,0x1001012010011,[.raw 2 0x1f77df5 8 0x135020137020b04]⟩,⟨2,4179,0x1001210111001,[.raw 2 0x1f7757d 19 0x5310530052c0a22021d041804170f0f012d02]⟩,⟨2,0x2fdae,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013902]⟩,⟨2,82190,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13102013902]⟩,⟨2,95306,0x1021010100110,[.raw 2 0x1f777d7 12 0x1340132012d022308013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11270.length) := [(1604,0,0),(2025,0,1),(1444,0,2),(2194,0,3),(2407,0,4),(1894,0,5),(2409,0,6),(1655,0,7),(1858,0,8),(2415,0,9),(2349,0,10),(3270,0,11),(1470,0,12),(1575,1,1),(2879,1,2),(2293,1,3),(3276,1,4),(1303,1,5),(2320,1,6),(726,1,7),(1149,1,8),(3156,1,9),(1364,1,10),(2555,1,11),(2829,1,12),(779,2,2),(506,2,3),(1563,2,4),(2552,2,5),(2779,2,6),(3003,2,7),(2562,2,8),(2271,2,9),(1181,2,10),(1207,2,11),(3024,2,12),(10023,2,44),(0x25a1c2,2,45),(0x34ba3c,2,49),(244,3,3),(819,3,4),(3082,3,5),(2645,3,6),(3609,3,7),(3188,3,8),(1989,3,9),(1615,3,10),(1975,3,11),(2198,3,12),(0x502506,3,35),(0x91d39,3,54),(58483,3,57),(1518,4,4),(1407,4,5),(3258,4,6),(1408,4,7),(1279,4,8),(3158,4,9),(1244,4,10),(2430,4,11),(2859,4,12),(91987,4,44),(0x8ac6e,4,49),(0x26289,4,56),(1372,5,5),(1297,5,6),(2813,5,7),(2868,5,8),(1319,5,9),(2835,5,10),(1857,5,11),(1632,5,12),(1149,6,6),(1036,6,7),(1205,6,8),(2578,6,9),(2296,6,10),(2498,6,11),(2231,6,12),(1475,7,7),(2987,7,8),(776,7,9),(3414,7,10),(1385,7,11),(1347,7,12),(0x18e159,7,44),(1482,8,8),(1209,8,9),(2959,8,10),(1791,8,11),(1576,8,12),(1632,9,9),(1366,9,10),(3004,9,11),(2645,9,12),(1323,10,10),(1721,10,11),(1643,10,12),(0xf75cf,10,56),(1922,11,11),(1799,11,12),(0x1f27d,11,17),(0x1505a8,11,57),(1449,12,12),(0x88ca7,12,56),(0x3c7f0,14,34),(0x59018,14,44),(0x649c8,14,45),(0x64119,14,50),(0x632c4,15,49),(0x4140a,15,56),(0x354da,16,49),(0xd9624,17,35),(0x2ddcd,17,45),(0x4f846,17,49),(0x15dff2,17,50),(0x24918,18,45),(0x2fa01,18,57),(0x5c8fd,19,49),(94444,19,56),(9989,20,49),(47719,20,56),(0x22245,23,44),(40331,23,45),(494,24,35),(0x3694a,24,49),(0x45f47,24,54),(0x2e358,24,56),(0x5724a,25,49),(0x5386e,26,35),(0x386e9,26,44),(0x2b5c1,26,49),(0x7cc51,28,45),(28226,29,46),(10768,29,51),(46411,31,44),(0x880b3,31,45),(40623,32,56),(39492,33,45),(69954,34,38),(0x814cb,34,46),(0x1c8b8d,34,47),(0x3f8bfb,34,55),(0x1b722b,34,56),(0x1bc804,35,35),(707,35,39),(0x1f8a1d,35,53),(0x8cf2c,35,56),(0x11c167,35,57),(0x1d479,36,38),(23691,38,53),(60175,38,56),(26090,40,46),(50740,40,48),(76104,40,53),(19541,41,56),(0xf2bf2,44,46),(0x454ee,44,47),(0x563ee,44,51),(895,44,53),(0x386a5,45,54),(0xb412c,45,55),(73868,48,54),(0xc6bdc,50,55),(0x3ebc9,54,54),(79984,54,55),(0x5eb9a,55,57),(0x427cb,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(36419,![1,0,-4,-4,-1,1,2,2,1,0,-1,-1,0]),(81,![5,1,-36,-40,-14,10,18,20,11,-3,-5,-7,4]),(765,![23,-40,-14,19,-9,8,-7,15,11,-27,39,6,-34]),(534,![21,8,-17,5,-3,1,-2,-13,0,17,-11,40,-10]),(1150,![8,-25,23,40,16,-10,-16,-17,-10,-13,31,4,-17]),(30,![21,17,-7,-13,40,-31,26,-37,-35,25,-7,19,6])]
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
theorem conclusion : AffineWireTree.Solves t11270 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11270

namespace W113Vega13.C00.N11272
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11272.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1176aecb5742ce3d78be8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13902012e020904]⟩,⟨2,0xb394c08db4080e37a53fa,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0x4f3b211d6b1aefeb2ae98,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x30c8ff685a7735e44af90,0x110101000120,[.raw 2 0x35ddfdf 17 0x12d02013901350133012f02220201020d]⟩,⟨2,0x2e237d4f41eae1e660a0a,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013902]⟩,⟨2,0xddfd1d5730262a377be0,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020139020b04]⟩,⟨2,0x1c2cec615148cebd37a7a,0x1021010000111,[.raw 2 0x1f77fd5 12 0x1340201360132012d022308]⟩,⟨2,0xfb9f4154c1fa4563620c,0x1001010111021,[.raw 2 0x1f7757d 17 0x13901350133012f02220201020d012d02]⟩,⟨2,0x2e594bd2d3db815469034,0x1001210111001,[.raw 2 0x1f7757d 19 0x5310530052c0a22021d041804170f0f012d02]⟩,⟨2,0x6b5110746e13a684729a,0x120101011001,[.raw 2 0x37ddd7d 12 0x1360201340132012d022308]⟩,⟨2,0x1fa8be60b8c9501355d58,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020139020904]⟩,⟨2,0x20a48243b8b6b87c1a732,0x1001010110021,[.raw 2 0x1f775fd 10 0x135022204012d020304]⟩,⟨2,0x22e3c9a1f5798760f9466,0x1001010210011,[.raw 2 0x1f77df5 10 0x1350222040137020b04]⟩,⟨2,0xe9df6ab4a30c88e9840c,0x10102101100,[.raw 2 0x3ddf75f 8 0x137020135020b04]⟩,⟨2,0x477f52cefe4927ec42b0,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13402013802]⟩,⟨2,0x12abde5d4de4bce6297a,0x1001012010011,[.raw 2 0x1f77df5 8 0x135020137020b04]⟩,⟨2,0x5fd1feed613d76605c92,0x1011010200110,[.raw 2 0x1d77fd7 12 0x1340132012d022308013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11272.length) := [(0x42832546927ed2bf1230c,11,17),(0x26a02a56f5eb25dd00db34,13,35),(0xb342a588a3ce5929b0b1c,13,44),(0xb3598a6a4a2b99f8e086c,13,56),(0x262f1400ce89aa22329b8,14,25),(0x1a82ebdfd1ad15d61792a,14,44),(0xb0faabb04ad43c1ddeb40,14,47),(0x6a60e73157214b5730e4,14,49),(0x2988e8e562525304e446c,15,48),(0x31bc7aef8310def1b6a5a,16,57),(0x71c03fd615624e346c416,17,45),(0xa21a98839b506710d7640,18,47),(0xb5a57252f321c0a4acb8a,18,53),(0x9314ef620b178875c926,21,47),(0x50ee177f080f8461008ac,22,47),(0x3773ac3b2adc6466b2e4e,22,49),(0x132e08013ec098f0d942c,24,24),(0x167820f88f4fbad58ec80,24,29),(0x1a6bd3e732ac7c5d8da99c,24,34),(0x73b2a87d885d8883e836,24,40),(0x142a0a4fc2eb2f99680a4,24,42),(0x7a6c73237c5ce1d4f7d0c,24,48),(0x12928fe23a22be19e018a2,24,50),(0x4c3e6b189d973150a0df6,24,57),(0x27cb1a43e6c649cf3ce8,25,25),(0x526647a619c42c096fcc,25,29),(0xdb4cb38458dfd178924b8,25,35),(0x957e883879e0bc16eb166,25,44),(0x37ecee0262973f0f0ca8c,25,51),(0x1207353b1ffec669ef50b0,26,34),(0x83a201419cf51d45868,26,35),(0x131b265938efe9c9f66088,26,44),(0x966721e1632067aee599e,26,56),(0x3054187c26ebbadb4c,27,42),(0x5058ccf184e84cdf47f8,27,48),(0x28492207fc16b0e7e024,27,55),(0x8484880b93bb9b281c4,29,38),(0x960faf2fe84cac4f352,29,40),(0x7df970463d0f8624690a,29,41),(0x1c71f8002e030d196d50,29,42),(0xa296d76ece1afb9f39f54,29,53),(0x31bc7aef8310def1b6a5a,29,57),(0x2fa58b47b1e7981ef92e8,30,48),(0xb8d4f489e30b6ae636b4,31,34),(0x6fdb0f72324d2774654a4,31,44),(0x19c1ed9d331827bba4b16,31,55),(0x2e6b5d941a84587f24430,32,34),(0xf5869d8696f956573cb70,32,48),(0x17dd1fd22ca5fdce4e0c70,33,34),(0xb1405edeb58fe1c9798cc,33,44),(0xeaf3cc40258fdbe614588,33,45),(0x142fae9a02e99cabeb0da,34,38),(0x10dfb9a4e7efb2d06b66c,34,42),(0x50ce03ec926617ca3f3b0,35,39),(0x4871e95d00cc410abc66,35,40),(0x3d2e2d63d9a4095c9eaea,35,41),(0x32755de2c49d9076463e2,38,44),(0x4eacf50c28c4dafc9a26,38,45),(0x67063e990acfe2d0c5ee,38,48),(0x2b9c0391444d56c448d3d,39,45),(0x8d7be51c44573282fc7a,39,51),(0x206b95a5a9989d3b2ef9,39,57),(0xd3650732c5505e47f1a8,40,46),(0x4075aabb8ff74c63c89d,40,51),(0xabaa7f1e213b8dcba9b6,40,54),(0x6181076090df1ac85143,40,55),(0x16fe2328a13145e729620,41,54),(0x1a205387167202d67a83e,42,46),(0x63283555488317852052,42,52),(0x21082403414906f207e341,44,46),(0x124a8ac1c1f95a0550a5fa,50,55),(0xf3deffebd41cee97fda4e,50,57),(0x290d5b0af2b9ebd32cc47,51,55)]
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
theorem conclusion : AffineWireTree.Solves t11272 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11272

namespace W113Vega13.C00.N11277
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11277
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11277.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x16b7489ebd86ee995f088,0x111021000011,[.raw 2 0x357dff5 19 0x13902053d053805310a240220021906180f0f]⟩,⟨2,0x6d57a6495931edd401ac,0x1021010000111,[.raw 2 0x1f77fd5 12 0x1340201360132012d022308]⟩,⟨2,0x65e7951315bd8865f54e,0x1000120111100,[.raw 2 0x1fdf55f 19 0x53d053805310a240220021906180f0f013902]⟩,⟨2,0x33c3e9b17d4b1de0b316,0x1011010200110,[.raw 2 0x1d77fd7 12 0x1340132012d022308013002]⟩,⟨2,0x1fdb21bde0d7de961290,0x110101000120,[.raw 2 0x35ddfdf 23 0x12d020a3c0f3805330a320a2c1422041d0a1a06192813]⟩,⟨2,0x10e02ba9c23e12d0bdc1e,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0xa01861c0be6d09895692,0x110102101100,[.raw 2 0x35df75f 10 0x137012f012d06013502]⟩,⟨2,0x1a860cd707a46d44b572,0x1001210111001,[.raw 2 0x1f7757d 25 0x53d0531052f052c0a241422041d0618081702121e15012d02]⟩,⟨2,0x7b1ff3a29445537fe438,0x120101011001,[.raw 2 0x37ddd7d 12 0x1360201340132012d022308]⟩,⟨2,0x2f8530fcb40d4740f732,0x10010001121,[.raw 2 0x3df7f5d 25 0x13d02053805350532052f142d052c1422021d041904110f15]⟩,⟨2,0x13c1f1ef031af54619c2,0x10012000111,[.raw 2 0x3df7fd5 23 0x13b0205390a380a32052d052c0a23021d021206111913]⟩,⟨2,0xa1d30ab92e5d6f5f673c,0x10010002111,[.raw 2 0x3df7fd5 23 0x13d0205390a380a32052d052c0a23021d021206111913]⟩,⟨2,0x593231cc98237bfbd342,0x1001012010011,[.raw 2 0x1f77df5 10 0x135020137012f012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11277.length) := [(0x473349c6d22c310a02c0,13,18),(0xeab71a0f3dab9aa6e1be,13,49),(0x10077ceaea13160ce15c0,13,53),(0x124ef234c62ba2ccbe300,13,56),(0x22b4ec1ef95a1456f7986,14,44),(0x4c5e777ab7d099d1cd38,14,45),(0x827b7e4ed0ef81b1cac6,14,57),(0x94dfbacfc646da3316c,15,32),(0x28e7107df88e2f93511c,15,34),(0xf2144676e65e7f3d14a8,15,49),(0x12d9002479367b7a5e820,15,54),(0x12a76d2892d0b653c6c7a,15,58),(0x1f530367cb002a615d14,16,35),(0x10dfff399de8b0b08f03c,16,52),(0xfa3ce56e0637f79e0a0,16,55),(0x23530305c34c89402349e,17,45),(0x8c0f348b25973b1e1c0e,17,56),(0x161afcd27380b1a3c426,18,38),(0x29c0ccd50af3265a509d2,18,57),(0x10531e04ebf19578a7dac,20,24),(0x17d9016e43de3fe73bdc2,20,61),(0x13e2b212aa5221f6766e,21,50),(0x106cbbaf7f103a42e5a62,22,56),(0x2d32a443e6111b069b68,23,29),(0x1edc800be04842f19b92c,23,34),(0x146b53caae4c7725f86f8,24,24),(0x573ed2a5f46d257de3f4,24,29),(0x2fb2ce97636ea38a7e20,24,40),(0x1b53e792f50fa7c1922,24,41),(0x5aa8a736be8461d823c,24,42),(0xac81c7a91a80a6451286,24,52),(0x51fae1cb042bcf30fea,24,55),(0xcfe32dbd774976dfede,25,40),(0x4843f463bc41ae379ba6,25,44),(0x14473d2adb6fc6fed065a,25,52),(0x19425bcfa63e55652b3c4,26,34),(0xd563db6f90fd79052ba2,26,49),(0x18ce19da4e879bd3330ca,27,45),(0x8eadc024797fbf02a5d8,28,56),(0x1ee6ffd23533e30ccc80,29,32),(0x5554752a9735c87bd7c8,29,33),(0x1d020550ee251cd2d67a,29,38),(0x14d807ce176e53f566efe,29,53),(0x8e83ac50cd084ae9a460,29,54),(0x3730d89f04880a376e8c2,29,56),(0x2475880b0ee6e9100616e,29,59),(0x16d75656c2c01374447a0,30,35),(0x8d97215bea8b76e56116,30,61),(0x1d9eb59883243e4534fdc,31,35),(0x1e5303114ae967e000d78,31,44),(0x212f78b52b123be3fd22a,31,45),(0x2f11feccad723253952ac,32,34),(0x11fca47b52430c4130230,32,56),(0x230a31a1851597bd571ee,32,61),(0x6a91face4f84752f3dffc,33,34),(0x601104b69ce881942b62,33,49),(0x201a114a0627ea26ef618,33,61),(0x51dfe7cd0dc87d71999c,34,42),(0x8be3c55deb88b15fec78,35,39),(0x107cbda541340cda4a64,36,40),(0x53ea0b6d4b76d69aa430,38,45),(0x2cf0854d6824c31db2e,38,48),(0x5039514e1aef0660c050,38,56),(0x56116cfedb6de58daf89,38,61),(0x9698fdf98bb824e5936,39,45),(0x1372f4123e4e8223dc0f,40,45),(0x312e5f76e80ac568371d,40,48),(0x17ed48f3bdf773b179c4,40,59),(0xc1e076a97971e85ad8e,40,61),(0x20422b8f47900816ada8,41,49),(0x9c7432a57d7df634f87,41,52),(0xe1566ad99efd5a4c68,41,54),(0x1f9f49f93c9cb31e9563,41,55),(0x21349c8541177d23d5d2,41,59),(0xf1b322512ee79c95779,42,57),(0x1d47701852dd58c028457,44,53),(0x3d4e373cf4bc898a333,50,55),(0x4bcf87ab3b4783b0021ac,57,57)]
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
theorem conclusion : AffineWireTree.Solves t11277 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11277

namespace W113Vega13.C00.N11279
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11279
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11279.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xafa065d9d56851c444,0x11021000011,[.raw 2 0x3d7dff5 23 0x13e02053c053805310530052f0a2d02190618020f0f13]⟩,⟨2,0x2318a80aa3fb1d053fc,0x11012000011,[.raw 2 0x3d77ff5 19 0x13e02053b0a3805310a240220021a0611140f]⟩,⟨2,0x3a8f96a90aa427193e,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x1c1a40ccd3f9b31bae8,0x110101000120,[.raw 2 0x35ddfdf 23 0x12d020a3c0f3805330a320a2c1422041d0a1a06192813]⟩,⟨2,0x1d7192808f2917e878,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x284f586253de6a0b58,0x1120010000111,[.raw 2 0x17f7fd5 21 0x13102053e05380537052c0a230220041d04180a11]⟩,⟨2,0x123b21dea16e3a4da20,0x210010001111,[.raw 2 0x3df7f55 6 0x13c02013d02]⟩,⟨2,0x5bd36a89e11532365a,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13402013802]⟩,⟨2,0x609685bcc6baa79152,0x1110020000111,[.raw 2 0x15fffd5 21 0x131020f3e053c0a380530052d0a23021d08180a11]⟩,⟨2,0x9654190800b2be992a,0x120101011001,[.raw 2 0x37ddd7d 12 0x1360201340132012d022308]⟩,⟨2,0x91776c523b7b669fb2,0x1110021000011,[.raw 2 0x15fdff5 23 0x13e0138013106053e053c0530052d0a23021d08180a0f]⟩,⟨2,0xbd5550f21e69172cd4,0x1100120111100,[.raw 2 0x17df55f 23 0x53c053805310530052f0a2d02190618020f0f13013e02]⟩,⟨2,0x1c3053e1781b4b14d6,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0203040135022204]⟩,⟨2,0x3ccdd3dd9d629c8270,0x110201001011,[.raw 2 0x35fdf75 21 0x130012d012c060a3d0a3b05310a22021d08180f0d]⟩,⟨2,0x8b957acda220a30058,0x1021010100110,[.raw 2 0x1f777d7 12 0x1340132012d022308013602]⟩,⟨2,0x14bc8ffbfc9c3aa50ca,0x110101201100,[.raw 2 0x35ddf5f 12 0x137012f012d060135022204]⟩,⟨2,0x9df7afa01865b0c1f2,0x1101012010011,[.raw 2 0x1777df5 10 0x13d013c013506013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11279.length) := [(0x8fe0950fc4368b8f48,13,18),(0xa81c84006d37cbc1fc,13,58),(0xb5c683c343f2beefc,14,24),(0x2294fb9aa9122cf408,14,44),(0x8a89dc4a6b2351434c,15,29),(0xfdeda309ca43f6adc8,15,34),(0x3e565095abbfd4eaed8,15,54),(0x20833a5a9d2e1686820,15,58),(0x22d5f5d1198e1acbb3e,16,52),(0x1105ea713a1dd9bf18c,17,29),(0x3545c6cc1ba7dc79c54,17,44),(0xf3cd1cb1a4487636f4,17,45),(0x30476e4725271954b7c,17,56),(0x7ac6dbba01ed6d9284,17,61),(0x6c4124e75011063af4,18,49),(0x4d65f559d8ba7eb2e1c,18,61),(0x35dde22f00e4881f58,19,35),(0x3a9c09b5c0238db0ac,19,49),(0xb53753b2c415d2298c,19,61),(0x381bfe820228ddffb2c,21,45),(0x967a73a8dbdf4ac188,22,24),(0x1b89f5c6a74046cc4a4,22,56),(0x4b6d9705c9e08857c,23,35),(0x2456b058c39f444ef18,23,62),(0x272330eb784d2824e10,24,24),(0x2958d3dc68c4cfdc134,24,29),(0x202506bf9b45eb3b3a,24,38),(0x10ebf356e9e732a072,24,42),(0x1254741e6d42ec42708,24,47),(0x307d4f27e349704f15c,24,52),(0x27e8aeff48afa29b7ae,24,60),(0x2a8332437aa7e23e4e0,25,44),(0x33a817a6f1e5f75dd22,25,52),(0xd1fac2335c0486b5a,25,55),(0x837eb3602e3dd652d20,26,34),(0x5f801f39232c9eeb7b4,26,35),(0x13bcae05d2b1d2319e0,26,49),(0x6d686b0357ff79c480,27,34),(0x40f03a6a84a5baff770,27,45),(0x1cfdb5e363e19ded0f8,27,60),(0x8697eaf7edc1dab866,28,60),(0x311c8128c4fc7114d0,29,31),(0x1677f696434eecfa840,29,33),(0x2a5dd85037afb0e2714,29,46),(0x33da689237889786974,29,48),(0x3644e28371fedb66ecc,29,56),(0x1bbeb6744a4995f6d00,29,60),(0x57089e10cb3cddb1dd4,31,34),(0x358f06a588875d078fe,31,44),(0x27cdd6f2668e862ded0,32,36),(0x2a2a7a1876a954d5074,32,55),(0x4a94cc39c5bb466995e,32,56),(0x4989b978bccc0eadcb8,33,34),(0x2ab9723bf70282bccc4,33,45),(0x2a52a7187aba84fdd5e,33,49),(0xe5e087ee2f7b8871c8,34,38),(0x5bc8ab7476d948521c,34,40),(0xe3d307e4b66f44750e,34,42),(0x49e88474842f12c111,38,44),(0xb3538c29a552b1003f,38,45),(0x4f963e6d5f52f5eec3,38,48),(0x86018a95d813c90def,38,60),(0xeb8c94047948bf43c,40,48),(0x80309b15c1ac64799d,40,59),(0x495c0705dd313a5a78,40,62),(0x76316822cc8f7c5eaf,41,59),(0x3bece4b5f0db34ea47,42,45),(0x68ebfc0b527e9b9e77d,44,46),(0xab42f69fdfa8875b33,44,53),(0x13d21d551bc55a1caf,49,49),(0x5e03fd530bb73e7e0f,52,53),(0x5cf52c83bae5f8df8b8,52,56),(0xe304c4562735735659,55,62),(0x5da90b054a9f158c968,60,60),(0x8ac2d9aaa5ad2526666,62,62)]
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
theorem conclusion : AffineWireTree.Solves t11279 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11279

namespace W113Vega13.C00.N11280
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11280.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x95a83a06188d0dc564b8352,0x111021000011,[.raw 2 0x357dff5 10 0x13902013e013b013206]⟩,⟨2,0x73b95cd843f00bb117f3376,0x110101000120,[.raw 2 0x35ddfdf 23 0x12d020a3c0f3805330a320a2c1422041d0a1a06192813]⟩,⟨2,0x1b3c6ba5b61d5ceb7ffedf4,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0xd77a0b39785b9ce5912ebc,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013e02]⟩,⟨2,0xa38ff12ffd4a1df538c5778,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x588e15b97451a599ef9bbea,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13e013b013206013902]⟩,⟨2,0x23e929b6479c3fd50187884,0x1021010000111,[.raw 2 0x1f77fd5 12 0x1340201360132012d022308]⟩,⟨2,0x279c75e58db0d941816fab4,0x11011200011,[.raw 2 0x3d75ff5 30 0x193b0187396e3705341e33012901aa220a1d2c190a18081601be17013e02]⟩,⟨2,0x2dbb12de4bebcaafa85800,0x2010010001111,[.raw 2 0x3df7f55 6 0x13a02013d02]⟩,⟨2,0x460696e61365d64eb1f28dc,0x111012000011,[.raw 2 0x3577ff5 10 0x13902013e0137013506]⟩,⟨2,0x67a43bdcc232762e8071352,0x210010001111,[.raw 2 0x3df7f55 6 0x13c02013d02]⟩,⟨2,0x868e020533f1d566272de98,0x2100100111100,[.raw 2 0x37df55f 6 0x13e02012b02]⟩,⟨2,0x655ce4448201736f492a5ea,0x120101011001,[.raw 2 0x37ddd7d 12 0x1360201340132012d022308]⟩,⟨2,0x864737e4df75cc65d439bc,0x1021010111001,[.raw 2 0x1f7757d 12 0x13601340132022308012d02]⟩,⟨2,0x6d7cbd4121f9025543dc3e,0x110102101100,[.raw 2 0x35df75f 10 0x13e0139013706013502]⟩,⟨2,0x6ebee687276141bf9e14b54,0x110101201100,[.raw 2 0x35ddf5f 12 0x13e01390137060135022204]⟩,⟨2,0x100b23f919fa12ab7377074,0x1021010100110,[.raw 2 0x1f777d7 12 0x1340132012d022308013602]⟩,⟨2,0x1dc399a4e3b6294e06c9edc,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13402013802]⟩,⟨2,0x364ae617a2a7b2f7646cd5e,0x1001012010011,[.raw 2 0x1f77df5 10 0x13502013e0139013706]⟩,⟨2,0x6fb6d197f38b6b8619987a,0x1101012010011,[.raw 2 0x1777df5 10 0x13e0139013506013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11280.length) := [(0x41111c0fb509ca3534aad50,13,53),(0xdbc113b0e2000fdcf67eac8,13,56),(0x56041c18bcabd878cf3f468,14,44),(0xbfd6a82d9fc2d6a15431d08,14,45),(0x55f9253060e719b8d0e580,14,49),(0x37732551fd36950a89416bc,15,34),(0x1542e5bdb0ae182acf8f6148,15,54),(0x160a6b0049640472b71d040e,15,62),(0x692b9db4afc7929b91eb352,16,62),(0xdb7a8ecddfa928a46c6f5f2,17,45),(0xe6ed8e735180c9cce7aeac,17,61),(0x76cb6f04b460c262a938722,18,57),(0x2096a14e203e680ea74fe9a8,18,61),(0x565cef9b38fcc3e5b4b1338,19,35),(0x3d91b3f1aa6ff62ab0e2760,19,61),(0x282c6955449f2beb36038a6,20,59),(0xdfb8157c3b3171172b1e83a,21,44),(0x33394b36f95e1ca5e073486,21,45),(0xa0cf42cd8d992c795db4334,23,34),(0xe2b377c95069b4ebfda2334,23,35),(0x169fd0807dc3a64dd1f44db4,24,24),(0x1e85166801df1d4a47acb8c,24,27),(0x3f3293f8fc3762be0dff8d8,24,29),(0x3091dced43a98553ba77edc4,24,34),(0xbcbf53c3bc9644f166566c,24,40),(0xe7c95b2f8cf872303fbbe8,24,41),(0x85528d59c6cbf250326522,24,42),(0x28a83f6760a6f439b8a4e790,25,35),(0x25b43376571c751ec6f8c63a,25,44),(0x8af517e084058eb025b6100,25,55),(0x3798f91d59c92aa48448096,26,44),(0xb8f0202144d443fbd20e1da,26,49),(0x150fcbd4b8afdc912accd9ac,27,45),(0x78f6599dfcb81d98b9b2a08,27,57),(0x7855c5002ab4a60cec6de04,29,31),(0x1c5340c6d31b6f6c16aa0080,29,48),(0x135290cf27a8bfa986009f44,29,53),(0x27744da592b07919fd34baae,29,56),(0x639bce669629cf73300d7a2,29,59),(0x3383b82a699796f4316f340,30,55),(0xa12916f58d279c10b4560bc,31,34),(0x811d0ef90f9fd3bda01aa36,31,44),(0x6cbfa88b175b9c611339a56,31,60),(0x4660c212a963887db197bf4,32,32),(0x12a61aef26efca32712a8298,32,36),(0x65f7853d0d53745282a8cea,32,54),(0x530f2d53fc73ec3b0983b984,33,34),(0x155457294ca72b27101f7a1c,33,44),(0x488ecc61703537cd0bf83da,33,45),(0x81a8a589541f276a961e9c,34,38),(0x4d84e57b49db5d61e38c26c,34,42),(0x4f8ee0078ae3b7d82d9de76,35,39),(0x41179ed55028a442399d296,35,41),(0x4c53064fb4b5cd751a936e,36,38),(0x8dcff379ea3f9bf94b922d6,38,44),(0x6f71fcf0d8b0c0e1fd8140e,38,45),(0x55fffb78bbe2e5bd02e2523,38,48),(0x17a3d4c1f96e31920c83bb5,39,60),(0x3d34275b1f51a0a3797313c,40,59),(0xbc662709b495181afca097,40,60),(0x1eeeed17e016dd455dd029e,41,52),(0x19ea12e43fa53d205e36150,41,54),(0xecf26dd814819216c566f1,41,55),(0x47c858d58faa087b315185b,41,59),(0x2cdfd28d891e33f4c7f3ee,41,62),(0x10c5e80c6e22273d7254e98,42,45),(0x154734197646f097fbff1e6a,47,47),(0x3a39c50ed42ca47a72202d1,49,49),(0x16defc75973f71fedd87e8d,49,52),(0xba7b8d99d71b1c034b485e8,55,55),(0x48fcba75f0865d25c489c5e,58,58),(0x190024655461c07e639b77e7,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 115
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
theorem conclusion : AffineWireTree.Solves t11280 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11280

namespace W113Vega13.C00.N11282
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11282.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xc6f47318c664b740,0x11012000011,[.raw 2 0x3d77ff5 19 0x13d02053b0a3805310a240220021a0611140f]⟩,⟨2,0x2e97d7e4519f342e,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0xb82a9e853939b47c,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201350222020306]⟩,⟨2,0x1056a2ceba058076,0x120101011001,[.raw 2 0x37ddd7d 27 0x13602053d053c053405310f2d052c1e230a2206180214020d1417]⟩,⟨2,0x25065f77c2e09872,0x110201001011,[.raw 2 0x35fdf75 21 0x130012d012c060a3c05310a2e0a22021d08180f0d]⟩,⟨2,0x26696ab38c4cd64e,0x1001210111001,[.raw 2 0x1f7757d 19 0x5310530052c0a22021d041804170f0f012d02]⟩,⟨2,0x4254f967a14a2720,0x110101201100,[.raw 2 0x35ddf5f 12 0x137012f012d060135022204]⟩,⟨2,0x10c699cc0270883c,0x10012000111,[.raw 2 0x3df7fd5 23 0x13b02053c0f391e3805330a320a2c1422041d10113713]⟩,⟨2,0x57209a6f628b49bc,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13102013c020304]⟩,⟨2,0x3392850d3ec1ed84,0x1120010000111,[.raw 2 0x17f7fd5 19 0x131020a3c0a33052c0a220620021d02180f0f]⟩,⟨2,0x15ff4eb9fe868430,0x1101120111000,[.raw 2 0x175f57f 10 0x132012f012d06013b02]⟩,⟨2,0x2d7778af00311af4,0x1021010100110,[.raw 2 0x1f777d7 27 0x53d053c053405310f2d052c1e230a2206180214020d1417013602]⟩,⟨2,0x3cf90f49cb15d544,0x1101012010011,[.raw 2 0x1777df5 10 0x135012f012d06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11282.length) := [(0x23b69733d26a69d8,14,24),(0x24690df09723fadc,14,45),(0xd2f6a4364482487e,14,49),(0xa932fcb4c358489a,14,50),(0x157384e752f4e90de,15,54),(0x138563a4fe1614702,15,58),(0x1157a96e0982cbadc,16,35),(0x1e4ba03461eafd10,17,26),(0x9e2483cd6e9f7fec,17,29),(0x81e3b0c236effdbc,17,34),(0x59ba3e3fe5db055c,17,44),(0x1589c52b3328fcd38,17,56),(0xcc346d2edece88c8,18,56),(0xb9209efd2fd0b4e8,21,45),(0x747239d02e0ffe32,22,45),(0xe51aba89482df546,22,49),(0xa0f65f69d7163418,24,24),(0x590e908cce202570,24,27),(0x46cef5df9603d898,24,29),(0x21f07571c3e0c5ec,24,44),(0x1429b7a108f4ed2c2,24,52),(0x74bc8fbfcde0d74e,24,57),(0xc383d3a384376ac,24,61),(0xae0e461f27e33520,25,60),(0x3108a3d4fad68358,26,29),(0x43fe8a9aec5f7075c,26,35),(0x1ae6e8c3aebc30b42,26,44),(0xa8834cb3a3358e4e,26,47),(0x398f26e740366520,26,49),(0x791261082af52214,27,34),(0x10f6be38cd54afbc,27,45),(0x40f3399965623328,29,31),(0x3af02f5bc6e504a4,29,33),(0xa9a6b062906f6ed8,29,46),(0x11a276338d9023a2a,29,48),(0x123c9c2735bd86ee8,29,49),(0x7651586e3fc34c72,30,61),(0xd115717bee0f856c,31,34),(0x808255a4ae4a9d76,31,44),(0xb1c2fded98828ba8,31,61),(0x355e04b267637530,32,33),(0x54c2ab5d2952d96c,32,34),(0x24d8266754fbe530,32,48),(0x145d7457888023b7c,33,34),(0x8a7e940ac98b8884,33,35),(0x65eb0c63c1156da,33,44),(0x1c7b5cb6fe4eab1c4,33,45),(0xc4bcc27e57844684,33,49),(0x7076fa27861654ac,34,38),(0x33058a79b61a9a02,34,42),(0x2078846b90d9b52,36,40),(0x5b68f19454925a88,36,55),(0x15d44323487bcb8c,38,45),(0xca76bc464b91cbe,38,48),(0x127f18b1a7c6153,38,53),(0x1f2f95322c1906b9,39,45),(0xb510c19c2dcfe85,40,48),(0x96ab93192ea33dd,40,49),(0xc35ae25737d8751,40,59),(0x37dbf1c6770c1d89,40,61),(0xbad3580dfb69d47,41,49),(0x852f3f2f42fee9f,41,59),(0xbd11fc26b82e482,41,61),(0xd3996bfc2588b45,42,49),(0x2c766cef9506c2223,44,46),(0x113bde5ecefe8ada7,44,48),(0x2b6ff2711312431a6,44,53),(0xc3e63fec13557c49,44,56),(0x965d267efea464d7,48,60),(0xfd3cb4f93baad59c,50,52),(0x1c002b2f0481b56e3,50,55),(0x106172c5d466a7ccb,52,53),(0x2cba9f830b60d140f,52,56),(0x15885c9a6535762e9,53,60),(0x864ec96898a69722,54,56),(0xea5788bb872b93fb,55,56),(0x2380aecc450f2995,56,58),(0x1a9dc4df08bc5331,59,61),(0x22dc7a4b1fd92d31c,61,61)]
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
theorem conclusion : AffineWireTree.Solves t11282 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11282

namespace W113Vega13.C00.N11283
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11283.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xb8ee91c25384e17125e,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013d02]⟩,⟨2,0x14304df9e38e36a2e020,0x111021000011,[.raw 2 0x357dff5 10 0x13902013d013b013206]⟩,⟨2,0x10e3d8e5fff4c36b2b30,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013d02]⟩,⟨2,0x26618237fbf64f8b49fc,0x11011200011,[.raw 2 0x3d75ff5 30 0x53c1e3b01873969371e33012901aa220a1d2a190a180a1601be17013d02]⟩,⟨2,0x7120b864613bf6668d6a,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x598cf1b7f02958e2c960,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x417acde5336ada3a73a6,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201350222020306]⟩,⟨2,0x5abc3b2e491a99b60ac6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13d013b013206013902]⟩,⟨2,0x1380e0105eeae8de12d0,0x1021010111001,[.raw 2 0x1f7757d 31 0xa3c0a3b78364b34552c022801be2378221020101930180e0d01aa19012d02]⟩,⟨2,0x705502833733ac97fb0,0x1001210111001,[.raw 2 0x1f7757d 19 0x5310530052c0a22021d041804170f0f012d02]⟩,⟨2,0x615e4b02dd103ab278fe,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,0x1c4cce2529d5f9cd7b2,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13d02013902]⟩,⟨2,0x2c681d714e2ab3671610,0x1100100112100,[.raw 2 0x17df5df 6 0x13d02013302]⟩,⟨2,0x826f52c14aecfcd5f310,0x111012000011,[.raw 2 0x3577ff5 10 0x13902013d0137013506]⟩,⟨2,0x5ec3a20c3aa0f1dedcb0,0x1001010110021,[.raw 2 0x1f775fd 10 0x135022204012d020304]⟩,⟨2,0x614643d9b7fbb476a8a4,0x120101011001,[.raw 2 0x37ddd7d 30 0x136020a3c053b05391e3405314b2d282c0129018c2314221e18020d4b19]⟩,⟨2,0x33d928277e7c4b6a01e2,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0203040135022204]⟩,⟨2,0x250231ba60f57478176a,0x110201001011,[.raw 2 0x35fdf75 21 0x130012d012c060a3c05310a2e0a22021d08180f0d]⟩,⟨2,0x6c389330776d2f60e7a4,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13102013c020304]⟩,⟨2,0x4209e99f50160994b09e,0x1120010000111,[.raw 2 0x17f7fd5 19 0x131020a3c0a33052c0a220620021d02180f0f]⟩,⟨2,0x3b31484573a7cb193eea,0x110101201100,[.raw 2 0x35ddf5f 12 0x13d01390137060135022204]⟩,⟨2,0x2d7be1b3edb275b1b62,0x1021010100110,[.raw 2 0x1f777d7 30 0xa3c053b05391e3405314b2d282c0129018c2314221e18020d4b19013602]⟩,⟨2,0xe4573d5ee79f123d9a2,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c020a3c05310a2e0a220620021d02180f0f]⟩,⟨2,0x23d2c3a153494077c350,0x1101012010011,[.raw 2 0x1777df5 10 0x13d0139013506013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11283.length) := [(0x3265ac7b6610ddec331c,13,18),(0x403c6e61c90bdcd633f2,13,53),(0x781cd3669b57a4985cf4,13,58),(0x6feea47fb1b433c5cdfa,13,61),(0xf6826f53041330fdba5a,14,44),(0xd9e042ecacbf4ff402e,14,49),(0x277817db7a78b021a47c,15,29),(0x8d5866e4854568f6aa90,15,34),(0xf9aafa009a20f0e27eda,15,54),(0x2eab1567ae8bbc190576,15,58),(0x2aba3a534bcef218c9bc,16,52),(0x12b63da5b807fd9b54e8e,17,45),(0x1d840782020e6db5556a,17,56),(0xa5064b486bd658064990,18,47),(0x53ce0bec926e03ed0b16,20,59),(0x1d5dec3fa15bbf404120,21,44),(0x55b140afae4b982aeb1a,22,45),(0x1330624e1df0d3c32a78,22,49),(0x9ca505dc7a75b1f1a70,23,29),(0x171439c897d5f4d35ed68,24,24),(0x2a7d2af5a0bdae4bfe90,24,28),(0x85ad303cc8eed73d10d8,24,29),(0x1426e53619bf5ef80f8a,24,40),(0x16cabffb94807d94e342,24,42),(0x5f21b7c66022fbff9ec,25,29),(0x1bdd00481bc0878933a44,25,44),(0x26b32754203f9f8b7111c,25,60),(0x229fbf8f1643afe5ca10c,26,34),(0x355f50d0ff46066468004,26,35),(0x109ef264c24c61da25250,26,44),(0x4ace7d93e26ea038c036,26,49),(0x15f28f08fc0b0865d2892,27,45),(0xe9cf308f3084eb984094,27,57),(0x494ee62aa8061bc9cd78,28,36),(0x1c1d905a89d2b2979f68,29,31),(0x2ba3c536f67d3663eba4,29,33),(0x55c18af2f7983dc10b8,29,41),(0x2650194bb3bb22156cc10,29,48),(0x783aa0299c609d93ad84,29,53),(0x16ac0ef0a3cb3110c0554,29,61),(0x4c637c646ea831ed0962,30,44),(0x4d3f95c291d060f81144,30,55),(0x353c4ac7c4d101055786c,31,34),(0x1071e700641beb02f5e98,31,44),(0x15e9100ef193569c4c334,32,36),(0x179dab6c2d6077201a80,32,58),(0x518a9d76f338627d58d8,33,34),(0x132b5f7dcf5b6f5313228,33,44),(0x4de7e9b2d905dd5bf1e2,33,45),(0x7272a513c17c9e832c30,34,38),(0x143b4ed0200295dc88ec,34,42),(0xde08c38dc0f2255d0d2,35,39),(0xa03c5c0e2dc602f8a164,35,41),(0x57540b3d11a5f5fef934,38,44),(0x30df59b81463015d5deb,38,45),(0x432598aeea019e182bb4,38,48),(0x2df6de55fa0966aada8,38,59),(0x1b275b12f6350d2c5734,39,45),(0x9e28e10e26117bf3bc9,39,59),(0x4a124bc4403cd75f92c,40,54),(0x31897cfedf98e3b08bb3,40,59),(0x11ec282ad3cd923ce090,40,60),(0x192d6232fedecafa7d36,41,52),(0x2839b2057de59e94de5d,41,54),(0x3a1ca8c4097cca26d2f7,41,59),(0x39ecdfe81c5eb743258,42,45),(0x18d5e4583b88175839b80,49,49),(0x472b5e1320410f4795515,61,61)]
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
theorem conclusion : AffineWireTree.Solves t11283 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11283

namespace W113Vega13.C00.N11285
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11285
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11285.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x487ee05348b9f24422,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e02013b0137013506]⟩,⟨2,0x896b39bfe1e61a44e2,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,0x1a761136b736976ec4,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0xaacb6c451897489fda,0x110101000120,[.raw 2 0x35ddfdf 23 0x12d02053c053b053205300a2c0a220221041a04191413]⟩,⟨2,0x2121518e8a00355ae6,0x1021010000111,[.raw 2 0x1f77fd5 25 0x134020f3c0f380a370f360f32052c142314220420061d2315]⟩,⟨2,0x4d85a4395fdd37438,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13102013b0137013506]⟩,⟨2,0x1a693412a2d6c168b0,0x120101011001,[.raw 2 0x37ddd7d 27 0x13602053c053b0a34142d052c0a2b1e231422021908180a0a1917]⟩,⟨2,0x1c1495d541d5c9e76c,0x1001210111000,[.raw 2 0x1f7757f 8 0x13202012d020004]⟩,⟨2,0xf8817e343425301aa,0x1001210111001,[.raw 2 0x1f7757d 19 0x5310530052c0a22021d041804170f0f012d02]⟩,⟨2,0x5e711f18187d0b7342,0x1021010100110,[.raw 2 0x1f777d7 27 0x53c053b0a34142d052c0a2b1e231422021908180a0a1917013602]⟩,⟨2,0x157da3748ce6f9f536,0x1001010110021,[.raw 2 0x1f775fd 10 0x135022204012d020304]⟩,⟨2,0x2457536984fc9d1ba2,0x1120010000111,[.raw 2 0x17f7fd5 25 0x13102053c053b0f37053605350532052c1423061d04180f15]⟩,⟨2,0x2affeddf3c8f301ca4,0x110102101100,[.raw 2 0x35df75f 10 0x13b0137012e06013502]⟩,⟨2,0x6edaa4f2652441f06,0x1001010210011,[.raw 2 0x1f77df5 12 0x135022204013b0137012e06]⟩,⟨2,0x1e60a95f907b2c9174,0x1001012010011,[.raw 2 0x1f77df5 10 0x13502013b0137012e06]⟩,⟨2,0x11275681154367ae40,0x2110100101100,[.raw 2 0x35df75f 10 0x13b0137013106013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11285.length) := [(0x3a465e9e4bc2da5b74,14,25),(0x15d9333f79ad73e113a,14,44),(0xe33eae64e4666376f0,14,59),(0xab3e47311e6c775f50,14,60),(0x2f2f588883a7c4d24,15,24),(0x15d9a78487d802a686,15,48),(0x1c5609f2b0e5411ab8,15,49),(0xe00c111c8efdf5485c,16,52),(0x495aa432679fbd7d48,16,55),(0x202ba1dc9534e51240,17,29),(0x2f3ea94772bad4a0108,17,34),(0x835491472856d81074,17,44),(0x1686f7ed4f520aafd4c,17,45),(0xb1e7d75b406ccb8af8,17,49),(0x11f965302c1b00352a4,17,59),(0x2537e46fa9299062ca,17,60),(0xa0df5377cbc5674350,18,25),(0x55872667572fbb5f3a,18,44),(0x13e8f5dbb9af163cfee,18,45),(0x284ca5b478d82f6582,21,44),(0xb8af05cf2da3edb68e,21,59),(0xd3f3c22e4f1dffd424,21,60),(0xf8e8d0f271edb886d4,22,34),(0xa3121de3c408daad6c,23,44),(0x91764d95a0845b6a84,24,24),(0x6a8e4fb91ce29a0a44,24,29),(0xa0305a4db8c10bf728,24,49),(0x129e21deecfef290b52,24,52),(0x490c2264ffe29a466,24,54),(0x96ef5d00987f45abd6,24,58),(0x3c88f114afd5e795e0,25,25),(0x3313d59538fb1d98c8,25,43),(0x24f6daa1cfe1cb0522,25,53),(0x392447d894ac4efa2,25,57),(0x1b2813b4f2381463c8,26,32),(0xcba97e0813354a1048,26,34),(0x2a1f37692017e99e18c,26,35),(0xaef0c73b31665f1c04,26,44),(0x579bbe3684ce002946,26,49),(0xe1e35af29c7568644a,26,58),(0x1caeab01b58a2914416,26,59),(0x12c4d01d9621556ecae,26,60),(0x23502d945e5f9ec9b94,27,34),(0x96edfd4b995328f68,27,44),(0x60e1a4baeab2ba74be,27,60),(0x6a07d2779588e403c,28,60),(0x624a8a796cc12b0250,29,33),(0x350d8e216bd8ea3e96,29,51),(0x5f0642c63ed7c23056,30,55),(0xf3a4e5268688df012,30,60),(0x91094121024b11b4cc,31,34),(0xc6a15702f255f43c88,31,45),(0x4855d1a8025db046be,31,49),(0x3b8e53de2492e379ea,31,54),(0x152a75ab1ec880a8968,32,34),(0x7ea27a9620519dc652,33,49),(0xe92bf978879863f1c6,33,54),(0x7f3b041b7e08350772,33,58),(0xed5fcbba7f44bbbc04,33,59),(0x1fbfe3f94a66db8c296,33,60),(0x1d158aca76fc3b0598,34,38),(0x98186d1934ddab078,34,42),(0x2b0cf0bf259a4529f,38,48),(0x4fdb0bf508fc98ac6,39,45),(0xaf5372829132271ff,39,60),(0x240b211a619679a50e,40,48),(0xc892dbd7dfd2122c0,40,57),(0x377a180f17ce196c57,41,52),(0x57ba60806f10ff32b,41,55),(0xa7ffdb50983b6e7cf,42,45),(0x13c1b31ef8ebbe6aa,42,49),(0xbd8dd66bea2709357,42,60),(0x68d33ce11c3fc70e3d,43,57),(0xb8236bf01e95c41337,44,51),(0xfaca9674b67a3f7a26,49,49),(0x24ebbee96fabf143182,50,55)]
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
theorem conclusion : AffineWireTree.Solves t11285 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11285

namespace W113Vega13.C00.N11287
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11287.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x8c4f8d9,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x10109a18,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201350222020306]⟩,⟨2,0x1df1b6,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,0x44c5e3e,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e02013b0137013506]⟩,⟨2,0x4e54cf,0x110211000110,[.raw 2 0x35f5fd7 8 0x12d020704013c02]⟩,⟨2,0x2d9c29b,0x1001210111001,[.raw 2 0x1f7757d 19 0x5310530052c0a22021d041804170f0f012d02]⟩,⟨2,0x3bbee4c,0x1001010110021,[.raw 2 0x1f775fd 10 0x135022204012d020304]⟩,⟨2,0xaa40d26,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13102013b0137013506]⟩,⟨2,0x176021b,0x1120010000111,[.raw 2 0x17f7fd5 10 0x13102013d0137013206]⟩,⟨2,0x663b2eb,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370132013106013d02]⟩,⟨2,0x4f91f3a,0x121001010011,[.raw 2 0x377ddf5 10 0x13d0201370132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11287.length) := [(0x103935,0,0),(0x206d80,0,1),(0x20706e,0,2),(0x206f1e,0,3),(0x207084,0,4),(0x207181,0,5),(0x206f62,0,6),(0x20733a,0,7),(0x20716c,0,8),(0x206eeb,0,9),(0x2070ef,0,10),(0x207069,0,11),(0x206e85,0,12),(0x6e84622e,0,49),(0xb306349b,0,54),(0x103c9e,1,1),(0x206de2,1,2),(0x20750e,1,3),(0x206fbe,1,4),(0x206ba1,1,5),(0x2074ee,1,6),(0x2069ca,1,7),(0x206ba0,1,8),(0x207431,1,9),(0x206f59,1,10),(0x206d75,1,11),(0x207671,1,12),(0x103a52,2,2),(0x206e00,2,3),(0x207378,2,4),(0x207146,2,5),(0x206bab,2,6),(0x20722a,2,7),(0x20714e,2,8),(0x20720d,2,9),(0x2072d5,2,10),(0x20721f,2,11),(0x206b4b,2,12),(0x2c6a3488,2,44),(0x329ede17,2,45),(0xc3020040,2,49),(0x3c103a6f,2,57),(0x103bb3,3,3),(0x206e0e,3,4),(0x206d6a,3,5),(0x2075e3,3,6),(0x206e78,3,7),(0x206d6c,3,8),(0x207115,3,9),(0x206ecf,3,10),(0x206a03,3,11),(0x2073cf,3,12),(0x103a6b,4,4),(0x206f70,4,5),(0x206caf,4,6),(0x2070de,4,7),(0x206f5e,4,8),(0x207441,4,9),(0x207287,4,10),(0x20717f,4,11),(0x206d05,4,12),(0x1039e8,5,5),(0x206e22,5,6),(0x207324,5,7),(0x2073db,5,8),(0x206d13,5,9),(0x20704a,5,10),(0x20739d,5,11),(0x206def,5,12),(0x103bd7,6,6),(0x206de2,6,7),(0x206e2c,6,8),(0x206f00,6,9),(0x206e33,6,10),(0x206b5a,6,11),(0x2075e2,6,12),(0x103b78,7,7),(0x207335,7,8),(0x206d63,7,9),(0x207113,7,10),(0x206fe5,7,11),(0x206bf1,7,12),(0x1039f7,8,8),(0x206d27,8,9),(0x207051,8,10),(0x2073a7,8,11),(0x206e01,8,12),(0x103b19,9,9),(0x2071b2,9,10),(0x206fdc,9,11),(0x207032,9,12),(0xc97696b7,9,45),(0x103978,10,10),(0x2070f2,10,11),(0x206c5a,10,12),(0x103c5d,11,11),(0x206e1c,11,12),(0x77e7c630,11,45),(0x3723e91c,11,61),(0x103cd9,12,12),(0x55dfab9,13,46),(0xbea2858,14,34),(0x845a43,14,49),(0x57210ddd,14,50),(0xa9b3cb3,17,34),(0x1a5c52c,17,44),(0x13e9862,17,61),(0x2499edba,24,34),(0xb3dc1a1,24,35),(0x1a30fe19,24,48),(0xebc30f,24,49),(0xd74b638,24,58),(0x1163be57,24,61),(0x49294839,25,35),(0xbf7e3b0,25,54),(0x2c32f437,26,35),(0x10ce9df,29,54),(0x4eaacf5b,31,35),(0x1f63b41,32,48),(0xdbcb571,32,49),(0x1081e6f3,32,58),(0x4dfe777,34,38),(0x33eb52c1,34,49),(0x102d205c,34,54),(0x4ecf5fbe,34,55),(0x52d4dd0f,35,35),(0x39113c,35,39),(0x83ccd6fe,35,46),(0x4fb6439d,35,47),(0x5a18139d,35,49),(0x32697c40,35,57),(0x23d3f10,38,48),(0xb45a6e,38,58),(0xea955d5b,44,46),(0x15459570,44,58),(0x1797f839,45,45),(0x126b4cbc5,45,46),(0x34632f2c,45,48),(0x402114f4,45,55),(0x42581fb9,46,49),(0x1e4ebb65,46,50),(0x39e962c9,46,54),(0x8ec113d,47,53),(0x16447b08,47,61),(0xecf3c77,48,54),(0xba86ec6,48,57),(0x2ed9d438,48,59),(0xfab4490,49,49),(0xde72315,49,52),(0xcc1ec89,49,55),(0x8f26e48d,50,55),(0x17ef2b41,50,58),(0x9749a2a,51,54),(0x7ff12c1,51,61),(0xfc5b741,53,57),(0x38c850a,54,57),(0x3e6638c,55,57),(0x1c027ed0,57,58),(0x5dcaa638,57,60),(0x2773911,57,61),(0x64aade41,58,59),(0x2327d4da,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3584b,![3,-2,-31,-2,-25,6,36,8,6,-33,-23,-6,40]),(0x25b88,![14,-34,21,-40,23,12,-34,23,12,0,17,18,-30]),(0x6ce08,![10,-14,6,23,3,-5,10,30,-5,-3,5,-40,-18]),(45892,![40,-1,-38,-17,29,-22,0,26,-22,40,-26,4,27]),(0xe84b7,![12,16,-11,-14,5,-16,36,-17,-16,6,29,10,-40]),(0xfa467,![17,-3,-35,16,-40,4,33,0,4,-38,-6,-29,25]),(0xa2460,![12,-40,4,-17,-13,30,-14,27,30,-30,-2,26,-26]),(0x252b16,![14,-13,-1,-3,14,-9,7,40,-9,15,-16,-20,2]),(0x19a29a,![21,9,-17,-25,1,-14,40,-4,-14,4,19,17,-38])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t11287 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11287

namespace W113Vega13.C00.N11288
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11288.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x695715820fd81fe472a96,0x111021000011,[.raw 2 0x357dff5 8 0x13902013d020404]⟩,⟨2,0x391a74fef3df4240eaa1c,0x1000210111100,[.raw 2 0x1ff755f 12 0x13d020404013c0139012d06]⟩,⟨2,0x1b4c6d8155d4ec6d9aa30,0x110201000110,[.raw 2 0x35fdfd7 29 0x12d02413d0a3c053a0a390a36052f02280a22181d141a041906184b19]⟩,⟨2,0x17382cd2f1637a410e1f6,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201350222020306]⟩,⟨2,0x222b9bdb2dc6e48a41642,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0xbd8d84a115d8ba24cf42,0x111201000011,[.raw 2 0x357dff5 12 0x13c0139012d06013d020404]⟩,⟨2,0x169f81e82fad37cedea68,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13d020404013902]⟩,⟨2,0x3cad37fd1f2dd2d05f78e,0x110102011001,[.raw 2 0x35dfd7d 14 0x13602013d0135012d022302090a]⟩,⟨2,0x357e1225167067a62476,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0203040135022204]⟩,⟨2,0x8693f6f936dadbc7e672,0x110201011001,[.raw 2 0x35fdd7d 25 0x136020a3d053c053b0a390534142d0a22021a041904180f15]⟩,⟨2,0x1b009cfca21499e2de6c4,0x120101011001,[.raw 2 0x37ddd7d 12 0x1360201340132012d022308]⟩,⟨2,0x100c33518662862ade86e,0x1001010111021,[.raw 2 0x1f7757d 10 0x1350222020306012d02]⟩,⟨2,0x178cd933d38764add7d9a,0x1001210111001,[.raw 2 0x1f7757d 29 0x413d0a3c053a0a390a36052f02280a22181d141a041906184b19012d02]⟩,⟨2,0x3980a99ab429d68a88b2,0x110211000110,[.raw 2 0x35f5fd7 8 0x12d020704013c02]⟩,⟨2,0xc3c810215236696e5b8e,0x110101201100,[.raw 2 0x35ddf5f 12 0x13b0137012e060135022204]⟩,⟨2,0x1b6cf536f43736b53e614,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e02013b0137013506]⟩,⟨2,0x5f5b28719097345e59d1c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x44a331ee89f01cf42ea8e,0x1001010110021,[.raw 2 0x1f775fd 10 0x135022204012d020304]⟩,⟨2,0x1296c90acc22b4e5889e4,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13102013b0137013506]⟩,⟨2,0x239ae869aa1869403ca36,0x1021010000111,[.raw 2 0x1f77fd5 12 0x1340201360132012d022308]⟩,⟨2,0x204b7165b56d807055c9c,0x110201010011,[.raw 2 0x35fddf5 14 0x1360135012d022208013d020904]⟩,⟨2,0x34ead5026e385ada191c,0x1001010210011,[.raw 2 0x1f77df5 12 0x135022204013b0137012e06]⟩,⟨2,0x153911413dfa79eeb1958,0x120101111000,[.raw 2 0x37dd57f 12 0x1360132012d022308013402]⟩,⟨2,0xabc1bc18e246451b2c80,0x10102101100,[.raw 2 0x3ddf75f 10 0x13702013b0135012e06]⟩,⟨2,0x77b8fa43cb93caa74ff4,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13402013802]⟩,⟨2,0x8f77520dbdbb1574ee82,0x1011010200110,[.raw 2 0x1d77fd7 12 0x1340132012d022308013002]⟩,⟨2,0x2c6bd47c10618609ccf8,0x2101100111000,[.raw 2 0x375f57f 10 0x13b0201370135013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11288.length) := [(0x884b3f6ebb74cac24904c,13,18),(0x6f03481244f6ce4466c8,13,26),(0xba4ac0c01969967992c8e,14,49),(0x2684f4c40340ff2ea6e66,14,57),(0x48da3cc1675474401f824,15,48),(0xc820932c096ae95efbcca,15,58),(0x47e8cfe17bf6888065880,15,61),(0x74c048cbc40fc80ec749a,16,58),(0x146710c53fc3133b50e20,17,25),(0x5793578052a5b4a650244,17,29),(0x53ab7c8e9cbbadc6ad198,17,44),(0x31d08228f606f09845b90,17,45),(0x647ec98c38772284f193e,17,59),(0x44584f150b4ca33f4c154,18,35),(0x5f9fd5011e9ae8a504a8e,18,57),(0x2018f9b4aa84c70028db8,20,24),(0x18131fd9d3f887348a154,21,49),(0x1e22e2f75e39605b9af2e,21,53),(0x2a5cfd737cad637df7998,24,24),(0x7aa7ba45a5629410ece4,24,42),(0xd41847e6e5f756d64e108,24,60),(0x6db3faf9d5a8e84268c26,24,61),(0xaa25377f3641cd99ffce8,25,52),(0x4db7e79b2c229d56a4752,25,53),(0x5f9509672fe08a32b302e,25,60),(0x1d790593a9b4b2e33eaa48,26,35),(0x408303c845caee53c8d70,26,49),(0x8c27cf7702b37625e92cc,26,59),(0xc33599c598c63887dfc9c,27,45),(0x7f2e15a3f81c5ed48fe0e,27,57),(0x5618eb739ac7df0ae14,28,57),(0x54dc6147a6d7c698bf208,29,29),(0x4302d1b7e3a78ac87f9d0,29,32),(0x34bf84f826ae171e2fa0a,29,48),(0xdc601c672948efa96bc8,29,51),(0xa15b2d6ea72e002b7d2a0,29,55),(0xb97991a32f2100a1b8cf4,31,35),(0x1067fd8d1c88e8cb9c430a,31,44),(0x19d72babebe10e7722650,32,33),(0xdb3f625aaf262bd05b6ae,32,48),(0x7bfb405b125e7c1362756,32,49),(0x442fdafd89b05130a9bc,32,59),(0xb37974749f847eab1d664,33,35),(0x3c57896f49884fa37d7c,33,44),(0x2a435fef190a5b57a1e68,33,45),(0x56c1a805c9212bbebeb46,33,49),(0xed0614836cf9452971fe2,33,59),(0x376ea744c67779ba11b32,35,38),(0x3164f8e3b7e3f1ff80332,35,39),(0x55f97974bd8cb0fb55dc,35,40),(0x6677aa78c6e0120b059b8,35,41),(0xca807506abc79f5d3d3b,38,44),(0x458807c14d29715e5a56d,38,61),(0x23e902efa1f426cbf42b8,39,45),(0x4fb9020335cdc24405b9,39,51),(0x116dd48e2e0d53966066,39,59),(0x19ed193893ad185cb952,40,51),(0x39f5ad550d92720c0dc0,40,57),(0x20ec05adbe02ea609d41,41,48),(0x137041225972738c299c,41,54),(0x14f44cf655760b5494314,41,61),(0x797a05bb51a7950258f3,42,46),(0x1144244f49257a403007,42,61),(0x399de43a1c855db28e8d0,51,51),(0x8ca3d4ec7e37ce3f7f2f0,58,58)]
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
theorem conclusion : AffineWireTree.Solves t11288 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11288

namespace W113Vega13.C00.N11289
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11289.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,89473,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x5fbc9,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201350222020306]⟩,⟨2,77315,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,28660,0x1001010110021,[.raw 2 0x1f775fd 10 0x135022204012d020304]⟩,⟨2,26794,0x1001210111001,[.raw 2 0x1f7757d 19 0x5310530052c0a22021d041804170f0f012d02]⟩,⟨2,45322,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13102013a020304]⟩,⟨2,0x24760,0x1021010000111,[.raw 2 0x1f77fd5 12 0x1340201360132012d022308]⟩,⟨2,66138,0x1021010100110,[.raw 2 0x1f777d7 12 0x1340132012d022308013602]⟩,⟨2,0x1e791,0x1001012010011,[.raw 2 0x1f77df5 10 0x135020137012f012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11289.length) := [(2041,0,0),(3748,0,1),(3186,0,2),(2581,0,3),(2431,0,4),(3498,0,5),(4165,0,6),(5015,0,7),(4166,0,8),(3328,0,9),(3379,0,10),(2665,0,11),(3971,0,12),(0xb965e,0,45),(1608,1,1),(3876,1,2),(5227,1,3),(6159,1,4),(3318,1,5),(3773,1,6),(1497,1,7),(4108,1,8),(3582,1,9),(3651,1,10),(4911,1,11),(3465,1,12),(2248,2,2),(5521,2,3),(5205,2,4),(4119,2,5),(2912,2,6),(1899,2,7),(2858,2,8),(4554,2,9),(4119,2,10),(5605,2,11),(3047,2,12),(0x23b281,2,44),(0x417ac1,2,49),(0x132d29,2,58),(2700,3,3),(4158,3,4),(3605,3,5),(1528,3,6),(2594,3,7),(2625,3,8),(5461,3,9),(3850,3,10),(5346,3,11),(4050,3,12),(2037,4,4),(3359,4,5),(1712,4,6),(2246,4,7),(1891,4,8),(5541,4,9),(3966,4,10),(4472,4,11),(5386,4,12),(0x103ddc,4,55),(1696,5,5),(3278,5,6),(4576,5,7),(4425,5,8),(3591,5,9),(3742,5,10),(3105,5,11),(3702,5,12),(2238,6,6),(5865,6,7),(4430,6,8),(2860,6,9),(3194,6,10),(1508,6,11),(4653,6,12),(2962,7,7),(4893,7,8),(2019,7,9),(3602,7,10),(2670,7,11),(1918,7,12),(1495,8,8),(3620,8,9),(3546,8,10),(3367,8,11),(3475,8,12),(2096,9,9),(3915,9,10),(5075,9,11),(3315,9,12),(2059,10,10),(3676,10,11),(3584,10,12),(2428,11,11),(4274,11,12),(0x27c25,11,35),(2013,12,12),(0x43ea1,14,34),(0x60178,14,36),(0xcf305,14,44),(0xe2c5f,14,45),(0x15055d,14,50),(0x7d3b2,14,53),(0x4951f,14,58),(0x200e6,17,34),(0x1c688,17,53),(0x42d9d,18,49),(0x2d931,24,34),(92785,24,54),(0x165cc7,26,35),(0x79c63,26,49),(20718,26,54),(37779,27,45),(4683,29,38),(23003,29,54),(0x1ba4d,32,48),(0x277d6,34,38),(0x198fd7,34,45),(0x2ee91,34,54),(0x1f02e9,34,55),(0x3bb0b,35,35),(0x12eb2e,35,44),(0x17735d,35,48),(0x1d764a,35,49),(0x23c0a0,35,53),(0x25392d,35,57),(0x2e2f3,35,58),(0x157e63,36,54),(6905,38,46),(22973,38,48),(878,38,51),(8045,38,53),(0xe03e3,44,46),(0x29ba66,44,48),(0x8f77a,44,51),(0x163158,44,52),(0x12415e,44,53),(16602,44,55),(0x1f0089,45,45),(0xd5666,45,46),(0x11f62c,45,47),(0x5d68f,45,48),(0xe8de0,45,55),(0x84e59,45,57),(55540,45,58),(0x101735,46,49),(0x11bfb1,46,54),(0xa7f64,46,56),(0xad947,46,58),(0x1e6b7f,48,49),(0x6bf2b,48,54),(0x37e1db,48,58),(0x30e8c6,49,52),(0x52ad1,49,53),(0xd5a53,50,52),(68948,50,55),(20392,51,51),(0x61503,51,54),(0x6eaa2,51,55),(86894,51,56),(0x58655,52,54),(0x35d246,52,58),(0x59f26,53,54),(0x3ae41,53,56),(0xcefed,53,58),(0x41341,55,58),(88107,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(269,![10,-27,-20,-32,-26,11,21,40,11,-20,11,-32,-18]),(17325,![1,2,-2,0,-1,-1,4,0,-1,-2,-3,0,3]),(293,![5,-14,11,24,-32,12,-13,36,14,5,-5,18,-40]),(448,![24,-9,-34,-34,-31,-3,40,31,19,-28,-21,-28,8]),(1198,![7,15,-20,-7,-16,28,18,-9,-40,9,5,21,-12]),(866,![16,-39,-19,21,40,8,29,-26,16,-23,2,17,-30])]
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
theorem conclusion : AffineWireTree.Solves t11289 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11289

namespace W113Vega13.C00.N11291
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11291.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x76a4b,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,50429,0x1001210111001,[.raw 2 0x1f7757d 19 0x5310530052c0a22021d041804170f0f012d02]⟩,⟨2,0x1a973,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x26cf7,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020404]⟩,⟨2,82612,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0x1a7d2,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,4615,0x1021011010011,[.raw 2 0x1f75df5 8 0x12b020404013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11291.length) := [(4883,0,0),(9922,0,1),(9776,0,2),(9337,0,3),(9415,0,4),(9942,0,5),(10081,0,6),(9770,0,7),(10031,0,8),(10138,0,9),(9799,0,10),(9762,0,11),(10148,0,12),(0x3e8d6,0,47),(5134,1,1),(10262,1,2),(10445,1,3),(10535,1,4),(9762,1,5),(9697,1,6),(9794,1,7),(9507,1,8),(9710,1,9),(9849,1,10),(9998,1,11),(9586,1,12),(4928,2,2),(9819,2,3),(10013,2,4),(9853,2,5),(10090,2,6),(9676,2,7),(9690,2,8),(9908,2,9),(9882,2,10),(9900,2,11),(9937,2,12),(0x2c2f7d,2,47),(4953,3,3),(10082,3,4),(9821,3,5),(10092,3,6),(9731,3,7),(9657,3,8),(9687,3,9),(10013,3,10),(9759,3,11),(10054,3,12),(0x2f6fa,3,29),(0x97081,3,49),(0x231505,3,53),(5150,4,4),(9797,4,5),(9956,4,6),(9683,4,7),(9552,4,8),(9723,4,9),(9896,4,10),(9825,4,11),(9941,4,12),(0x7be3d,4,45),(0x13109d,4,49),(4969,5,5),(9901,5,6),(9941,5,7),(9970,5,8),(9983,5,9),(9885,5,10),(9891,5,11),(9916,5,12),(4855,6,6),(10066,6,7),(9906,6,8),(9906,6,9),(9843,6,10),(9954,6,11),(9762,6,12),(45674,6,29),(0xa2079,6,47),(4979,7,7),(10011,7,8),(9815,7,9),(9972,7,10),(9850,7,11),(9971,7,12),(5103,8,8),(9974,8,9),(9934,8,10),(9873,8,11),(10035,8,12),(5111,9,9),(9731,9,10),(9970,9,11),(9871,9,12),(4987,10,10),(9853,10,11),(9908,10,12),(4913,11,11),(9992,11,12),(0x2c54af,11,49),(0xa7b65,11,52),(4866,12,12),(0x101503,12,47),(0x100166,12,54),(17225,13,36),(0x1cf48,13,44),(0x5d6ed,13,45),(0x57071,13,48),(32973,13,53),(0x24851,13,54),(0x33567,14,34),(0xa7c52,14,44),(42912,14,47),(29548,17,25),(0x3f527,17,29),(0x26630,17,34),(0x3e6f5,17,45),(46781,17,49),(0x81163,17,50),(52,17,54),(7570,18,25),(0x255c2,18,44),(76789,23,44),(87719,23,47),(59918,24,29),(46128,24,35),(7209,24,40),(0x8e347,24,49),(0xbcd83,24,53),(0x790e2,24,54),(44518,25,44),(0x1b09b,25,53),(61336,26,35),(0x424f9,26,49),(25495,29,32),(30965,29,44),(0xb1825,29,46),(0x2acb9,29,51),(0x17e3b9,32,34),(0x30e14,32,36),(0x8d1b8,32,44),(0x70fbd,32,48),(0xb8a07,32,50),(0x3b2f5,33,34),(0x19eb6,33,35),(0xe43f3,33,45),(0x3134f,33,53),(0x3342f,34,43),(0x19bb03,34,54),(0x63ab75,35,45),(0x35e35,35,49),(0x18d80,35,54),(0xab66c,36,44),(38984,38,48),(17251,40,44),(24866,40,48),(0xcae6d,43,44),(0x5d556,43,47),(0xcbe69,44,45),(0x6c4a5,44,46),(0x2889c2,45,45),(0xd22b4,45,49),(0x75ac3,45,54),(0x16f52a,46,53),(0x88dbd,49,53),(0xc1343,50,52),(0x70c7d,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(305,![13,-29,-16,-30,-40,11,10,7,20,18,-2,1,8]),(57615,![1,-4,-1,-1,4,-3,-3,1,4,0,3,-1,0]),(1056,![28,-33,-10,-25,-19,-4,-15,-10,40,8,-3,-7,19]),(3,![9,23,11,-28,-2,1,10,-22,-17,40,-24,1,6]),(0x24bd0,![4,-1,-1,1,2,2,-1,-1,-2,-1,0,1,-2]),(38463,![2,-4,-2,-2,-2,0,0,3,3,0,0,0,0]),(187,![16,-40,-23,-23,-20,-2,0,30,27,-2,-2,-2,0]),(319,![24,-22,17,40,25,-3,-26,16,2,-13,3,10,-23])]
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
theorem conclusion : AffineWireTree.Solves t11291 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11291

namespace W113Vega13.C00.N11293
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11293
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11293.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x42110,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,0x28c50,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x3a581,0x110101000120,[.raw 2 0x35ddfdf 23 0x12d0205370536053205300a2c0a22021d061a02191413]⟩,⟨2,49300,0x1001010111021,[.raw 2 0x1f7757d 23 0x5370536053205300a2c0a22021d061a02191413012d02]⟩,⟨2,29060,0x1001210111001,[.raw 2 0x1f7757d 19 0x5310530052c0a22021d041804170f0f012d02]⟩,⟨2,32853,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13402013602]⟩,⟨2,47226,0x120100101100,[.raw 2 0x37df75f 8 0x13502012b020404]⟩,⟨2,51350,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0x1bbe2,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11293.length) := [(36105,0,0),(72887,0,1),(72630,0,2),(72678,0,3),(72547,0,4),(72472,0,5),(72314,0,6),(71934,0,7),(71938,0,8),(72614,0,9),(72213,0,10),(72712,0,11),(72594,0,12),(0xe2d9e,0,29),(0x786d6,0,54),(0x1884b3,0,55),(35720,1,1),(71888,1,2),(71618,1,3),(71740,1,4),(72318,1,5),(72601,1,6),(73412,1,7),(73277,1,8),(72079,1,9),(72790,1,10),(71891,1,11),(72200,1,12),(36075,2,2),(71926,2,3),(71810,2,4),(72468,2,5),(72563,2,6),(72882,2,7),(72797,2,8),(72329,2,9),(72547,2,10),(72212,2,11),(72354,2,12),(0x1d50e6,2,29),(0x1475b7,2,44),(0x189e21,2,55),(35890,3,3),(71448,3,4),(72732,3,5),(72825,3,6),(72770,3,7),(72861,3,8),(72601,3,9),(72479,3,10),(72408,3,11),(72442,3,12),(35040,4,4),(73576,4,5),(73304,4,6),(71977,4,7),(72149,4,8),(73744,4,9),(71947,4,10),(73348,4,11),(73201,4,12),(0x87487,4,47),(35865,5,5),(72027,5,6),(72955,5,7),(72960,5,8),(71494,5,9),(72843,5,10),(71710,5,11),(71767,5,12),(36053,6,6),(72486,6,7),(72470,6,8),(71984,6,9),(72547,6,10),(72112,6,11),(72134,6,12),(35517,7,7),(71164,7,8),(73378,7,9),(71759,7,10),(73456,7,11),(73068,7,12),(35617,8,8),(73341,8,9),(71772,8,10),(73341,8,11),(73066,8,12),(35599,9,9),(73024,9,10),(71331,9,11),(71568,9,12),(35984,10,10),(72933,10,11),(72837,10,12),(35688,11,11),(71680,11,12),(35902,12,12),(0x5ce2a,13,48),(0x24f57,14,29),(0x42ca9,14,44),(25171,14,49),(59294,14,55),(0xc8638,17,34),(85942,18,36),(0xd552e,18,49),(0x26f3d,18,54),(0x244a5,22,55),(18131,23,29),(0x35dab,23,44),(25345,24,24),(0x359c5,24,32),(25652,24,33),(91617,24,47),(0x9cff2,24,49),(0xa079f,24,52),(0xbda91,24,53),(48050,25,44),(0x4b1c8,26,35),(23846,26,47),(0x4c630,26,55),(7158,29,31),(0x28bb6,29,32),(0x6d76b,29,43),(0x97ecf,29,45),(0x3a4cf,29,46),(0x59fb2,29,51),(198,29,52),(0x29903,29,53),(57685,31,53),(0x136bce,32,34),(0x92c00,32,44),(0x1da1b,32,49),(0x2c805,32,54),(0x86ae9,33,34),(0x18df9,33,47),(0x4059f,33,49),(0x26fae,33,53),(0x5db96,33,54),(0x2c5ce,33,55),(0x32569f,34,35),(0x642d05,34,52),(0x230de6,35,44),(0x2ef539,35,48),(0x1bdd41,35,54),(0x3b256a,35,55),(0x1c2744,36,53),(4598,38,49),(21486,40,48),(2286,40,49),(0x943ef,43,54),(0x16f0ba,44,46),(0x9bf22,44,51),(0x25e16f,44,52),(9030,45,45),(0xab740,45,49),(0xb6ddf,45,53),(0x1c7fef,45,54),(0x1fe40b,45,55),(0xf4056,46,53),(0xb5f4c,46,55),(0x10b3f6,48,53),(0xbb12a,49,49),(0xa6df9,49,55),(0x65897,51,53),(0x1a1962,51,54),(0x1230eb,52,54),(0x15289f,52,55),(0x1fd6b,53,53),(0x95516,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(960,![14,-34,-21,-29,-40,11,16,21,22,5,5,-4,1]),(3998,![1,-1,0,0,4,-3,-1,4,3,-4,2,-4,-3]),(425,![9,-15,-4,3,39,-28,-13,36,33,-40,21,-36,-27])]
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
theorem conclusion : AffineWireTree.Solves t11293 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11293

namespace W113Vega13.C00.N11295
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11295.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,68024,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x4f39e,0x110101000120,[.raw 2 0x35ddfdf 21 0x12d020538053605320a2c14220221041a04191911]⟩,⟨2,0x22bcc,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,75089,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,22515,0x1001010111021,[.raw 2 0x1f7757d 21 0x538053605320a2c14220221041a04191911012d02]⟩,⟨2,90259,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,67948,0x1001210111000,[.raw 2 0x1f7757f 10 0x132020137012e012d06]⟩,⟨2,0x2dc50,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020404]⟩,⟨2,2140,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13402013602]⟩,⟨2,19759,0x120100101100,[.raw 2 0x37df75f 8 0x13502012b020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11295.length) := [(12503,0,0),(25378,0,1),(25483,0,2),(25023,0,3),(25091,0,4),(24994,0,5),(24727,0,6),(25356,0,7),(24813,0,8),(24924,0,9),(25335,0,10),(24908,0,11),(25262,0,12),(0x29a71,0,49),(12411,1,1),(24615,1,2),(25175,1,3),(25083,1,4),(25178,1,5),(25605,1,6),(24890,1,7),(25411,1,8),(25328,1,9),(24889,1,10),(25364,1,11),(24702,1,12),(12062,2,2),(25668,2,3),(25933,2,4),(25293,2,5),(26336,2,6),(24398,2,7),(25531,2,8),(25342,2,9),(24506,2,10),(25688,2,11),(23745,2,12),(0x449cf0,2,34),(0xe18d5,2,44),(0x32cab,2,49),(0x85e7c,2,56),(12325,3,3),(24297,3,4),(25097,3,5),(24472,3,6),(25796,3,7),(24971,3,8),(25088,3,9),(25266,3,10),(24812,3,11),(25791,3,12),(11792,4,4),(25160,4,5),(24278,4,6),(26208,4,7),(24978,4,8),(25261,4,9),(25304,4,10),(24773,4,11),(26098,4,12),(12548,5,5),(24904,5,6),(25255,5,7),(24979,5,8),(25039,5,9),(25182,5,10),(25008,5,11),(25258,5,12),(11903,6,6),(26107,6,7),(24533,6,8),(24785,6,9),(25706,6,10),(24481,6,11),(26267,6,12),(0x28a93,6,29),(12228,7,7),(25244,7,8),(25151,7,9),(24653,7,10),(25555,7,11),(23729,7,12),(12430,8,8),(24915,8,9),(25403,8,10),(24808,8,11),(25790,8,12),(12467,9,9),(25299,9,10),(24950,9,11),(25355,9,12),(12426,10,10),(25385,10,11),(24689,10,12),(12392,11,11),(25671,11,12),(12249,12,12),(0x53df1,12,56),(0x2a13a,13,48),(0x5894e,13,55),(4854,14,29),(0x2e2d4,14,44),(0x88e6f,14,45),(0x276d7,17,29),(73061,17,47),(0x3d106,17,49),(0x42d90,17,50),(0x1978b,23,44),(0x257e8,23,53),(24806,24,24),(87852,24,29),(0x1ff49,24,49),(0x6f22a,24,53),(0x799ce,24,56),(0x1dd30,25,35),(43735,25,44),(0x3991d,26,35),(48604,26,44),(59168,26,49),(75677,27,44),(0x24362,27,45),(46038,27,49),(96978,28,44),(82846,29,31),(0x3e4d4,29,45),(0xb46e6,29,46),(0x2d3c7,29,51),(0x1d831,29,52),(4465,31,53),(0x15935c,32,34),(0xc07f8,32,36),(0x4b699,32,45),(0xb794e,32,53),(0x85bb2,32,56),(0x4c2c6,33,34),(57680,33,45),(91573,33,49),(53189,33,53),(0x1cf1d,33,54),(0xc82fc,34,52),(0x141c37,35,35),(0xd3cce,35,44),(0x2191cc,35,56),(0x231a3d,36,53),(18267,38,44),(0x2a4c4,43,53),(0x130887,44,46),(0x8b43a,44,51),(0x8a499,44,56),(59727,45,45),(52939,45,46),(0x22515,45,48),(0x6a9c1,45,56),(0xb71f3,46,53),(0xd5830,46,54),(0x22dd1,47,49),(0x2b96d,47,52),(0x1e113,48,54),(0x7f709,49,49),(0xb9924,49,53),(0x181b45,49,56),(0x100aa9,50,52),(0xe1847,51,54),(38980,51,56),(0xcab59,52,53),(0x3998f,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35100,![1,-2,-1,-2,-4,1,1,1,2,2,-1,1,0]),(778,![14,-20,-10,-16,-40,8,12,13,18,18,-12,9,0]),(45990,![1,-4,-1,-2,3,-3,-1,2,4,-1,3,-1,-1]),(23,![0,1,-2,0,-1,2,1,0,1,-3,1,-4,-1]),(1488,![9,0,20,0,3,3,2,29,-16,-4,-8,1,-40]),(2343,![10,-13,-37,22,33,5,40,-33,15,7,-17,19,-38])]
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
theorem conclusion : AffineWireTree.Solves t11295 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11295

namespace W113Vega13.C00.N11296
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11296.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x48b8d,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x1d482,0x1001210110100,[.raw 2 0x1f775df 21 0x538052e021d021906180a0b0a0d0130012d012c06]⟩,⟨2,25775,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,18917,0x1120010000111,[.raw 2 0x17f7fd5 19 0x13102053805360a330a230220041d04180a0f]⟩,⟨2,56276,0x1001210111001,[.raw 2 0x1f7757d 19 0x5310530052c0a22021d041804170f0f012d02]⟩,⟨2,0x29a7a,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,0x18c9a,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020404]⟩,⟨2,0x251cf,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,879,0x1021011010011,[.raw 2 0x1f75df5 17 0x5380533022102190218040d0a0d013502]⟩,⟨2,56182,0x120100101100,[.raw 2 0x37df75f 17 0x1350205380533022102190218040d0a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11296.length) := [(1331,0,0),(2011,0,1),(2416,0,2),(574,0,3),(1626,0,4),(693,0,5),(1227,0,6),(2185,0,7),(2235,0,8),(1870,0,9),(2302,0,10),(3069,0,11),(2389,0,12),(0x1620b4,0,47),(961,1,1),(1333,1,2),(2783,1,3),(2183,1,4),(2634,1,5),(2592,1,6),(1690,1,7),(1230,1,8),(1751,1,9),(1457,1,10),(1854,1,11),(1542,1,12),(175,2,2),(3684,2,3),(2594,2,4),(3551,2,5),(3013,2,6),(1537,2,7),(1189,2,8),(1815,2,9),(1077,2,10),(1113,2,11),(1198,2,12),(0x2c341f,2,34),(0x1438f8,2,45),(0x1c37ed,2,49),(0x40deda,2,50),(104,3,3),(1160,3,4),(268,3,5),(1060,3,6),(2395,3,7),(2141,3,8),(2513,3,9),(2759,3,10),(2757,3,11),(2546,3,12),(0x1e74a,3,29),(0x4719e,3,35),(0xf2974,3,45),(0x587af,3,53),(772,4,4),(1200,4,5),(1476,4,6),(2031,4,7),(2175,4,8),(1866,4,9),(2270,4,10),(2233,4,11),(2181,4,12),(0x256d10,4,53),(174,5,5),(1018,5,6),(2371,5,7),(2260,5,8),(2478,5,9),(2719,5,10),(2574,5,11),(2511,5,12),(725,6,6),(2037,6,7),(1972,6,8),(1821,6,9),(2291,6,10),(2465,6,11),(2308,6,12),(802,7,7),(2052,7,8),(1340,7,9),(1702,7,10),(1416,7,11),(1731,7,12),(1025,8,8),(2437,8,9),(1762,8,10),(1469,8,11),(1712,8,12),(442,9,9),(1814,9,10),(861,9,11),(1704,9,12),(738,10,10),(1343,10,11),(1566,10,12),(1116,11,11),(1764,11,12),(0x53d44,11,46),(0xd4ad5,11,51),(815,12,12),(39236,13,24),(71018,13,48),(0x27d7c,13,55),(0x86172,14,44),(76524,17,25),(57819,17,29),(0x50853,17,34),(0x1dd32,17,49),(30470,18,29),(0x1fe14,24,35),(5732,24,40),(0x5753a,24,47),(91834,24,50),(0x8b007,24,53),(53075,24,56),(0x957db,26,35),(0x1a233,26,49),(0x1cd17,29,32),(41724,29,33),(5823,29,44),(0x23094,29,46),(0x1c8b4,29,51),(99808,29,56),(0x22694,32,34),(0x8f0ac,32,44),(0x459c3,32,47),(0x731ec,32,48),(0x22b53,32,53),(32129,33,34),(8070,33,35),(94100,33,44),(0xa505d,33,45),(0x2628c,33,49),(611,33,53),(0x152259,34,51),(0x607f03,35,45),(0x3bd53,35,46),(97154,35,48),(0xb4eb5,35,49),(0x711fd,36,53),(0x7cc48,44,46),(0x59a24,44,48),(0x37266,44,51),(0x22f0d,44,56),(0x1a4e2e,45,45),(0x257b7,45,53),(0xfddf4,46,53),(398,47,47),(7524,47,48),(0x5fa7b,47,51),(80130,47,55),(0xc7bb8,47,56),(0x2025b,48,54),(0x294a5,49,52),(0xa095b,49,53),(81187,50,51),(0x164a8e,50,52),(0x4f852,50,56),(0x39840,51,54),(0xe6d0e,53,53),(0x62e76,53,54),(9605,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(56466,![2,-4,-2,-3,-4,1,1,2,2,1,1,-1,-1]),(87062,![1,-1,-2,3,1,3,1,-2,1,-3,-1,-4,-1]),(19,![12,-12,-22,35,7,34,8,-20,11,-32,-12,-40,-12]),(539,![40,-29,-20,-16,2,-6,-20,2,33,-3,5,-14,2]),(40654,![1,0,1,-3,-4,2,1,1,-1,1,-2,-1,0]),(3056,![25,6,-3,-11,2,-13,5,4,-15,-2,-2,40,7]),(1064,![19,-18,-40,34,19,32,26,1,-22,14,-20,-3,-14])]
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
theorem conclusion : AffineWireTree.Solves t11296 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11296

namespace W113Vega13.C00.N11297
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11297.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2ba71,0x110201000111,[.raw 2 0x35fdfd5 8 0x12d020004013202]⟩,⟨2,28675,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205310530052c0a22021d041804170f0f]⟩,⟨2,0x38c8f,0x110101000120,[.raw 2 0x35ddfdf 24 0x12d02413405320531412c02290a22021d301a0419018213]⟩,⟨2,0x1f9c8,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,44712,0x1001010111021,[.raw 2 0x1f7757d 24 0x413405320531412c02290a22021d301a0419018213012d02]⟩,⟨2,0x2b880,0x100102111100,[.raw 2 0x37df55f 8 0x134020204012b02]⟩,⟨2,67644,0x1011010002111,[.raw 2 0x1d77fd5 8 0x12c020204013402]⟩,⟨2,0x19bf9,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013402]⟩,⟨2,34328,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020134020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11297.length) := [(24774,0,0),(51153,0,1),(51613,0,2),(49394,0,3),(50961,0,4),(50763,0,5),(49871,0,6),(50814,0,7),(51538,0,8),(52131,0,9),(51029,0,10),(49769,0,11),(51194,0,12),(0x812b5,0,49),(0x2fc13c,0,52),(25344,1,1),(50702,1,2),(51839,1,3),(50944,1,4),(50696,1,5),(50872,1,6),(50363,1,7),(50313,1,8),(50262,1,9),(50610,1,10),(51348,1,11),(50447,1,12),(25461,2,2),(52196,2,3),(50685,2,4),(50908,2,5),(50587,2,6),(50240,2,7),(50195,2,8),(50122,2,9),(50769,2,10),(51521,2,11),(49770,2,12),(0x3357f1,2,24),(0x2e670f,2,34),(0x70f97,2,44),(0x75ee68,2,45),(0x2b3cdc,2,49),(0x77fcfa,2,52),(24832,3,3),(51334,3,4),(50473,3,5),(49711,3,6),(50332,3,7),(51104,3,8),(52349,3,9),(50758,3,10),(49856,3,11),(51214,3,12),(25617,4,4),(50651,4,5),(50880,4,6),(50498,4,7),(50357,4,8),(50147,4,9),(50873,4,10),(50787,4,11),(50662,4,12),(0x333171,4,35),(0x472c0,4,44),(0x5c9fc,4,49),(25497,5,5),(50344,5,6),(50822,5,7),(51053,5,8),(50876,5,9),(51124,5,10),(50398,5,11),(50426,5,12),(25596,6,6),(51053,6,7),(50946,6,8),(51347,6,9),(50377,6,10),(50443,6,11),(51885,6,12),(0x29630,6,29),(0x3bef80,6,44),(25592,7,7),(50950,7,8),(50584,7,9),(50818,7,10),(50618,7,11),(50978,7,12),(25356,8,8),(49947,8,9),(50967,8,10),(50923,8,11),(50172,8,12),(24969,9,9),(50202,9,10),(52146,9,11),(49922,9,12),(33408,9,24),(0x187c6,9,49),(25752,10,10),(50260,10,11),(50188,10,12),(72666,10,46),(25272,11,11),(51376,11,12),(25633,12,12),(0x5eeb7,12,51),(87584,13,46),(63845,14,24),(0x3c233,14,29),(0x13c5b2,14,34),(73604,14,46),(0xaf63a,14,49),(0x799f7,14,52),(0x2bede,17,44),(87276,18,51),(64539,21,45),(0x2c41f,21,49),(0x66ad4,22,49),(0x28d3c,23,29),(0x34a6d,24,24),(0x4051a,24,29),(0x6a864,24,32),(0x118aac,24,44),(0xc800a,24,49),(65019,25,32),(0x4c9be,25,35),(2784,25,38),(2327,25,40),(2387,25,45),(0x10691a,26,35),(0x1cba2,26,44),(92227,27,45),(19246,27,49),(0x2df2b,28,49),(58761,29,32),(0x54009,29,33),(0x96240,29,43),(68012,29,45),(45441,29,46),(0x4909e,29,52),(0x10ddc8,32,34),(0xabbd4,32,36),(0x48100,32,44),(96031,32,45),(0x55a8d,32,51),(0x17c912,32,52),(0x2c687,33,34),(0xfbd6d,33,35),(0x69370,33,44),(0x2384c,33,45),(0x12c401,33,49),(0x4f375,33,52),(0x86fa3,34,45),(0x80fee,35,36),(0xb04dd,35,51),(1780,36,38),(0x87fdf,36,43),(25498,38,46),(2448,40,46),(0xb146c,43,46),(0x1a27ed,44,46),(0x5a72d,44,48),(0x7ccf4,45,45),(0x7b5f8,45,46),(0x5c1ad,45,48),(45537,49,51),(0x1ae4b,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(570,![9,-28,-25,-30,-11,22,-5,27,31,-28,40,-34,-12]),(39,![10,-15,1,-9,-40,9,-6,9,11,31,-16,20,-15]),(1547,![11,10,31,20,7,15,-38,-18,2,4,23,-7,-40]),(33,![37,-16,-24,40,-9,5,19,-1,-18,-38,-3,27,-20])]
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
theorem conclusion : AffineWireTree.Solves t11297 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11297

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve11297 : AffineWireTree.Solves t11297 goal := N11297.conclusion
theorem solve11296 : AffineWireTree.Solves t11296 goal := N11296.conclusion
theorem solve11295 : AffineWireTree.Solves t11295 goal := N11295.conclusion
theorem solve11294 : AffineWireTree.Solves t11294 goal := AffineWireTree.combine t11294 l11294 goal solve11295 solve11296
theorem solve11293 : AffineWireTree.Solves t11293 goal := N11293.conclusion
theorem solve11292 : AffineWireTree.Solves t11292 goal := AffineWireTree.combine t11292 l11292 goal solve11293 solve11294
theorem solve11291 : AffineWireTree.Solves t11291 goal := N11291.conclusion
theorem solve11290 : AffineWireTree.Solves t11290 goal := AffineWireTree.combine t11290 l11290 goal solve11291 solve11292
theorem solve11289 : AffineWireTree.Solves t11289 goal := N11289.conclusion
theorem solve11288 : AffineWireTree.Solves t11288 goal := N11288.conclusion
theorem solve11287 : AffineWireTree.Solves t11287 goal := N11287.conclusion
theorem solve11286 : AffineWireTree.Solves t11286 goal := AffineWireTree.combine t11286 l11286 goal solve11287 solve11288
theorem solve11285 : AffineWireTree.Solves t11285 goal := N11285.conclusion
theorem solve11284 : AffineWireTree.Solves t11284 goal := AffineWireTree.combine t11284 l11284 goal solve11285 solve11286
theorem solve11283 : AffineWireTree.Solves t11283 goal := N11283.conclusion
theorem solve11282 : AffineWireTree.Solves t11282 goal := N11282.conclusion
theorem solve11281 : AffineWireTree.Solves t11281 goal := AffineWireTree.combine t11281 l11281 goal solve11282 solve11283
theorem solve11280 : AffineWireTree.Solves t11280 goal := N11280.conclusion
theorem solve11279 : AffineWireTree.Solves t11279 goal := N11279.conclusion
theorem solve11278 : AffineWireTree.Solves t11278 goal := AffineWireTree.combine t11278 l11278 goal solve11279 solve11280
theorem solve11277 : AffineWireTree.Solves t11277 goal := N11277.conclusion
theorem solve11276 : AffineWireTree.Solves t11276 goal := AffineWireTree.combine t11276 l11276 goal solve11277 solve11278
theorem solve11275 : AffineWireTree.Solves t11275 goal := AffineWireTree.combine t11275 l11275 goal solve11276 solve11281
theorem solve11274 : AffineWireTree.Solves t11274 goal := AffineWireTree.combine t11274 l11274 goal solve11275 solve11284
theorem solve11273 : AffineWireTree.Solves t11273 goal := AffineWireTree.combine t11273 l11273 goal solve11274 solve11289
theorem solve11272 : AffineWireTree.Solves t11272 goal := N11272.conclusion
theorem solve11271 : AffineWireTree.Solves t11271 goal := AffineWireTree.combine t11271 l11271 goal solve11272 solve11273
theorem solve11270 : AffineWireTree.Solves t11270 goal := N11270.conclusion
theorem solve11269 : AffineWireTree.Solves t11269 goal := N11269.conclusion
theorem solve11268 : AffineWireTree.Solves t11268 goal := AffineWireTree.combine t11268 l11268 goal solve11269 solve11270
theorem solve11267 : AffineWireTree.Solves t11267 goal := AffineWireTree.combine t11267 l11267 goal solve11268 solve11271
theorem solve11266 : AffineWireTree.Solves t11266 goal := N11266.conclusion
theorem solve11265 : AffineWireTree.Solves t11265 goal := N11265.conclusion
theorem solve11264 : AffineWireTree.Solves t11264 goal := AffineWireTree.combine t11264 l11264 goal solve11265 solve11266
theorem solve11263 : AffineWireTree.Solves t11263 goal := N11263.conclusion
theorem solve11262 : AffineWireTree.Solves t11262 goal := N11262.conclusion
theorem solve11261 : AffineWireTree.Solves t11261 goal := AffineWireTree.combine t11261 l11261 goal solve11262 solve11263
theorem solve11260 : AffineWireTree.Solves t11260 goal := AffineWireTree.combine t11260 l11260 goal solve11261 solve11264
theorem solve11259 : AffineWireTree.Solves t11259 goal := AffineWireTree.combine t11259 l11259 goal solve11260 solve11267
theorem solve11258 : AffineWireTree.Solves t11258 goal := N11258.conclusion
theorem solve11257 : AffineWireTree.Solves t11257 goal := N11257.conclusion
theorem solve11256 : AffineWireTree.Solves t11256 goal := N11256.conclusion
theorem solve11255 : AffineWireTree.Solves t11255 goal := N11255.conclusion
theorem solve11254 : AffineWireTree.Solves t11254 goal := AffineWireTree.combine t11254 l11254 goal solve11255 solve11256
theorem solve11253 : AffineWireTree.Solves t11253 goal := AffineWireTree.combine t11253 l11253 goal solve11254 solve11257
theorem solve11252 : AffineWireTree.Solves t11252 goal := AffineWireTree.combine t11252 l11252 goal solve11253 solve11258
theorem solve11251 : AffineWireTree.Solves t11251 goal := N11251.conclusion
theorem solve11250 : AffineWireTree.Solves t11250 goal := N11250.conclusion
theorem solve11249 : AffineWireTree.Solves t11249 goal := AffineWireTree.combine t11249 l11249 goal solve11250 solve11251
theorem solve11248 : AffineWireTree.Solves t11248 goal := N11248.conclusion
theorem solve11247 : AffineWireTree.Solves t11247 goal := N11247.conclusion
theorem solve11246 : AffineWireTree.Solves t11246 goal := AffineWireTree.combine t11246 l11246 goal solve11247 solve11248
theorem solve11245 : AffineWireTree.Solves t11245 goal := AffineWireTree.combine t11245 l11245 goal solve11246 solve11249
theorem solve11244 : AffineWireTree.Solves t11244 goal := AffineWireTree.combine t11244 l11244 goal solve11245 solve11252
theorem solve11243 : AffineWireTree.Solves t11243 goal := AffineWireTree.combine t11243 l11243 goal solve11244 solve11259
theorem solve11242 : AffineWireTree.Solves t11242 goal := AffineWireTree.combine t11242 l11242 goal solve11243 solve11290
theorem solve11241 : AffineWireTree.Solves t11241 goal := AffineWireTree.combine t11241 l11241 goal solve11242 solve11297
theorem solve11240 : AffineWireTree.Solves t11240 goal := N11240.conclusion
theorem solve11239 : AffineWireTree.Solves t11239 goal := N11239.conclusion
theorem solve11238 : AffineWireTree.Solves t11238 goal := N11238.conclusion
theorem solve11237 : AffineWireTree.Solves t11237 goal := AffineWireTree.combine t11237 l11237 goal solve11238 solve11239
theorem solve11236 : AffineWireTree.Solves t11236 goal := AffineWireTree.combine t11236 l11236 goal solve11237 solve11240
theorem solve11235 : AffineWireTree.Solves t11235 goal := AffineWireTree.combine t11235 l11235 goal solve11236 solve11241
theorem solve11234 : AffineWireTree.Solves t11234 goal := N11234.conclusion
theorem solve11233 : AffineWireTree.Solves t11233 goal := N11233.conclusion
theorem solve11232 : AffineWireTree.Solves t11232 goal := N11232.conclusion
theorem solve11231 : AffineWireTree.Solves t11231 goal := N11231.conclusion
theorem solve11230 : AffineWireTree.Solves t11230 goal := AffineWireTree.combine t11230 l11230 goal solve11231 solve11232
theorem solve11229 : AffineWireTree.Solves t11229 goal := N11229.conclusion
theorem solve11228 : AffineWireTree.Solves t11228 goal := AffineWireTree.combine t11228 l11228 goal solve11229 solve11230
theorem solve11227 : AffineWireTree.Solves t11227 goal := AffineWireTree.combine t11227 l11227 goal solve11228 solve11233
theorem solve11226 : AffineWireTree.Solves t11226 goal := N11226.conclusion
theorem solve11225 : AffineWireTree.Solves t11225 goal := N11225.conclusion
theorem solve11224 : AffineWireTree.Solves t11224 goal := N11224.conclusion
theorem solve11223 : AffineWireTree.Solves t11223 goal := AffineWireTree.combine t11223 l11223 goal solve11224 solve11225
theorem solve11222 : AffineWireTree.Solves t11222 goal := AffineWireTree.combine t11222 l11222 goal solve11223 solve11226
theorem solve11221 : AffineWireTree.Solves t11221 goal := AffineWireTree.combine t11221 l11221 goal solve11222 solve11227
theorem solve11220 : AffineWireTree.Solves t11220 goal := N11220.conclusion
theorem solve11219 : AffineWireTree.Solves t11219 goal := N11219.conclusion
theorem solve11218 : AffineWireTree.Solves t11218 goal := N11218.conclusion
theorem solve11217 : AffineWireTree.Solves t11217 goal := N11217.conclusion
theorem solve11216 : AffineWireTree.Solves t11216 goal := AffineWireTree.combine t11216 l11216 goal solve11217 solve11218
theorem solve11215 : AffineWireTree.Solves t11215 goal := AffineWireTree.combine t11215 l11215 goal solve11216 solve11219
theorem solve11214 : AffineWireTree.Solves t11214 goal := AffineWireTree.combine t11214 l11214 goal solve11215 solve11220
theorem solve11213 : AffineWireTree.Solves t11213 goal := AffineWireTree.combine t11213 l11213 goal solve11214 solve11221
theorem solve11212 : AffineWireTree.Solves t11212 goal := AffineWireTree.combine t11212 l11212 goal solve11213 solve11234
theorem solve11211 : AffineWireTree.Solves t11211 goal := N11211.conclusion
theorem solve11210 : AffineWireTree.Solves t11210 goal := N11210.conclusion
theorem solve11209 : AffineWireTree.Solves t11209 goal := AffineWireTree.combine t11209 l11209 goal solve11210 solve11211
theorem solve11208 : AffineWireTree.Solves t11208 goal := N11208.conclusion
theorem solve11207 : AffineWireTree.Solves t11207 goal := N11207.conclusion
theorem solve11206 : AffineWireTree.Solves t11206 goal := N11206.conclusion
theorem solve11205 : AffineWireTree.Solves t11205 goal := AffineWireTree.combine t11205 l11205 goal solve11206 solve11207
theorem solve11204 : AffineWireTree.Solves t11204 goal := N11204.conclusion
theorem solve11203 : AffineWireTree.Solves t11203 goal := AffineWireTree.combine t11203 l11203 goal solve11204 solve11205
theorem solve11202 : AffineWireTree.Solves t11202 goal := AffineWireTree.combine t11202 l11202 goal solve11203 solve11208
theorem solve11201 : AffineWireTree.Solves t11201 goal := AffineWireTree.combine t11201 l11201 goal solve11202 solve11209
theorem solve11200 : AffineWireTree.Solves t11200 goal := AffineWireTree.combine t11200 l11200 goal solve11201 solve11212
theorem solve11199 : AffineWireTree.Solves t11199 goal := AffineWireTree.combine t11199 l11199 goal solve11200 solve11235
end W113Vega13.C00

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C00 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 0 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = false
      rw [pair1]
      exact decide_eq_false (not_le.mpr h1)
    · change decide (11 / 50 ≤ pairMass w 2) = false
      rw [pair2]
      exact decide_eq_false (not_le.mpr h2)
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 0 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 2364 := eval_mask w 2364 l0 (by decide +kernel)
    have v8832 : Valid t8832 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e8832 : evalLinear l8832 x = signedMass w 5771 := eval_mask w 5771 l8832 (by decide +kernel)
    have v8833 : Valid t8833 x := by
      refine push_valid 38 t8832 ⟨l8832, false⟩ x v8832 ?_
      change 0 ≤ evalLinear l8832 x
      rw [e8832]
      exact hpos 5771 (by decide)
    have e8833 : evalLinear l8833 x = signedMass w 4793 := eval_mask w 4793 l8833 (by decide +kernel)
    have v10833 : Valid t10833 x := by
      refine push_valid 38 t8833 ⟨negLinear l8833, true⟩ x v8833 ?_
      change 0 < evalLinear (negLinear l8833) x
      rw [evalLinear_neg, e8833]
      exact neg_pos.mpr (hneg 4793 (by decide))
    have e10833 : evalLinear l10833 x = signedMass w 3271 := eval_mask w 3271 l10833 (by decide +kernel)
    have v10834 : Valid t10834 x := by
      refine push_valid 38 t10833 ⟨l10833, false⟩ x v10833 ?_
      change 0 ≤ evalLinear l10833 x
      rw [e10833]
      exact hpos 3271 (by decide)
    have e10834 : evalLinear l10834 x = signedMass w 1350 := eval_mask w 1350 l10834 (by decide +kernel)
    have v11068 : Valid t11068 x := by
      refine push_valid 38 t10834 ⟨negLinear l10834, true⟩ x v10834 ?_
      change 0 < evalLinear (negLinear l10834) x
      rw [evalLinear_neg, e10834]
      exact neg_pos.mpr (hneg 1350 (by decide))
    have e11068 : evalLinear l11068 x = signedMass w 5766 := eval_mask w 5766 l11068 (by decide +kernel)
    have v11198 : Valid t11198 x := by
      refine push_valid 38 t11068 ⟨negLinear l11068, true⟩ x v11068 ?_
      change 0 < evalLinear (negLinear l11068) x
      rw [evalLinear_neg, e11068]
      exact neg_pos.mpr (hneg 5766 (by decide))
    have e11198 : evalLinear l11198 x = signedMass w 7303 := eval_mask w 7303 l11198 (by decide +kernel)
    have v11199 : Valid t11199 x := by
      refine push_valid 38 t11198 ⟨l11198, false⟩ x v11198 ?_
      change 0 ≤ evalLinear l11198 x
      rw [e11198]
      exact hpos 7303 (by decide)
    exact solve11199 x (fun j => hw.nonneg _) (weights_mass w hw) v11199
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
