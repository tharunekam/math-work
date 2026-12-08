import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
def t10835 := AffineClosure.positive t10834 l10834
def l10835 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t10836 := AffineClosure.positive t10835 l10835
def l10836 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t10938 := AffineClosure.negative t10836 l10836
def l10938 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t10939 := AffineClosure.positive t10938 l10938
def l10939 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t10940 := AffineClosure.positive t10939 l10939
def l10940 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t10941 := AffineClosure.positive t10940 l10940
def l10941 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t10942 := AffineClosure.positive t10941 l10941
def l10942 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,-1,-1,1]
def t10943 := AffineClosure.positive t10942 l10942
def l10943 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t10944 := AffineClosure.positive t10943 l10943
def t10945 := AffineClosure.negative t10943 l10943
def t10946 := AffineClosure.negative t10942 l10942
def t10947 := AffineClosure.negative t10941 l10941
def t10948 := AffineClosure.negative t10940 l10940
def l10948 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10949 := AffineClosure.positive t10948 l10948
def t10950 := AffineClosure.negative t10948 l10948
def l10950 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,-1,-1,1]
def t10951 := AffineClosure.positive t10950 l10950
def t10952 := AffineClosure.negative t10950 l10950
def t10953 := AffineClosure.negative t10939 l10939
def l10953 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10954 := AffineClosure.positive t10953 l10953
def t10955 := AffineClosure.negative t10953 l10953
def l10955 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t10956 := AffineClosure.positive t10955 l10955
def l10956 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t10957 := AffineClosure.positive t10956 l10956
def t10958 := AffineClosure.negative t10956 l10956
def t10959 := AffineClosure.negative t10955 l10955
def l10959 : Linear 13 := ![1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t10960 := AffineClosure.positive t10959 l10959
def t10961 := AffineClosure.negative t10959 l10959
def t10962 := AffineClosure.negative t10938 l10938
def l10962 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,1,1,-1,-1]
def t10963 := AffineClosure.positive t10962 l10962
def l10963 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t10964 := AffineClosure.positive t10963 l10963
def l10964 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t10965 := AffineClosure.positive t10964 l10964
def l10965 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t10966 := AffineClosure.positive t10965 l10965
def l10966 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,-1]
def t10967 := AffineClosure.positive t10966 l10966
def l10967 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10968 := AffineClosure.positive t10967 l10967
def t10969 := AffineClosure.negative t10967 l10967
def t10970 := AffineClosure.negative t10966 l10966
def l10970 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t10971 := AffineClosure.positive t10970 l10970
def t10972 := AffineClosure.negative t10970 l10970
def t10973 := AffineClosure.negative t10965 l10965
def l10973 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t10974 := AffineClosure.positive t10973 l10973
def l10974 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t10975 := AffineClosure.positive t10974 l10974
def l10975 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t10976 := AffineClosure.positive t10975 l10975
def t10977 := AffineClosure.negative t10975 l10975
def t10978 := AffineClosure.negative t10974 l10974
def l10978 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t10979 := AffineClosure.positive t10978 l10978
def t10980 := AffineClosure.negative t10978 l10978
def t10981 := AffineClosure.negative t10973 l10973
def l10981 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,1]
def t10982 := AffineClosure.positive t10981 l10981
def t10983 := AffineClosure.negative t10981 l10981
def t10984 := AffineClosure.negative t10964 l10964
def l10984 : Linear 13 := ![1,-1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t10985 := AffineClosure.positive t10984 l10984
def t10986 := AffineClosure.negative t10984 l10984
def l10986 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10987 := AffineClosure.positive t10986 l10986
def t10988 := AffineClosure.negative t10986 l10986
def t10989 := AffineClosure.negative t10963 l10963
def l10989 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t10990 := AffineClosure.positive t10989 l10989
def l10990 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10991 := AffineClosure.positive t10990 l10990
def t10992 := AffineClosure.negative t10990 l10990
def l10992 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10993 := AffineClosure.positive t10992 l10992
def t10994 := AffineClosure.negative t10992 l10992
def l10994 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t10995 := AffineClosure.positive t10994 l10994
def t10996 := AffineClosure.negative t10994 l10994
def t10997 := AffineClosure.negative t10989 l10989
def l10997 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,1,1]
def t10998 := AffineClosure.positive t10997 l10997
def t10999 := AffineClosure.negative t10997 l10997
def l10999 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t11000 := AffineClosure.positive t10999 l10999
def t11001 := AffineClosure.negative t10999 l10999
def t11002 := AffineClosure.negative t10962 l10962
end W113Vega13.C00

namespace W113Vega13.C00.N10944
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10944
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10944.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xac3013c98758de,0x1001010111021,[.raw 2 0x1f7757d 12 0x13602220204020308012d02]⟩,⟨2,0x35e257c3f9a7b24,0x10012000111,[.raw 2 0x3df7fd5 17 0x135020537053302200218041202100a0d]⟩,⟨2,0x2a29a4dc2310a22,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013602220204020308]⟩,⟨2,0xea316f8e08ddc0,0x1101010111021,[.raw 2 0x177757d 12 0x13202220207020308012f02]⟩,⟨2,0xc551fc1fafbd4a,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f0201310207020306]⟩,⟨2,0xa850114d46cc60,0x1001010100021,[.raw 2 0x1f777fd 21 0x1360222040534053302210220021d021802100a0f]⟩,⟨2,0x2acfe8f7f628b82,0x1001010200011,[.raw 2 0x1f77ff5 24 0x136022204012a012901280127012614214620141a01af11]⟩,⟨2,0x39c996fb587a04e,0x1001012000011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,0x16a558cb3ba6e4,0x1001001010021,[.raw 2 0x1f7ddfd 19 0x1330205341422021f021e021d021802100f0f]⟩,⟨2,0x3b6578408daa0,0x1101001010021,[.raw 2 0x177ddfd 29 0x132020a340f300f2f0a2c1e243c2202210220061e021a08180a032819]⟩,⟨2,0x3db35f0ec3ed386,0x111011000020,[.raw 2 0x3575fff 14 0x13702013302240222020302020a]⟩,⟨2,0x77bc6cfda4852,0x1021010001011,[.raw 2 0x1f77f75 30 0x12c02053705354631412f3c2e01290a24462226200e1d1a180e0f018219]⟩,⟨2,0x90f953d707b0e,0x1101012111001,[.raw 2 0x177757d 10 0x1310207020306012f02]⟩,⟨2,0x5a380a13164bbe,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110136022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10944.length) := [(0x5f5f74bfafc35f8,0,13),(0x10ac292c53a29724,0,15),(0xfeef7e3f97c53ac,0,29),(0x3a6ab92b93e0480,3,32),(0xf718600f954fe60,14,36),(0x56d6ea282f50e46,14,44),(0x2823d9584a94a3a,14,45),(0x299307bf8eb3a12,14,50),(0x41e9c17b0be058,15,24),(0x6b58a9c488af8ce,15,44),(0x2a71bf8a6e4e6de,15,45),(0xeee85c63f360d2,17,44),(0x4664ce0a060832,17,51),(0x2f48ad47fb69d0c,18,18),(0x1de56158d6d244c,18,32),(0x22821fa5f3f2e8,18,40),(0x5597a8340e9e458,18,47),(0x6d2e12289a77d1a,18,55),(0x11af8339a6b4374,22,50),(0xa8f693fa74f634,22,55),(0x23fddcbe2750f6c,24,24),(0x3b93ee2b0f45e3c,24,27),(0x37609503de0100,24,31),(0xa7edbe89e981e8,24,32),(0xe4e5f2d2b7f634,24,33),(0x3f80be8be42e78,24,38),(0xb694a33ffb0bdfe,24,46),(0x2a89326b91a93f2,24,47),(0x128a5aea4aa3594,24,52),(0x6eafacbde3d9d52,24,53),(0x9397aa328a35a74,25,34),(0xbef36dfc9c87e24,25,44),(0x11f0989db4679f2,25,49),(0x31780b9ef58cc14,25,51),(0x1d35794d3ce7f66c,26,34),(0x4b0c221523145bc,26,44),(0xb4eccb63f5a5174,26,51),(0x742800fb43c39e8,27,47),(0x488ba73c0c8495e,27,53),(0xf472e274744046,27,54),(0x541060deb660e0,28,51),(0x23ca72c8e3528b6,28,54),(0x15cae7e11aa30e8,29,46),(0xf566a91916be8e,29,53),(0x2f18f7773602d18,30,34),(0x26e0aba026bae18,30,44),(0x4ad5c41e86d334,30,49),(0x14a873eb9ef83f30,31,34),(0xe292cfc72e11ff4,31,44),(0x6559c40bafcf0ac,32,32),(0x2224123fec7f5c4,32,44),(0x7b986c6c2ae9900,32,55),(0x72a5c6219ca76f6,33,50),(0x30dc32df5720a0,33,51),(0x413b6eae46f381c,34,38),(0x5bead0373f7b9c,34,40),(0x2d7e0b823424d2,34,41),(0x11ad13b7d42688a,34,42),(0x3c77b49d4b12790,35,52),(0x4b7d91cb285a9b2,35,55),(0xc809410f952f9e,36,40),(0x414b34545ea9c6,36,42),(0x104675d0807441f,38,44),(0x50f52f31c6a3f6,38,47),(0xc3e688dd21fb2f,38,51),(0xf1c6bfd93297fe,39,51),(0x5f3040b3824c3c,40,47),(0x7cda9e0227fdc1,40,51),(0x3fae7aede97f39,41,51),(0x21961c7b58ecf7,42,54),(0x15192ee4a7d8278,44,46),(0x12457f51a8e40e82,45,45),(0xe928bd20dd5d6a1,46,46),(0xe140b65e05c3712,46,53),(0x3cd177b1c6e32df,48,54),(0x4b4f5e17cb23c36,49,55),(0x5734aa6b4c5d915,53,55)]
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
theorem conclusion : AffineWireTree.Solves t10944 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10944

namespace W113Vega13.C00.N10945
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10945
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10945.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x92b6269f5cc8fd2fd32,0x11012000011,[.raw 2 0x3d77ff5 25 0x13002053705360534053205310a2404200218021102100f15]⟩,⟨2,0x4d6a1be0ae2c8133556,0x21011000011,[.raw 2 0x3f75ff5 23 0x130020537053205310a2d0a2c0a2204200218040f0f13]⟩,⟨2,0x12230d268574472a6d0a,0x121011000011,[.raw 2 0x3775ff5 25 0x130020b040537053305310a2f0a2c0a2204200218040f0f13]⟩,⟨2,0x3075fd29c4e02886ee4,0x10101000120,[.raw 2 0x3dddfdf 12 0x12f02013202220207020308]⟩,⟨2,0x266bd6185205e994098,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013602220204020308]⟩,⟨2,0x65f61c8ee765d34ee4,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f0201310207020306]⟩,⟨2,0x32463f2c0ac6450551c,0x1001010200011,[.raw 2 0x1f77ff5 24 0x136022204012a012901280127012614214620141a01af11]⟩,⟨2,0xf774846f34d5853941c,0x1001010100021,[.raw 2 0x1f777fd 21 0x1360222040534053302210220021d021802100a0f]⟩,⟨2,0x137ebee52ee66b1e4fe,0x1101010100021,[.raw 2 0x17777fd 27 0x1360222020b0605340533052f052c0a240420021d021a02180a13]⟩,⟨2,0x7ed0ab0ece814d36c06,0x1001010111021,[.raw 2 0x1f7757d 12 0x13602220204020308012d02]⟩,⟨2,0x24ede9cdfb9cb5e51c6,0x1020100111100,[.raw 2 0x1fdf55f 25 0x537053305310a2f0a2c0a2204200218040f0f130130020b04]⟩,⟨2,0x1a515048d71d76e7e2c,0x1001001010021,[.raw 2 0x1f7ddfd 19 0x1330205341422021f021e021d021802100f0f]⟩,⟨2,0x62e3d47743ed04ad8c8,0x1101001010021,[.raw 2 0x177ddfd 29 0x132020a340f300f2f0a2c1e243c2202210220061e021a08180a032819]⟩,⟨2,0x804a12bd92b4e8f9ca6,0x1001010201011,[.raw 2 0x1f77f75 33 0x13602220203060f3105300a2f0a2e052d05240f220720031d01190518040f1919]⟩,⟨2,0x47ac8dd7cfedb293742,0x1101012111001,[.raw 2 0x177757d 10 0x1310207020306012f02]⟩,⟨2,0x49ebdfea3dd8a7e07c,0x110012001110,[.raw 2 0x35f7f57 42 0x1340205d53701c836193305bc3101fa3007b62f0b2a1d2803c22201be1d01c81902a21801c8120da41b]⟩,⟨2,0x1000c1ec064a66a7ebd2,0x1001012000011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,0x356e8d57cbe0a4690a4,0x1021010001011,[.raw 2 0x1f77f75 29 0x12c020f3105300a2f0a2e052d05240f220720031d01190518040f1919]⟩,⟨2,0x134732380a1349a4df6,0x10110101120,[.raw 2 0x3dd775f 29 0xa340f300f2f0a2c1e243c2202210220061e021a08180a032819013202]⟩,⟨2,0xc91702a3a2d4b279a8,0x1000100111102,[.raw 2 0x1fdf55f 8 0x137020130020b04]⟩,⟨2,0x5b7b9416ea72627ddfa,0x1100100111102,[.raw 2 0x17df55f 8 0x137020b04013002]⟩,⟨2,0x61e5441048578ea92e,0x1100100111120,[.raw 2 0x17df55f 27 0x5370a341932052f052d1424282202200618021014031417013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10945.length) := [(0x2329115bd922b949a86,3,38),(0x30fb5de7fb85e6858,3,39),(0xd359509a7a2ba057ae0,13,44),(0x30ab080d6c7bc933b9c,14,31),(0x136cdb2179ce3992a1c8,14,46),(0x1bebfe0556a9b14ccf22,14,55),(0x4a0c58ed49fc2c4eed32,15,44),(0x164e144f88da6773fc2,15,45),(0x237c0c4dfe091e70a2f0,15,55),(0x55dd5b1e0f7f134bea8,16,50),(0x21ef73ca31129ed11b32,16,55),(0x2c34cf7c4af8184cefc,17,18),(0xa8fd64bc7e75e2bb0f0,17,47),(0x1e91ce88ef2342fb944a,17,51),(0x13929f7efea21687610,18,18),(0x910b9fbc5ff65a24dd4,18,32),(0xa072a0fa674ea37eb4,19,24),(0x2fdb9cd2de57ddb215e,22,50),(0x39accfa4b5f0b54b9a4a,22,54),(0x745ed70783a65898544,23,24),(0x730d6a7342bbe82cf16,23,51),(0x1282c2e0269c8199ce48,24,25),(0x139b0ed8b4862e43f608,24,26),(0x66731d44dba7c6b8534,24,27),(0xb94e158d8483ac3ea24,24,28),(0xd4a73ed3c2e82c96b84,24,31),(0x1ade73ba297419a613a,24,42),(0xbd27c64c0d6f056cb0a,24,47),(0x272c6bdd1fb2333d2ec0,25,34),(0x56e9f3590b3db3813e52,25,44),(0x29f3687105b915f6b038,25,49),(0x8cef885a9609666229a,25,51),(0x3ead2452bb82e489ea88,26,34),(0xe1f55893bc3c38a5a38,26,44),(0xd46c3e7bf62d63098ee,26,49),(0xaaae718c867b638e2d0,26,50),(0x7eddf5a595ed0114014,27,27),(0xf154af403c81467f988,27,29),(0x16ce7c7f37bba9a789f6,27,54),(0x1485e0dd734204459e1e,28,54),(0x724388fcac7fdef88a,29,40),(0x1177562cd8e88f5dfeec,29,46),(0xebb6ae192523f38ad12,29,53),(0x126b91546407bba8bbde,29,54),(0x88a654e7a8b365096a,29,55),(0x59f59c2336c2e7beae70,30,34),(0x186c5c0533b5f39f3d6,30,49),(0x2926b2d30e76b1d66e86,31,44),(0x55473e0c9f0d8c36fd6,31,45),(0x1a073ae48105a0d1e674,32,32),(0x7a7bcf0de87f27b448,32,40),(0x1495cf682ac6c89a1b72,33,44),(0x3243627dc6aaeefb79ca,33,50),(0x213a21d1167446f78cca,33,55),(0xbdfc5d6e9eea301a096,34,38),(0x45724cf5f14995ab7fc,34,40),(0x15d0a6684a4fbc8b4b8,34,41),(0x8567307eb1dd0fd5438,34,42),(0x39045dd27ba6696e8e,38,44),(0xe36177e8a8a1af2f9b,38,47),(0xc3187501c1669eb66b,38,51),(0x1419c4dc1006d4530f3,38,54),(0x2e1b0fc7f6bfd61a038,39,52),(0x1c62dc394ff5e29e84c,39,54),(0x463e340d2da090b92c,40,44),(0x394e732b6c0171642ae,41,51),(0x3321810fefd76a9f99,42,45),(0x156a29b7bc19053c53c,42,47),(0x1934aafc7136d9ef23c,42,54),(0x8f800e43dbfebc61e38,47,47)]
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
theorem conclusion : AffineWireTree.Solves t10945 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10945

namespace W113Vega13.C00.N10946
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10946.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xad44770871dd012,0x21011000011,[.raw 2 0x3f75ff5 8 0x130020136020c04]⟩,⟨2,0x3c7cd1684f2ea2e,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013302220207020308]⟩,⟨2,0x4cbc06bd2cdb700,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f0201310207020306]⟩,⟨2,0xf291369ea03eee,0x1001010111021,[.raw 2 0x1f7757d 12 0x13302220207020308012d02]⟩,⟨2,0x2f415a2643d3ec2,0x1001001020011,[.raw 2 0x1f7dff5 8 0x133020136020704]⟩,⟨2,0x2a7d9ee311f461e,0x1001010110021,[.raw 2 0x1f775fd 12 0x1330222020706012d020304]⟩,⟨2,0xd2f002b59a7c76,0x1101012111001,[.raw 2 0x177757d 10 0x1310207020306012f02]⟩,⟨2,0x13d8897fb2178ea,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c020a350f3105300f2d05240f220720031d01190518040f1917]⟩,⟨2,0x29b3237ad795426,0x110012001110,[.raw 2 0x35f7f57 38 0x1340201c83302ac3102de2f032a072801962402de22141d0a1c64184617141202de0004a61b]⟩,⟨2,0x5191367aedd97a,0x1001011020011,[.raw 2 0x1f75ff5 8 0x133020704013602]⟩,⟨2,0x6dd6938e80c424,0x1021001000011,[.raw 2 0x1f7dff5 12 0x131012f012c060136020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10946.length) := [(0x14b51dd106ebbc2,3,38),(0x39272e315ebf202,3,40),(0x4bfeee1e08404b7e,9,48),(0x33de6bed3c3ddc2,13,51),(0xe71cd8e42d944,14,24),(0x4fe0531dd5efe4,14,34),(0xb5770ab6e4a11a8,14,36),(0x17736a8ed1dfa66,14,46),(0x15c7a5e0f31677c,14,50),(0x2b9834764412dc4,14,51),(0x260bf30fd0dbbed8,15,36),(0x11381b7fe69c6196,15,44),(0x4de06a489467848,15,49),(0xb7a4defed34e3be,15,53),(0x12bb32ae574c1f8e,15,54),(0x91345fa91ef2908,16,44),(0xa80aaad85847282,16,49),(0xba6a20e1c3f7c2,16,54),(0x23d690cabe35822,17,44),(0x4c045ae98cbbf32,17,52),(0x2cd1169b1c9e2c,18,40),(0x84243fe3ad24116,18,48),(0x3514823ba5e18,18,54),(0xf443979cf4cb078,21,34),(0x7afefee90c5d4e4,21,51),(0xc6da20d571dace2,22,50),(0xd90327692c8b74,24,24),(0x4c2757a92721a90,24,27),(0x5f2d9ca7f18b0ca,24,44),(0x4a5a296c3ab4bda,24,46),(0x36596908f8fb7e4,24,48),(0x1bc2209a86a0bda,24,52),(0x5e43a203bbf760e,24,53),(0x1c519c2c4d84b77c,25,34),(0xe7c8860b8ad41ee,25,44),(0x70fbc4d8c316382,25,49),(0x19d9012eea8d28c4,26,34),(0x3957e39bad4058e,26,44),(0x21d480d46d8f6de,26,46),(0x9566a6ce9d2c4a2,26,50),(0x34de1d0d8913f62,26,54),(0x2551eb863d0fb74,27,27),(0x4d001f6a343f8bc,27,34),(0x3db4f09aebe8f08,27,45),(0x65870055877d5c2,27,46),(0x10ad2b26b1f76aa,27,48),(0x774a38a1093ac6,29,48),(0x1567c121b8887436,29,49),(0x1f0b6c2b098c198,29,51),(0x812aef3f4fb340,29,53),(0x1216d7e4b7a9f3fc,31,44),(0x150b1c8a030b74d4,31,45),(0xa30e56dd6c12212,31,54),(0xdf53902892b4aa4,32,35),(0x6e6967f2210ab4c,32,49),(0xbaf5e7623ded53e,32,51),(0x6af54cd7c08b854,33,51),(0x86b54d4787b6546,33,53),(0x52ef24cad0fb6b0,34,38),(0x677ca3fe30f3d84,34,46),(0x332589290c3bf440,34,53),(0x824c86c954cf8,35,40),(0x390b5dc29ae97682,35,52),(0x3c1945c21272596,36,44),(0x1d5a522ddb910b18,36,47),(0x6623da46a4bd5c00,36,49),(0x449d787c1777b81e,36,54),(0x42939df9999fa7,38,51),(0x86d0a9fbee8207,39,51),(0x341faaf494a40d,40,47),(0x2e0dac27480c5a,40,49),(0x94631b79653c50,41,49),(0x68c7fb5ef570c6,42,47),(0x1f05b2023b2500e9,44,46),(0x89cc7ce2e5150c2,44,53),(0x113eb01eaabce918,47,47),(0x1f75cdcfc181f567,48,48),(0x1564f8faef39816,49,52),(0x76886e10687cef8,50,52),(0xeb427f199e63f55,51,51),(0x1686b33e8393f6ea,53,54)]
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
theorem conclusion : AffineWireTree.Solves t10946 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10946

namespace W113Vega13.C00.N10947
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10947
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10947.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x564f81ea89a513acc0396,0x12011000011,[.raw 2 0x3df5ff5 8 0x130020135020204]⟩,⟨2,0xef6dc58aded17c21008e,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013502]⟩,⟨2,0x2d6e846ffa97ac8aea058,0x110012000111,[.raw 2 0x35f7fd5 36 0x12e0204a63501af3402f73304d82f7d2c0728032704d8235020781801c8174612079d19]⟩,⟨2,0x1c8225b8d9f16b4b7d1f4,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013302220207020308]⟩,⟨2,0x9b931fc26b0b3e980828,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f0201310207020306]⟩,⟨2,0x14bc6870c51f30eaf2b6c,0x1001010110021,[.raw 2 0x1f775fd 12 0x1330222020706012d020304]⟩,⟨2,0x1dfe5d8915439c124e058,0x1001010111021,[.raw 2 0x1f7757d 12 0x13302220207020308012d02]⟩,⟨2,0x4a5c7129f442deb82642,0x1102100111100,[.raw 2 0x17df55f 8 0x135020204013002]⟩,⟨2,0x15e0b0b5787f764e72eb8,0x11011000021,[.raw 2 0x3d75ffd 16 0x130020135013401330224022202020c]⟩,⟨2,0x16cddd1dd86dfa58f0920,0x10211000011,[.raw 2 0x3df5ff5 10 0x1300224040135020204]⟩,⟨2,0x214b37edd386c0afded12,0x1001001010021,[.raw 2 0x1f7ddfd 19 0x1330205341422021f021e021d021802100f0f]⟩,⟨2,0x101c6069a5a049e06dcd8,0x1101001010021,[.raw 2 0x177ddfd 29 0x132020a340f300f2f0a2c1e243c2202210220061e021a08180a032819]⟩,⟨2,0x96e4f4ad8be571131c6a,0x1101200111100,[.raw 2 0x177f55f 10 0x1350202040130022404]⟩,⟨2,0x124f8a20f6c1fca4fe3c8,0x110012001110,[.raw 2 0x35f7f57 38 0x1340201c83302ac3102de2f032a072801962402de22141d0a1c64184617141202de0004a61b]⟩,⟨2,0xe6f3a0ce7186bbeb36fe,0x1101010111020,[.raw 2 0x177757f 16 0x13501340133022202070a012f020004]⟩,⟨2,0x6c91cf351892c4045b3a,0x1001102110001,[.raw 2 0x1f5f5fd 38 0x1c83302ac3102de2f032a072801962402de22141d0a1c64184617141202de0004a61b013402]⟩,⟨2,0x22f88df175828a885818,0x1100100111120,[.raw 2 0x17df55f 16 0x135013401330224022202020c013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10947.length) := [(0xf286a9624397b09d1adac,0,15),(0x2887733bd1faf24a7c962,0,41),(0xe179d38a0ad6d88fb610,13,24),(0xe45117542a975d5bfa14,14,24),(0x1abe39994c04b41b4c1b0,15,15),(0x651888c1c6fac3db555b8,15,44),(0x84ecc4767b36f16c09850,15,46),(0xcf2f63140c0dfdcd1486,16,46),(0x6c9198d0515b6aece818c,17,53),(0x1880ce2ddf16431969e70,18,32),(0x434f9b66b9cc9ab11cd6a,18,50),(0x13dac75ef50c974d37b04,18,52),(0xade66df2b4cf124e4f7f2,18,53),(0x137965793eee8a508b394,21,34),(0x2d94c9c0a3b18e45c16e,21,44),(0x78caf190a782e7212dd4,21,51),(0x47007e51a7cc54b473be2,22,44),(0x7baaa70319aadfc82bf74,22,52),(0xe108f0bd28fc5c437071c,23,34),(0x6c54890a5db4ba7075a8,23,47),(0x18397b5bb2c96e4d13148,24,24),(0x208e4f041146bbbfdbe8c,24,29),(0x724da5bc98888fac526,24,41),(0x1b96481d8709696f0c582,24,49),(0x464192c56c506f7ab0004,25,32),(0x15625eeb55074c59b69a7c,25,34),(0x15b0cc08a76852c1d92eac,25,44),(0x78257f7a9d088aa81e710,25,49),(0x328a4af0d276deae1a1ac,25,51),(0x105dea18d8c773cd06b8d0,26,34),(0x6cefb40a43fbcf2eaa304,26,46),(0x7289b01d43cb72da319ae,26,51),(0x70fa665c9c5941d80dce4,27,46),(0x24b54c7ec117a0021df68,28,35),(0x85b71ffe7c1784887c870,28,36),(0x125aa63f608bd0010efb4,28,51),(0x13bbcb04fdeb2dcd53628,28,52),(0xa8b0de872e8f7adac1eee,29,46),(0x5406871c0c6714fd580f6,29,47),(0x673f1e4114a26bf4dcd4e,29,49),(0x38db1d0ab2ab53de4015c,30,34),(0x4c2a856e78a186c7f5d70,30,35),(0x2bd37553f86f6741ddf4e,31,44),(0x3b7915d5c0c054f7294ec,31,45),(0x7f46f2a1a75679aec10e,31,53),(0x2338b3deb0c2b8361505c,32,32),(0x3911804bfdcde1446d9f4,32,35),(0x5a554a3bfb4f99c3653f0,32,36),(0xc50f32f1d2af6d658956,32,40),(0x150c9866e2b9308ae298c6,32,51),(0x6657444eb72aa2477b8a6,32,52),(0x32e3f4dfe7a9401f3fd8c,32,53),(0xa1e78c9a6bee3a2004636,33,44),(0x22f13c25b4eb5d54e5886,33,49),(0x18a2f17655fed2968e2b6,33,51),(0x494f658483c273f517e90,34,38),(0x1f9525251dab17046cc6c,34,41),(0x1658fee874bb45c172f0,35,40),(0xf641ec04c72fb2afd19c,36,40),(0x10d256307f8657ef3ac61,38,51),(0x983ef9e7ad05db686836,39,47),(0x20f9a8633c410b6498,40,40),(0x1235b6138f02c0df49be0,40,44),(0x8325fcc8fa4951d62bac,40,47),(0x172a835b52cf3f996b214,40,48),(0x875b38292e4651ac7fc0,40,51),(0x50f54a20a1196c49eee5,41,44),(0x6d237c89b6c221c587e9,41,47),(0x5906ead24cae813202ef,41,48),(0x11610178e0ebe284fa2e7,41,51),(0xce07c236abbc4f134c97,42,47),(0x28c6092c61d338a0193c,42,53),(0x27d404aeaa9d4b92a9cfc,44,46),(0x4de67fa1e267662266080,47,47),(0x18038806d28cd2b7c180c0,51,51)]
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
theorem conclusion : AffineWireTree.Solves t10947 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10947

namespace W113Vega13.C00.N10949
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10949
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10949.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3765f22fa768ca90d3bcb94,0x12011000011,[.raw 2 0x3df5ff5 14 0x1300201350134012d020b02030a]⟩,⟨2,0xa74d0b6bd6d53eed56f7e8c,0x112011000011,[.raw 2 0x35f5ff5 14 0x130020b0401350134012d020308]⟩,⟨2,0x2a9b730215f72ccf5540a44,0x11201000011,[.raw 2 0x3d7dff5 16 0x1340130012d02030801350224020b06]⟩,⟨2,0x76f3461d7801434605140c,0x110201000110,[.raw 2 0x35fdfd7 10 0x12d0201340207020306]⟩,⟨2,0x99152d49ec34458e2e9405a,0x110102000110,[.raw 2 0x35dffd7 14 0x12d02013501310130022402030a]⟩,⟨2,0x678834c7a46608f8f3a9c2c,0x1002100111100,[.raw 2 0x1fdf55f 14 0x1350134012d0203080130020b04]⟩,⟨2,0xf0f9460e84146148bce96f4,0x1001010110021,[.raw 2 0x1f775fd 12 0x1330222020706012d020304]⟩,⟨2,0x108b298c23cb6ba54ffb1e4,0x1002010111100,[.raw 2 0x1ff755f 14 0x1350201340130012d020b02030a]⟩,⟨2,0x71004044d0feb57efa68142,0x1001010111200,[.raw 2 0x1f7757f 8 0x13502012d020004]⟩,⟨2,0xa679db229386480c2d70f80,0x110211001110,[.raw 2 0x35f5f57 10 0x12d0207020306013402]⟩,⟨2,0xbe1905fbe3c55282621babc,0x110011000211,[.raw 2 0x35f5ff5 12 0x12e0201350134012d020308]⟩,⟨2,0x377e91fe1b8e6dd27da53d6,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004012d02]⟩,⟨2,0x156bf7bb87e120d7ebef962,0x10211001011,[.raw 2 0x3df5f75 16 0x130022402030601350134012d020b08]⟩,⟨2,0x74b7b38a1efdc4348fcada,0x2111001000011,[.raw 2 0x357dff5 12 0x131012d012c060135022404]⟩,⟨2,0x25682e37839cc0e649b1b94,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224040130020b04]⟩,⟨2,0x758eba3ed128178a8ee7d7a,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020b06013002]⟩,⟨2,0x50e33ce42d3b1ec682137ac,0x1001001010021,[.raw 2 0x1f7ddfd 12 0x13302012d02220207020308]⟩,⟨2,0xb954ca1b80ce78eb0fe5dba,0x1101001010021,[.raw 2 0x177ddfd 12 0x13202012f02220207020308]⟩,⟨2,0x26e3e42d41d8e6836be1404,0x1021010001011,[.raw 2 0x1f77f75 29 0x12c0205350f340a310a300f2e192d0a220e20021d04190418060f2819]⟩,⟨2,0xa2f319daf1cdba89c06794,0x1001100111002,[.raw 2 0x1f5f57f 8 0x134020304012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10949.length) := [(0x4567652ce2ba6b305e1b604,3,38),(0x149c851f4c29e5ebcb13aa2,3,39),(0x1aa3743ba8e59198d51c73ec,13,44),(0xfdb515fb8d11ac2839f07e6,13,49),(0x1796bfc569f23ea39dce2c8c,13,51),(0x22541e8d398f3ae69fa7a908,13,52),(0x44dbcaf9685e184d7f36a98,15,15),(0x1036ec91f41bd79ccf86581c,15,33),(0xa1e87833f3a9a1a65a062,15,40),(0x1e8433a5840608d963f68ace,15,44),(0x179967f93f7a241dbd3ff0a,16,46),(0x53edbcc2f189cafccdf85ee,19,50),(0xebc412edb3da645e1600b5a,21,44),(0x5f01e083d6805f357bb04f6,21,51),(0x809a2cc325a02c95f770d84,22,46),(0x1c569cf73d30dba9c6c1b54,22,51),(0x165856a5891ee52ae1de35b0,23,34),(0x44f53e3cf86175744fafda0,23,47),(0x10787a72654242f949d6c20a,23,52),(0x933f89c7819d219d1a9fd3c,24,24),(0x11aef02f34f1ac4a72ec9f6,24,39),(0xd8d9863145ebfbdb66196,24,40),(0x47d6ced876c4d200576bf906,24,52),(0xc4e77cdd38382fafd355170,25,32),(0xe54ba08354fb5b1b725b5ac,25,34),(0x106243cd233e5ccfa6f12fb8,25,35),(0x1a6975025862fe2c63c88a36,25,44),(0x9b75d64d4c16392e9194b66,25,53),(0x3044b4293298b8f7dea73738,26,34),(0x152acbd98ccf0e6d8de2db9c,26,35),(0x22c2a1844195ca607d46d522,26,44),(0x140b6b138dc0202c3aaad1b6,26,51),(0x15497790e75dbb7f25c09c50,27,36),(0x41e43a13f8b38f0e0ae9cce,27,47),(0x20792bd28e6371e49ec5d400,28,36),(0x20792bd28e6371e49ec5d400,29,49),(0xe479dbc3cd44fe71493a0ce,29,51),(0x80596e904efce98549667b0,31,31),(0x300895b0dbd59e4056c09eb8,31,34),(0xa351ae1560a2664f23f4,31,42),(0x37fde1d72d373484f72c1830,31,44),(0x303ee10ecb097c5ab4d7b2d4,31,45),(0x751c36f1141076efbc52b92,31,46),(0x3565487cd8ff8bae535694e,31,52),(0x1a7108fd1108e3b662f236,32,39),(0x1431e10c45ef2f04e2a3718,32,40),(0x1def6f124acbf1af1ad2c2e6,32,50),(0x8238da0a37816844661797e,32,51),(0x22776c4fcfb1610daf10530c,33,49),(0x126551d397b7e52b76b52de0,33,52),(0xfc61e3c835d5997f1592ccc,34,38),(0x9257f8c73166869f8004af4,34,42),(0xbeee8687344d35e0abb762,35,38),(0x175d627f047e54b6179f4a2,35,39),(0xe41eecaa63e416b90eb4d1e,35,41),(0x33943e3396aba3ccf26bd4e,36,40),(0xeabf0e62524ffe724f9ce0,36,42),(0x1429044065c3d015433663b,38,44),(0x131c91e2cf02d94636b7469,38,51),(0x2885e4e8f43e79d5c9b9213,39,45),(0x1bcd3fe4c7e44d45c9cac2c,39,47),(0x204a662ad6518365e2ffd1d,39,48),(0x257102f3a3ce3d6b8c46a99,39,53),(0xc7c6447382595c9198e7e,40,40),(0x4404dc968b7881143cfc21f,40,48),(0x12b5bb74075f5107e99d35f,41,44),(0x2024de7bcb1c6b43760c0f2,41,51),(0x30785ebbbdfc59073c6c16e,42,46),(0x1e204b2af0728089e124d26,42,47),(0xa84509bf787bd5e31cfe4e,42,48),(0xb947b762cc3b6fec6e0737b,47,47),(0x4996e2cc8795d2406a913280,48,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 116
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
theorem conclusion : AffineWireTree.Solves t10949 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10949

namespace W113Vega13.C00.N10951
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10951.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3343d7f3366,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x2b3a7e9970,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f0201310207020306]⟩,⟨2,0x19bf7299476,0x10101000120,[.raw 2 0x3dddfdf 12 0x12f02013202220207020308]⟩,⟨2,0x1ada4fad24,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013302220207020308]⟩,⟨2,0xc21d1cc252,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c020a34053105300a2e0f2d0a220a2002190418020f020d1917]⟩,⟨2,0x11d1f06e0be,0x1121010001011,[.raw 2 0x1777f75 27 0x12c020b040f3405330a300f2f0a2e0a230a2002190418040f1915]⟩,⟨2,0x3b34800f3ac,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x3cb0662724c,0x1001012000011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,0x702cb802b2,0x1101012000011,[.raw 2 0x1777ff5 31 0x136020b040a3405330a301e2f052e0f2c0a231c20081a02180817040f3719]⟩,⟨2,0x16b8ef22a00,0x110012000111,[.raw 2 0x35f7fd5 19 0x12e020a3605350532052c0a2206200418050f]⟩,⟨2,0x144d1aca9e,0x1001002010011,[.raw 2 0x1f7fdf5 21 0x1330205360a35052e052c0a23042006180a0b0511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10951.length) := [(0x123817b0ce88,2,15),(0x137e8f1507e0,3,15),(0x33722b80270,3,35),(0x63712e4620,3,40),(0x23274bbc6c50,3,49),(0x3bac5d8845ce,3,53),(0x1a868f6cea1e,7,52),(0x172b177b8050,9,15),(0x673ca345640,11,14),(0xa9c2064f8b8,11,24),(0xcf61073a60,11,26),(0x625fae0ae54,11,33),(0x1712856cc6e,11,38),(0x6232d040000,13,34),(0x6aa346b0866,13,44),(0x142d905d18b8,14,34),(0x10ce77b70358,14,54),(0x5132d32130c,15,44),(0x67500699dc8,15,54),(0x244c595bd64,16,51),(0x3103ce2a21c,18,35),(0x61883b7c7de,18,48),(0x322a221b48,22,54),(0x5dde888954,24,38),(0xb3382963334,24,44),(0x5389a65db14,24,45),(0x8b38e1d122c,24,48),(0x2eee73cfcc,24,49),(0x109c92ecc856,24,54),(0x28dbdc66c70,25,54),(0x6d6c73a060c,26,35),(0x5cc855b6100,26,44),(0x5b9811d8554,26,45),(0x10055bce0ca,26,50),(0x309540a6440,27,45),(0x1267628afc6,28,48),(0x3922836abd8,28,51),(0x1ec91a43204,29,34),(0xb182b732834,29,35),(0x24a4100d600,29,45),(0x59128a33cfc,29,47),(0x7b17805778e,29,48),(0x4952a083874,29,49),(0x135217a4591c,30,35),(0x3dcac5bcf3e,30,44),(0x53afb632398,31,35),(0x2dadb2db73a,31,47),(0x3a9e15b1eca,32,48),(0x341234d783c,32,51),(0x8309ee02898,33,35),(0x64b58e9e22,33,45),(0xacb5b644f48,33,53),(0x5e38bc39f2,34,38),(0xc33bf290c6,34,41),(0x1420c5210814,34,46),(0x31ae5dfe8c0,34,47),(0x1e8287a43634,34,49),(0x158a354171f0,34,52),(0x6365d4f919e,34,54),(0xb8530121950,35,44),(0xcde62be766e,35,51),(0x49cc901166,39,48),(0x309c693d17,39,51),(0x3982e561b4,40,50),(0x684fc38413,40,51),(0x55bbb9e7ceb,44,44),(0xfd091994dfc,44,46),(0x8179d38c45,44,47),(0x8b269baf459,44,51),(0xf30720bcf41,44,54),(0x1260ccf3811e,46,46),(0x4c023ddec6b,46,53),(0xb0c94df90e3,46,54),(0x479440646ce,47,53),(0x6da09e6fe12,48,48),(0x4de7a8024d0,48,49),(0x76484729139,50,50),(0x137deed6eed8,50,51),(0xd45db202da2,53,53),(0xd3cac3f13f3,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 67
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
theorem conclusion : AffineWireTree.Solves t10951 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10951

namespace W113Vega13.C00.N10952
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10952.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xb651a64c4f0671ae8bc,0x21011000011,[.raw 2 0x3f75ff5 8 0x130020136020c04]⟩,⟨2,0xe88c5fe78dc383ab178,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x279b6ba172126495f54,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013302220207020308]⟩,⟨2,0x195d58240f87e3c7998,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f0201310207020306]⟩,⟨2,0x7813e9d1da9db2e06dc,0x120101000011,[.raw 2 0x37ddff5 23 0x13502053605330530052c0a2302200418020f020e0a13]⟩,⟨2,0xf5ce28d8d4b004d748,0x1001010110021,[.raw 2 0x1f775fd 12 0x1330222020706012d020304]⟩,⟨2,0x4da504485991d97c20c,0x1101010110021,[.raw 2 0x17775fd 12 0x1320222020706012f020304]⟩,⟨2,0x32b0cbbd80bf79cb420,0x1001210111001,[.raw 2 0x1f7757d 10 0x1340207020306012d02]⟩,⟨2,0xf4e1ead5a33ab222a8,0x1120100111100,[.raw 2 0x17df55f 8 0x136020c04013002]⟩,⟨2,0x1787ec4ef2bd5bc55e,0x1001001020011,[.raw 2 0x1f7dff5 8 0x133020136020704]⟩,⟨2,0x671893a9de7d86dc0a,0x1101001010021,[.raw 2 0x177ddfd 12 0x13202012f02220207020308]⟩,⟨2,0x1aba34486df24a17c6c,0x1021010111100,[.raw 2 0x1f7755f 23 0x53605330530052c0a2302200418020f020e0a13013502]⟩,⟨2,0x14fafe33340065fd5f4,0x110211001110,[.raw 2 0x35f5f57 10 0x12d0207020306013402]⟩,⟨2,0x87ae27ba8e972f2ba8,0x110110121100,[.raw 2 0x35d775f 8 0x136020704013302]⟩,⟨2,0x18154f89f40dacf51e0,0x10110101120,[.raw 2 0x3dd775f 12 0x12f02220207020308013202]⟩,⟨2,0x7e9d0eaddf9b9b64c44,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020134020304]⟩,⟨2,0x1f99ce4d097f1805690,0x110110101120,[.raw 2 0x35d775f 12 0x12d02220207020308013302]⟩,⟨2,0x80a74dd766163155ef8,0x1001011020011,[.raw 2 0x1f75ff5 8 0x133020704013602]⟩,⟨2,0x1a213aece9a2869d24c,0x1001100111002,[.raw 2 0x1f5f57f 8 0x134020304012e02]⟩,⟨2,0x3a9f8e2f61b9dbd99d8,0x1021010001011,[.raw 2 0x1f77f75 25 0x12c020536053405310530052e0a2d042002190218020f0f15]⟩,⟨2,0x50d9d49fbed5829f44,0x1121010001011,[.raw 2 0x1777f75 27 0x12c020b040f3405330a300f2f0a2e0a230a2002190418040f1915]⟩,⟨2,0x7a44c9724dd7dcb0420,0x1021001000011,[.raw 2 0x1f7dff5 12 0x131012f012c060136020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10952.length) := [(0x88445567c8d334776f4,3,38),(0x12ba482d44465a2b688,3,39),(0xb862b6f01d2d04cece8,3,40),(0x7ef2e98c7d58feba10,11,21),(0xe9b0e60f5b5076f1be,11,42),(0x1e0933a23bcb5f06468c,13,51),(0xdcedc7867d81d31a4dc,14,46),(0x46d08a953b69c805330,14,50),(0x1053b27d5645653e4a0,15,15),(0x218db0f1ea1cfb2f3a1a,15,44),(0x1d8d178c1904bfece4f8,15,46),(0x1970a9da1d1dff37d118,15,52),(0xe9bc270fe199841b97c,15,54),(0xcb991ea224572d3d756,16,44),(0xab492176df19c51658a,17,50),(0x24ec5096d226dce2248,18,47),(0xd90d2d5c3ddff68ca08,18,48),(0x15dd51a036b1f0c3d3a,18,51),(0x25111035ed559913990,19,47),(0xde4b221018e4af9f8ea,21,44),(0x1aa9907df2ae5b71830,21,50),(0x2995c6e2f7a116796a4,22,46),(0x1890ca242ce73ada2100,22,50),(0x33e31c13fc470e920bd8,23,34),(0x52e6c4ff11dfd967a8e,23,44),(0x262f9027f6d72bd1590,23,53),(0x130555d320715548398,24,24),(0x2fe43b1c472cf5a218c,24,38),(0x14eab0e63740b57beecc,24,48),(0x1614204183b1d1b0df78,25,34),(0xbfab5adb71a2ccc314a,25,44),(0x5d970b128912fd5f388,25,49),(0x3542699555fb60295388,26,35),(0xee5ac9135b48ea36ca4,26,44),(0xa0ddb5deec09de6e8d8,26,45),(0x1432dacd7721b35eb1b4,26,46),(0x1d9ac2328ceb1696e98,26,49),(0x2722985f7cc0a4a21fc0,27,48),(0x54fe386a19c193faf00,28,35),(0xd274793d9e77661fb9c,28,51),(0x10d72b9b02102644098,28,53),(0x5e04f22a117b2805738,29,35),(0x19bced182428d123b78,29,47),(0x150ad41514101d633b08,29,49),(0x13587ff7e2ba2d2c0ee0,30,35),(0xe3296886efb97a18fb8,31,44),(0x1a50f581c1356464ac48,31,45),(0x10bfac8f2538d0f7ffb8,32,32),(0x22231831046aba30e230,33,35),(0xa61d6e75b4a13019d60,33,44),(0x198a66b90250596eb990,33,50),(0x14fb1604e9cd86e89988,33,53),(0x74dc17a6c31911edda4,34,38),(0x31b7c38e38a312d4518,35,39),(0x4043c1fcfc4c95ab878,35,41),(0x788d9adb2ca85a3cdd44,36,54),(0x253f4ff159327c72dc8,38,52),(0x1c6a5bf8257aac606c6,38,53),(0x5d58f87d3a0ce48dff,39,45),(0x2871cac03aadfbc5b8f,39,47),(0xc1849fec0e280cff40,39,48),(0x183660a6cf9ffaeb213,39,50),(0x799a6c87f6f4f82acc,40,47),(0x41a3f182548aff9747,40,51),(0xd96cbb13b78b6f01c,40,52),(0x12bfb9a9482c995d86c,40,53),(0x10ba4ea87f2b7157186,41,49),(0xdc9362df05f6d42de6e,46,52),(0x846083e5face5fc4f2f8,46,54),(0x322da33b5ea0af616a1a,48,48)]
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
theorem conclusion : AffineWireTree.Solves t10952 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10952

namespace W113Vega13.C00.N10954
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10954.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1873760568ec9ba16,0x110101000120,[.raw 2 0x35ddfdf 16 0x12d020134013201300224022202030c]⟩,⟨2,0x661dbf055235d18f2,0x11021000011,[.raw 2 0x3d7dff5 12 0x13002013401330132022408]⟩,⟨2,0x1986c0be9379c33e2,0x11012000011,[.raw 2 0x3d77ff5 14 0x1300201340131012d022402030a]⟩,⟨2,0x3041d71dd0986d374,0x110101000210,[.raw 2 0x35ddff7 8 0x12d020134020004]⟩,⟨2,0x4d55b3f61a9e994c2,0x110101000211,[.raw 2 0x35ddff5 8 0x12d020004013402]⟩,⟨2,0x1be0f9816c1df61d6,0x110121000011,[.raw 2 0x35ddff5 12 0x13301320130022408013402]⟩,⟨2,0x3d3e72edd5be0c24e,0x1001010111200,[.raw 2 0x1f7757f 8 0x13402012d020004]⟩,⟨2,0x49d29dd40a1070b6,0x1001010111021,[.raw 2 0x1f7757d 16 0x134013201300224022202030c012d02]⟩,⟨2,0x1098a00f8b377995c,0x1001010111201,[.raw 2 0x1f7757d 8 0x134020004012d02]⟩,⟨2,0x3a92969b3546bdf58,0x1001010110021,[.raw 2 0x1f775fd 16 0x13401320130022402220a012d020304]⟩,⟨2,0x9d4d130b65af1da0,0x110101001120,[.raw 2 0x35ddf5f 16 0x12d020304013401320130022402220a]⟩,⟨2,0x2a6e907cc1e059b9e,0x1001012111001,[.raw 2 0x1f7757d 14 0x13401310130022402030a012d02]⟩,⟨2,0x17be13f0ad0403434,0x1100120111100,[.raw 2 0x17df55f 12 0x13401330132022408013002]⟩,⟨2,0xf15b6a991009cda,0x2101001010011,[.raw 2 0x377ddf5 16 0x13202013401330131012f012c02240c]⟩,⟨2,0x224fe48512c62c2aa,0x110110201100,[.raw 2 0x35d7f5f 23 0x13302053205310a2f052c0a220220021a041902120f13]⟩,⟨2,0xb1a0ba5b0726d072,0x1101002010011,[.raw 2 0x177fdf5 18 0x132020134013301310130012f022402030e]⟩,⟨2,0x382e1f28d5a17d552,0x1101001010021,[.raw 2 0x177ddfd 21 0x13202013401330130012f02240222020302010211]⟩,⟨2,0x272703a90281f476a,0x2111001000011,[.raw 2 0x357dff5 12 0x131012d012c060134022404]⟩,⟨2,0xbfc7e29dd9f416c4,0x110101200011,[.raw 2 0x35ddff5 23 0xf30052e142d052c28241e231e22021d08121913013402]⟩,⟨2,0x21c76398e004132f6,0x110102001110,[.raw 2 0x35dff57 14 0x12d020304013401310130022408]⟩,⟨2,0x30cc6561965a92e2,0x1021010001011,[.raw 2 0x1f77f75 25 0x12c0205330f310f2f0a2e0a220620041d02190418040f1915]⟩,⟨2,0xa016756c896567fe,0x2111010001011,[.raw 2 0x3577f75 16 0x1330132012c0601340131012f022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10954.length) := [(0x17b49e3692461a7290,0,15),(0x500aaea06a040fc306,0,46),(0x33ed95f4a2e3c22cb6,12,44),(0xfbbda55fff9d8cc38,14,36),(0x1a716c01b5b9385a,14,44),(0x23bedb5fc13074d6c,15,32),(0x20a64caebd56aea4b8,15,34),(0xa9b7c22cf0b086c6c,15,36),(0x1d556fc3320f3251b8,15,44),(0xf769e14d3a923e64,15,47),(0x21dc529902e3b5e30,16,47),(0xaf64be05b0c82eecc,17,50),(0x1b26b0610e97fb170,18,18),(0x2c4d462bc0a85fca,18,40),(0x18261d8df36117e240,18,48),(0x5baa0d7775644fa06,18,51),(0xb6e6c71ebd28fe754,22,50),(0x486c5ac1099f66278,23,34),(0x676836d68192dcb54,23,44),(0xd667aa265a179bcc8,23,47),(0x1143fafed3c8c4f6e,23,49),(0x1785438390deb9da2,23,51),(0xb41f27843738d9cd0,24,24),(0x852d191d295ba33a,24,45),(0x1298e706b6a67c37ce,24,49),(0x227a91d136f48b4414,25,35),(0x1418d5bc9a9e4a90aa,25,44),(0x8a2674b4c1dd8dad0,26,35),(0xc371e3f2d84407cc8,26,44),(0xef69de77f1b089a56,26,49),(0xb5fca3d40294b6f0,26,52),(0x2cb7149e189ffc5820,28,36),(0x6a5775b5232d81d70,29,35),(0xcd028ef21d7a85730,29,36),(0x5102dc3629dc4bf84,29,46),(0x14a037bf8debd88d38,29,49),(0x1253633680214f43ea,29,52),(0x9fc37c83c7690d7c,30,35),(0xf38ed2862a11632e2,31,44),(0x1728babc7b519b1f94,31,45),(0x107c52cafe77b7f3ac,31,49),(0x123a09f227b5553064,31,51),(0x8615365f5ae52e858,32,32),(0x9e349eddc4a2fa288,32,35),(0x65853440d3c0f942c,32,36),(0xf8791eaffe73bb21c,32,44),(0x11a95ba69867b77192,32,50),(0xef4e99c53d9aec26e,33,44),(0x2e6327ac5bd06294e,33,46),(0x5ca1648a54ec9588e,33,47),(0xc1aad29ad2a305e42,33,49),(0x713015cabb82a7f02,33,50),(0xa70154c0e7af9e66,34,38),(0x2c24f6b9ccdb313cca,34,46),(0x9a1ae3e25d20b2446a,34,52),(0x21cc5b8aa666131ce,35,39),(0x152f3dfb2a6dd88d84,36,49),(0x1bf96681cfc4f6b21,39,48),(0xee4de3232543181e,39,51),(0xf3d863cd0771fb,40,40),(0xca536fe7c009eee3,41,47),(0x372433310ba3794d7,41,49),(0x12a86e6c84c2e202e,42,47),(0x69df3afc4bb4e0bc,42,51),(0xd4660e328ac74c4c8,44,46),(0x3283a0c005a0875c5,44,49),(0x8fe0e4b27824c67f1,44,52),(0xebb15af29806d654f,47,47),(0x3aa6b1c50647c3539d,48,48),(0x24ba56e25267c0766,51,51)]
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
theorem conclusion : AffineWireTree.Solves t10954 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10954

namespace W113Vega13.C00.N10957
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10957
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10957.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1ae9e2214c2764fdedac,0x110101000021,[.raw 2 0x35ddffd 29 0x134020a350a32052f052c0a230a220220021d041a0219081802101419]⟩,⟨2,0x214cdf68978cd9a7d240,0x110101000120,[.raw 2 0x35ddfdf 14 0x12d02013601320130022202030a]⟩,⟨2,0x103aa93d3a60390c1471a,0x110201000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x2670cf04c00622ad1094,0x11021000011,[.raw 2 0x3d7dff5 8 0x130020136020b04]⟩,⟨2,0x45b300df55213346030c,0x11012000011,[.raw 2 0x3d77ff5 12 0x1300201360131012d020308]⟩,⟨2,0x3f9708347582fd94a99a,0x2111001000011,[.raw 2 0x357dff5 10 0x131012d012c06013602]⟩,⟨2,0x49a30f2c7fa31d4656c8,0x1001010110021,[.raw 2 0x1f775fd 14 0x13601320130022208012d020304]⟩,⟨2,0x1e36d570e02c8778dcda,0x1000210111100,[.raw 2 0x1ff755f 8 0x136020134020904]⟩,⟨2,0x1a0cf641f6a9d581c232,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136020130020b04]⟩,⟨2,0xbee34b14d0639b9d7a2,0x1100120111100,[.raw 2 0x17df55f 8 0x136020b04013002]⟩,⟨2,0x27d111155d48dde2ea8a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0xef8091f4aed63bde6a4,0x1001010111120,[.raw 2 0x1f7755f 29 0xa350a32052f052c0a230a220220021d041a0219081802101419013402]⟩,⟨2,0x29d6c103e27b9c97bc00,0x1001012111001,[.raw 2 0x1f7757d 12 0x13601310130020308012d02]⟩,⟨2,0x14ced7c48237a56c636,0x110012001110,[.raw 2 0x35f7f57 23 0x1350214310f2f052c0a240a22021d041804170a001413]⟩,⟨2,0x1c05250c3d6ed55707fa,0x110101001120,[.raw 2 0x35ddf5f 14 0x12d020304013601320130022208]⟩,⟨2,0xab7619fd8c0f16ec794,0x1001010111021,[.raw 2 0x1f7757d 14 0x13601320130022202030a012d02]⟩,⟨2,0x3772ee35ea47c119fb7e,0x110110201100,[.raw 2 0x35d7f5f 23 0x13302053205310a2f052c0a220220021a041902120f13]⟩,⟨2,0x2ca63baea22f6570f582,0x1101001010021,[.raw 2 0x177ddfd 27 0x13202053605350a300a2f052c0a2428220221041e04180a031917]⟩,⟨2,0x172d7759708fb2fa4aca,0x2011010001011,[.raw 2 0x3d77f75 10 0x12c0201360131012d06]⟩,⟨2,0xdc4e123f96e7a052ecc,0x1021010001011,[.raw 2 0x1f77f75 25 0x12c0205330f310f2f0a2e0a220620041d02190418040f1915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10957.length) := [(0x497f1a4ded4cafc9e464,0,15),(0xb25f6ed0d39ea0f4b14a,14,46),(0x11d0e29920a2e57f3ff8,15,15),(0x25a1eaeb79ba22d28a2c,15,32),(0x788717c025f58f3be1ec,15,33),(0x5c5b7d7f6f127c25cd28,15,34),(0x261ec55fb9b3817cc0c04,15,44),(0x7da3525acc3485205734,16,44),(0x164a2251059a0a7256a,18,38),(0x2288e0baf95b16d627b4,18,49),(0xa9c3d0de77499dfdd9a2,19,47),(0x2a41bb0eb016cf2e8472,19,49),(0x559df9783cc91f46b61e,20,47),(0x4d09d6056ace9788b726,20,49),(0x876c9af4c879f4f4bbe4,21,44),(0x229f07a369e0a06cae24,21,47),(0xa473dc1080f9720f49d8,22,46),(0x10a4297611d72d3fbfbe,22,50),(0x108f3f5b953194a6d343c,22,53),(0x111f450584c4dca94109c,23,44),(0x1cf01a75123e0d71bdfe,23,45),(0x6c9b737c177ad600bc38,23,47),(0xbc9f54883ae139a7d152,23,48),(0xb10e12aa8caff99c38be,23,49),(0x52110c70b4f278976d14,24,24),(0x2f39aad7fd71bf23d398,24,38),(0x17fe5cc0a48bac897c4,24,39),(0x5d1cdc1993f2112c59d2,24,48),(0x160ac5dc438e8ef567fc,25,32),(0x9ca9bd8a07aeede91a10,25,35),(0x13f5c00689786249c67b4,25,44),(0x16417c0c0f0c703a85c0,26,35),(0x63552fd660ecfc46b5dc,26,47),(0x251e8b9204bc551604a32,26,49),(0x1d4cb5e42029d609cddc,26,53),(0x7b8a940a3f647bb645e,27,49),(0x125a3adc4532c32ee2814,27,52),(0x17e846de50a334eb2d58,28,49),(0x2f461f1ffff8a4152290,28,50),(0x10788e018adec6ac4cb90,28,53),(0x6de6749e01ee5993bd6c,29,47),(0x3132b5e82e4318e768ba,29,49),(0xce22f054c1e2e4eb86d2,29,52),(0x4a6bcc5e7a8ad6713a10,31,45),(0x36dd5a6a5576714a1f9e,31,51),(0x2e729b87f2da02793838,32,32),(0x39124e5c1b1233e1eb90,32,33),(0x229d9a016ef79be12e6,32,40),(0x1366653bd1e363de357ca,32,54),(0x104c6cebd4610a33d4bd4,33,35),(0x1c303d055d8549fdf0290,33,44),(0x630f9e8c30d2b94e6916,33,47),(0x22dfae6ed60473476a55e,33,49),(0x886bb2177ba5977724e8,33,50),(0x2589e83916133d37ed54e,33,52),(0x81963d3de1a98c527e2,34,40),(0x1b0c8811a8296824fbb02,34,54),(0xdecceca70cfc7266d6c,35,40),(0x64edd091fd301d3def14,35,41),(0x2ad2307eff02d498a7d8,38,49),(0x34a63436af075ffc4a94,38,52),(0x6dc0c259df4e0deab02,39,48),(0xc0bd3d47a350ef1e50a,39,49),(0xf4b180cae181dc4d549,39,53),(0xe5ec33fee2e6b7ea3e,40,44),(0x375f84d97671391c0,40,48),(0x714648ea96254d81e90,40,51),(0x2db744b49580ef8881c6,41,49),(0x3fb4886cf925b2384f4,42,47),(0x1762b41d706a49dc67a1,42,51),(0x10a53e3c5e632830b78d7,48,48),(0x13754ff52e44ad02bd863,53,53)]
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
theorem conclusion : AffineWireTree.Solves t10957 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10957

namespace W113Vega13.C00.N10958
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10958
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10958.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4029207bfa24b210564,0x110201000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x2d4a899d3f2dc0e9e0,0x1001001210011,[.raw 2 0x1f7ddf5 23 0x53205310a2f052c0a220220021a041902120f13013302]⟩,⟨2,0xfa25ff105b0f526d8ac,0x112001000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x18eb825690c04401906,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013302]⟩,⟨2,0x994ac9afeae700ce4c,0x1102001010011,[.raw 2 0x17fddf5 19 0x1320205360a330530052f021c061802160f0f]⟩,⟨2,0xa212240aedc2a6dfa4,0x1101001010021,[.raw 2 0x177ddfd 29 0x132020a350f300f2f0a2c1e243c2202210220061e021a08180a032819]⟩,⟨2,0x915ad2de312f352ac5a,0x120101000011,[.raw 2 0x37ddff5 25 0x1340205360531052f052e0a2c0a2302200618020f0a040a15]⟩,⟨2,0x2e32b4566cad89427c,0x111002000011,[.raw 2 0x357fff5 27 0x136020f3514310a2f052e0a2c28240420021a02190a1802171417]⟩,⟨2,0x1b5a750ccecf878a436,0x1021010111100,[.raw 2 0x1f7755f 25 0x5360531052f052e0a2c0a2302200618020f0a040a15013402]⟩,⟨2,0x24b994a46f45222bd7a,0x12110101100,[.raw 2 0x3dd775f 19 0x5360a330530052f021c061802160f0f013202]⟩,⟨2,0x26202f74135b74dca92,0x110012001110,[.raw 2 0x35f7f57 23 0x1350214310f2f052c0a240a22021d041804170a001413]⟩,⟨2,0x60ed0c6b93678daa52,0x210110101100,[.raw 2 0x3dd775f 6 0x13302013202]⟩,⟨2,0xd32438dca8a1c7df7e,0x110110201100,[.raw 2 0x35d7f5f 23 0x13302053205310a2f052c0a220220021a041902120f13]⟩,⟨2,0x5760cc987f4adb2798,0x10110101120,[.raw 2 0x3dd775f 29 0xa350f300f2f0a2c1e243c2202210220061e021a08180a032819013202]⟩,⟨2,0x48281ed89567a83471c,0x110011001120,[.raw 2 0x35f5f5f 29 0x135020a340a320a310f2f0a2c14242822041d041a0219081802121919]⟩,⟨2,0xcc38f0689d1848914e,0x11010200110,[.raw 2 0x3d77fd7 27 0xa36053505300a2f052e0a231e220818020d0f1301310224020306]⟩,⟨2,0x38d8622cda79b47f78,0x120101100100,[.raw 2 0x37dd7df 12 0x1330131012f06012c020404]⟩,⟨2,0x1137680949ef448069c,0x1021010001011,[.raw 2 0x1f77f75 25 0x12c0205330f310f2f0a2e0a220620041d02190418040f1915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10958.length) := [(0x2470a6ce216f0103570,3,38),(0x10a8e850dff1fe953e0,4,40),(0x22bfc74df3f0f540674,13,33),(0x1fd6d8bd90d79704cb8,13,44),(0x87dbcfa53d7726091d8,13,50),(0x1ee7667b080cf6803d4,14,26),(0x7657ddfbc13cb6a5684,14,44),(0x298c3a389c03e9936f0,15,33),(0x1e5b0c57d8f04ce1a,15,40),(0x33cc8b1724ff7b14ae0,15,44),(0x90b88c70ca8bc570be,16,44),(0x41c631dc33f0cd6b5b4,16,46),(0xf35a2be6a6ca3f82472,19,49),(0x239555a4b5be501f0dc,21,26),(0x91c163982bddc07d64,21,33),(0x1c9cd61f129f8ced444,21,44),(0x2adc5c02c354f448004,22,33),(0x17620f581d6fa5598ae,22,44),(0x7954690b81a1dc6150c,22,46),(0x46cbe380db7d0782b32,22,53),(0xa27f47f83e7a49d4058,23,24),(0xcd9b10b6cb933c2a6a4,24,24),(0xafa8fa7a0f9cc5a8d24,24,25),(0x1c575d423be3ce6b68e4,24,47),(0xeb9b938a06a9771a50,25,26),(0x742ad11fbdeba6d02c,25,29),(0x50229cc61870dabeed6,25,48),(0x1bac42d45cd1f87433d4,26,35),(0x618798fc8f64650678e,26,53),(0x218af41d14e822ece5a,27,47),(0x3d527cac39ef8b4acdc,28,46),(0xfac2147da5f85c2022,28,47),(0x32dbf0b329b33ea780a,28,53),(0x683d567f5fc58a1dada,29,47),(0x1fc44427ebbcc3f521a,29,49),(0x3cd813de31a8376bb9e,29,50),(0x22439ac14324070eada,29,52),(0x265895cf7ab9226ca9a,30,46),(0x336705bb15142ec457e,30,53),(0x4ee6e22e0444ee600e0,31,32),(0x2875aa06a73dd433a38,31,35),(0x841b5bc2921b639ddae,31,44),(0xc6ac5659c0367e9108,31,53),(0x2e341c82edb2fed9e86,31,54),(0x1ffecb528a85036c684,32,33),(0x8f59296ce1005e63d6,32,40),(0x1db7b8471ecdfe3412f4,33,35),(0x2b5d22c33765ce889ee,33,43),(0xc4732ebaa354231c52a,33,46),(0x15b92c1b9893636c19c,33,47),(0x463ea63bb9d91a430da,33,52),(0xcac64e5136c768b10c,34,40),(0x14e0e2bb7e906656b7a,35,38),(0xe52d73b6c5d7cf16ec,35,39),(0x479eca0c69df6a07fe,35,40),(0x3b4b661a2b4cc0bb4b8,35,41),(0x1bb230ba2f0c14154c8,35,42),(0x9276358eb9f60ec946,36,38),(0xc302c96eca87cff0a8,36,42),(0x1758e675c072468df0,38,47),(0x1bbca9d57b85ee508d3,38,52),(0x7e51589a99bd13b752,39,47),(0x1caa353877db00bd5b,39,54),(0xcec1d531f251afa628,40,44),(0xcf5f513df80717a97c,40,48),(0x154fc1ca487b0692391,41,44),(0x143eb3731017daca8d9,41,46),(0x25f6630d2ed4cafb027,41,47),(0x4d22fa42a91dc17aff,41,48),(0x1ae1cfc777fa5f1b782,41,49),(0xb425af477d2e4ae1c0,41,52),(0x3c99dd0af1df6906c4,41,54),(0x61e527842c80397796,42,47)]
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
theorem conclusion : AffineWireTree.Solves t10958 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10958

namespace W113Vega13.C00.N10960
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10960.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3022a21,0x110201000110,[.raw 2 0x35fdfd7 10 0x12d0201350207020306]⟩,⟨2,0xe7c0d1f,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201360204020306]⟩,⟨2,0x318a8f2,0x1001010110021,[.raw 2 0x1f775fd 10 0x136020404012d020304]⟩,⟨2,0xd5dfabf,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x6f0e8f,0x1001001210011,[.raw 2 0x1f7ddf5 27 0xf3519321e2f0f2c28230820061a0e190216041306124117013302]⟩,⟨2,0x15b494,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013302]⟩,⟨2,0x2c4373b,0x1101001010021,[.raw 2 0x177ddfd 14 0x1320201360133012f020402030a]⟩,⟨2,0x3ab2fb6,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c020a35053105300a2e0f2d0a220a2002190418020f020d1917]⟩,⟨2,0x5ba9d37,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020135020304]⟩,⟨2,0xcf727c4,0x1021001000011,[.raw 2 0x1f7dff5 12 0x131012f012c060133020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10960.length) := [(0x54417,0,0),(0xa8800,0,1),(0xa8774,0,2),(0xa892c,0,3),(0xa8839,0,4),(0xa873b,0,5),(0xa890a,0,6),(0xa8612,0,7),(0xa87ab,0,8),(0xa8697,0,9),(0xa89dc,0,10),(0xa872f,0,11),(0xa87a1,0,12),(0xc8961bc,0,45),(0x479f0abd,0,51),(0x543a0,1,1),(0xa87f4,1,2),(0xa8b54,1,3),(0xa8a5b,1,4),(0xa8d6f,1,5),(0xa851c,1,6),(0xa8870,1,7),(0xa8219,1,8),(0xa8785,1,9),(0xa8724,1,10),(0xa89c9,1,11),(0xa89e5,1,12),(0x6a9498d4,1,35),(0x543a4,2,2),(0xa8abf,2,3),(0xa8a4b,2,4),(0xa8c10,2,5),(0xa86b0,2,6),(0xa8654,2,7),(0xa82b0,2,8),(0xa8702,2,9),(0xa896e,2,10),(0xa87cb,2,11),(0xa891b,2,12),(0x3c8a46af,2,50),(0x2b32d76c,2,52),(0x2e47d238,2,54),(0x5430f,3,3),(0xa85b2,3,4),(0xa8410,3,5),(0xa86a8,3,6),(0xa874f,3,7),(0xa8a84,3,8),(0xa84b0,3,9),(0xa8891,3,10),(0xa8932,3,11),(0xa8898,3,12),(0x7f8f0b2,3,13),(0x38c89475,3,15),(0x9ad51ad1,3,35),(0x74b4bcb,3,40),(0xf40a130,3,44),(0x8e0b7933,3,45),(0x784453a,3,47),(0x2745724c,3,52),(0x462d77d,3,54),(0x541d5,4,4),(0xa82b2,4,5),(0xa8953,4,6),(0xa8767,4,7),(0xa8cd4,4,8),(0xa866d,4,9),(0xa86d7,4,10),(0xa8784,4,11),(0xa888c,4,12),(0xcc465035,4,35),(0x3e9077f,4,47),(0x54084,5,5),(0xa891b,5,6),(0xa86b0,5,7),(0xa8c6f,5,8),(0xa8539,5,9),(0xa88b1,5,10),(0xa870c,5,11),(0xa8809,5,12),(0x5438b,6,6),(0xa8b38,6,7),(0xa88f7,6,8),(0xa8a57,6,9),(0xa8636,6,10),(0xa8927,6,11),(0xa8697,6,12),(0x54304,7,7),(0xa886c,7,8),(0xa88d8,7,9),(0xa8a7c,7,10),(0xa856b,7,11),(0xa8599,7,12),(0x12d88e4fa,7,35),(0x54334,8,8),(0xa8bf1,8,9),(0xa8853,8,10),(0xa8732,8,11),(0xa85f1,8,12),(0x5454a,9,9),(0xa879c,9,10),(0xa864b,9,11),(0xa8581,9,12),(0x63102a7f,9,15),(0x1b00ea9,9,40),(0xb7a3c5d,9,50),(0x1bd50eb2,9,52),(0x10711c0ab,9,54),(0x5421a,10,10),(0xa8a3b,10,11),(0xa89eb,10,12),(0x543c3,11,11),(0xa877c,11,12),(0x11b324b59,11,47),(0x544a8,12,12),(0x16011364,15,53),(0x17f195a4,18,48),(0x89fa98e,22,50),(0x2bdb394b,24,35),(0x68c760e0,24,44),(0x4b0d2a6,24,47),(0x3171e63,24,48),(0x27e0daae,24,49),(0x131fdbea,24,51),(0x1377844,25,48),(0x6656fe2,26,44),(0xf67933d,26,45),(0x770f96,26,47),(0x6c19a4d,28,47),(0x1a907661,28,50),(0xa6412aa,29,35),(0x1dea747,29,49),(0x2143893,29,50),(0xd57663,31,48),(0x19904c6a,32,48),(0x11bce46b,32,52),(0x15a60f38,32,54),(0x332ea9d,34,40),(0x8fd7b9e5,34,46),(0xe2a348d3,34,47),(0xa89286d6,34,49),(0x4d1eb567,35,36),(0x5ed1609a,35,44),(0x2d5e5c00,35,54),(0x45f56c,36,44),(0x5030cb98,44,44),(0x88fd3193,44,46),(0x44f28af7,44,47),(0x419f0e3c,44,49),(0x6037a5cb,44,50),(0x6dbf43ea,44,54),(0x48ec7ce,45,53),(0x4bcb4ca7,46,51),(0x5cdea26c,47,48),(0x1b3314af,47,49),(0xee3293d,47,53),(0x26465828,48,48),(0x20ff7572,48,49),(0x36aa7a57,48,50),(0x61881177,49,50),(0x2f1d6a31,49,54),(0x2761200b,50,50),(0xc12b76,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3c149,![6,14,35,-19,-36,-24,-8,22,27,-4,-40,6,23]),(0x2820b,![31,14,37,-15,2,-17,-36,3,-1,-40,-1,5,30]),(0x6c275,![40,-2,-26,-7,-21,12,9,1,6,-26,13,32,-33]),(0x3a55c,![30,7,27,-37,9,-24,-40,21,19,-21,-1,13,9]),(0xefee2,![9,-30,-23,-19,8,-20,19,8,40,21,3,-15,-23]),(0x8001c,![17,26,40,-16,-5,-2,-32,10,-16,-39,-3,29,17]),(0x1aa09b,![28,-4,-28,33,14,3,6,-27,-6,-34,40,27,-21]),(0x59ec4,![18,4,-6,-28,-26,14,27,32,-24,2,3,7,-40]),(0x30293d,![6,-24,-8,18,21,40,-18,19,-27,13,-20,14,10])]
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
theorem conclusion : AffineWireTree.Solves t10960 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10960

namespace W113Vega13.C00.N10961
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10961
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10961.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x9f583a3623e3261597c2,0x21011000011,[.raw 2 0x3f75ff5 10 0x1300201360222020c06]⟩,⟨2,0xc2603c89a52b8d9e9994,0x110201000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x21f180a51d143a412bf8,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f0201310207020306]⟩,⟨2,0x58e5bad3b3d55193e66a,0x110201000110,[.raw 2 0x35fdfd7 10 0x12d0201350207020306]⟩,⟨2,0x29f32eeb6a4d992b6258,0x120101000011,[.raw 2 0x37ddff5 29 0x13402143605350530052f0a2c28230a220a180216020f020e040d1919]⟩,⟨2,0x3ab1adccaf8d58c10a10,0x1101010110021,[.raw 2 0x17775fd 12 0x1320222020706012f020304]⟩,⟨2,0x72199a78150d7e8af54,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x22c01af9f5bc4640dc5c,0x1021010111100,[.raw 2 0x1f7755f 29 0x143605350530052f0a2c28230a220a180216020f020e040d1919013402]⟩,⟨2,0x8d649929a924422fad4,0x1001210111001,[.raw 2 0x1f7757d 10 0x1350207020306012d02]⟩,⟨2,0x490f9fb4c09702085e42,0x110110201100,[.raw 2 0x35d7f5f 27 0x133020f3519321e2f0f2c28230820061a0e190216041306124117]⟩,⟨2,0x2f8d6eb07e08376b1964,0x1001001210011,[.raw 2 0x1f7ddf5 27 0xf3519321e2f0f2c28230820061a0e190216041306124117013302]⟩,⟨2,0x380a4bf12546bd1ff8a8,0x1101001010021,[.raw 2 0x177ddfd 12 0x13202012f02220207020308]⟩,⟨2,0x2214c4bbd345e3a27d90,0x110211001110,[.raw 2 0x35f5f57 10 0x12d0207020306013502]⟩,⟨2,0x2444ad6141b89718c47e,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c020a35053105300a2e0f2d0a220a2002190418020f020d1917]⟩,⟨2,0x5c8fecd84437d6a63976,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020135020304]⟩,⟨2,0x2fb1fc57f70258c1bff6,0x1021001000011,[.raw 2 0x1f7dff5 12 0x131012f012c060133020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10961.length) := [(0x228bce079e5fdca89a54,3,38),(0xb592f9d18b7e140bdda8,3,40),(0x5a5c8be62f81692028b0,14,34),(0xf69951c27233405cc1fc,14,44),(0x5f2299fc85285d9000f6,14,46),(0x320bba3ce423849b22b8,15,15),(0x1418e8cb6b27087a0ed08,15,34),(0x10f03cda1705500fb250a,15,44),(0x15d59831288f56d3d9a80,15,46),(0x19076befc2ef10f4a2a7a,15,53),(0x17e115b8e01f2a267f8b6,15,54),(0xf37ba6f104f1c4b6a284,16,35),(0xafee7082a827aa2cf338,16,44),(0x11de2bfa14c795eff0d8,17,48),(0xec61c20f62aa47fbf472,18,48),(0x11b3a74d94cfd25322562,18,52),(0x595af2cc32e7d50d495a,19,47),(0x388e72d5437f8f7bd2a,20,47),(0x26aecf70f4cda72065f0,21,44),(0x5aa878a986d226277870,21,50),(0x2dad3fab720e49a0d662,22,50),(0xdd6cd4188483a7fca490,23,34),(0x2e8f2c27e546b1ef56fc,23,44),(0x473b7c98ca01ffb51752,23,47),(0x1d65674510f7b1dc48a6,23,53),(0x1c508fcf48fd8ea99c90,24,38),(0x80eb479f2031526fd6,24,39),(0x1f028a63229092f48a4,24,40),(0x31d563a3fa9875b88da2,24,47),(0x1da9981065f9712d600d2,24,48),(0xb1015ee213eca6f01cee,24,49),(0xa2228a2478d33ce62cf0,25,34),(0x206f50a1ee013e88bca88,25,44),(0x2a13396f34322bb525152,25,49),(0xbda5bffb2c192e5cbf2e,25,54),(0x86e1c4fe045c23eecece,26,44),(0x5566c1c7ced54ce24b3c,26,47),(0xacc4de9df3d8f8049d3c,26,49),(0xc26530a11210fb127ba0,27,48),(0x980e072cc843161f96da,28,50),(0x891790bff8b766a7454c,29,46),(0x20d3186015d0f082725e,29,47),(0x277dbe490cd1752c4a02,29,48),(0x120e7990890eac6e05852,29,49),(0x2e4e897f712ee732efef4,30,35),(0x50cb62fb0f1cf9c3164a,30,54),(0x34e5df09443c69e563cb8,31,34),(0x7565eb3994bdb5d6760,31,35),(0x13c102280c36b2faabe70,31,44),(0x18c19fde7850f9ce98474,31,45),(0x429b89b00ecccc930318,31,47),(0x186da10e98d9eec2a0fec,31,54),(0x18be3a46e910ddb97344,32,36),(0x31adbc79c5e609ca63610,33,35),(0xb43b3c78b5acd16b224e,33,44),(0x169ab148903a786055e12,33,46),(0x136cd3d3d1d575faf03fe,33,47),(0x2aed7e140a520e89308ce,33,50),(0x64d069e611f80b445d1e,33,52),(0x1f84129f05d821712eac,33,54),(0x53ac06eee6dca798ab42,34,38),(0x6457f95b7a5a1feadad64,34,46),(0x3be2b73e25bc7b9e97bc,35,41),(0x4d8480f49ef4127eb93,38,52),(0x213a1e08a040adc91075,39,47),(0x93326c5f7e1e7e7f7fe,39,48),(0x1f945c0cc6ef5fa5aae1,39,50),(0x13dbe0f0659245d95203,40,52),(0x2482cb25e1117dc6ed7f,40,53),(0x2bc23cff981e1894fc7a,40,54),(0x17823e4232acf5e81d6a,41,47),(0xabb64135fa1e15ba4ad,42,44),(0x74fe06ebb7cf75ea784e,46,46),(0x101da191580047c910c4c,46,51),(0x1294f0f63bb5e0f1e5d4c,46,53),(0x4464e365ee18346a761e6,48,48)]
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
theorem conclusion : AffineWireTree.Solves t10961 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10961

namespace W113Vega13.C00.N10968
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10968
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10968.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x17adcc83a28f5e51d6,0x110101000120,[.raw 2 0x35ddfdf 16 0x12d02013801370131012e012c02240c]⟩,⟨2,0x5f0720fda9a5a592c,0x110101000210,[.raw 2 0x35ddff7 8 0x12d020138020004]⟩,⟨2,0x21a835d25ba3b8620c,0x11021000011,[.raw 2 0x3d7dff5 10 0x1300201380224020b06]⟩,⟨2,0x2bd005fa632f5d0596,0x111021000011,[.raw 2 0x357dff5 10 0x130020b040138022404]⟩,⟨2,0x20d56e46a740235180,0x111001020011,[.raw 2 0x357dff5 10 0x135020b040138022404]⟩,⟨2,0x407f63b6059651e870,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13202053714310a2d052c0221021a041902100a0b1413]⟩,⟨2,0x130e51e45b8eec8cf0,0x110110201100,[.raw 2 0x35d7f5f 31 0x132020b0414370a36053546312d2f192c0a230621061a1419021106105519]⟩,⟨2,0x11d3548f24e819b2e2,0x110101000211,[.raw 2 0x35ddff5 8 0x12d020004013802]⟩,⟨2,0x111d682be964545e8e,0x110101020011,[.raw 2 0x35ddff5 10 0x1350224020b06013802]⟩,⟨2,0x1459c4cc12d94a7732,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224040130020b04]⟩,⟨2,0x12cea55987e3d02950,0x1001010121100,[.raw 2 0x1f7775f 10 0x1380201350224020b06]⟩,⟨2,0x8e3267be459dae2b2,0x1001010111021,[.raw 2 0x1f7757d 16 0x13801370131012e012c02240c012d02]⟩,⟨2,0x20270118a119470714,0x1001010111201,[.raw 2 0x1f7757d 8 0x138020004012d02]⟩,⟨2,0xe098797a796c9f1d8,0x1001010111200,[.raw 2 0x1f7757f 8 0x13802012d020004]⟩,⟨2,0x393e2f2655d64b166,0x11001020011,[.raw 2 0x3d7dff5 10 0x1350201380224020b06]⟩,⟨2,0xc20ecac5d8131b426,0x110210001110,[.raw 2 0x35f7f57 39 0x134024b37058a3607cf3105d53005d52f4b2c022a14290328039024141d02b61801dc120baa1b]⟩,⟨2,0xa03c0ddc31275b218,0x110110001120,[.raw 2 0x35d7f5f 29 0x1340214370a36053546312d2f192c0a230621061a1419021106105519]⟩,⟨2,0x31105582f79d83a116,0x110011000121,[.raw 2 0x35f5fdd 8 0x12e020137020c04]⟩,⟨2,0x2acb3247f68caf0ca,0x121001010011,[.raw 2 0x377ddf5 10 0x135020b040132020c04]⟩,⟨2,0xecb097e4530a7992,0x1001001210011,[.raw 2 0x1f7ddf5 31 0x14370a36053546312d2f192c0a230621061a14190211061055190132020b04]⟩,⟨2,0x2c0966394408da7960,0x10102001110,[.raw 2 0x3ddff57 10 0x12f0203040131020704]⟩,⟨2,0x1602e4041b370d55fe,0x1001012111001,[.raw 2 0x1f7757d 14 0x13801310130022402030a012d02]⟩,⟨2,0x2c75d739494caa3a2,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c0205320f310a2f0a2e052d0a220620041d02190418040f1917]⟩,⟨2,0x3f18e7e2ecf683bf2,0x1121001010011,[.raw 2 0x177ddf5 25 0x5380537053605351431142d0f2c0221020f060d1915013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10968.length) := [(0x6456d05605bd5d6bc4,3,32),(0x4c8ef763354ae5c800,3,55),(0x1e795c3d1c2230abec,13,32),(0x11fcbf23ac678a45fbc,13,35),(0x383aa463328d164c4a,13,49),(0x442485ad449fb4b5c0,14,34),(0x1938864039a5a99b28,14,52),(0xfc59741546a086f7a6,15,44),(0xc6da5691daefd45fe,15,46),(0xd6c37a073b7f49111a,15,54),(0x8c0b839d8fa17735b4,16,52),(0x3194a89ee089d4a68,16,54),(0x28e4725e5815f65a68,17,55),(0xec9682d48a4ed3a104,19,49),(0x3602e9ffea84be9db2,21,44),(0xa56b544e8e4540ae2,23,44),(0x5cae6d08416e1ca31a,23,49),(0x3c28c5182475535c94,24,24),(0x8bfb6dc0d716a309a0,24,34),(0x432c2d38e9270358d2,24,49),(0x4735cee94486ce3506,24,50),(0x4ce9a2241d892de1a2,24,51),(0x209ad12ac458066f7a,24,54),(0x34c11ae9bd1df124ec,25,35),(0x120ef334f5dc12dbbdc,25,44),(0x4e5da175d80bf7129a,25,51),(0x52e5410c210b3855fc,25,55),(0x1fddcc1417f70ea190,26,49),(0x2d988fcb04f7f5a8bc,26,54),(0x2ccac7154008788ffe,26,56),(0x394ff76733e38a928e,27,47),(0x3d55656670e8469800,28,36),(0x26acb7fb100d9eabd0,28,47),(0x675ffba1d0b286d188,29,36),(0x15ef2ade37f327630,29,47),(0x476446766a19c942e4,29,54),(0x158bb9ca6a96c3b5f60,30,35),(0x1353258357068482ca8,31,44),(0x105ec9cfddc66a6eca,31,45),(0x42e5d25a4f86408014,31,47),(0xb3aca9a4efb7f8cf4a,31,49),(0x2e28f9941cd9cf8f80,32,32),(0x21c75f5d434142398c,32,33),(0x1bb5d82c41c58c7574c,32,36),(0x6a4df11401139a1d80,32,52),(0x1d9612fc8a614f324,33,33),(0x1143009886cb79c0338,33,44),(0xa0f77bc8ff94738464,33,45),(0x6138b1686dd63eb2f8,33,49),(0x2cf9212e0043e8752a,33,55),(0x1d4b2961e080ba7dbcc,34,46),(0x1a86dfac0a63c45fc9e,34,56),(0x172f44e9a56d480c93e,36,51),(0xd281e0e5217eda9bd,38,44),(0x8f11f2a241d5be52,38,49),(0xd784d7ac85702b4be,39,47),(0xc4a69a5ceb0d80378,39,49),(0x540738043ee351ff,40,40),(0x56a8b349eab6c98bb,40,44),(0x8f91036397b261c98,40,47),(0xe342020e146c4bc4c,40,50),(0xf47cd66d1695968b8,41,49),(0x923b63a3dfdce618a,42,47),(0xb915e51e9a2f7d086,42,52),(0x41d2fe893d5f1bb951,47,47),(0x3a9e649cd776612cdb,48,48),(0x667210958195bef26d,55,56)]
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
theorem conclusion : AffineWireTree.Solves t10968 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10968

namespace W113Vega13.C00.N10969
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10969.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x40485,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f0201310207020306]⟩,⟨2,48014,0x20110101100,[.raw 2 0x3fd775f 10 0x132020135020c020b06]⟩,⟨2,0x21790,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,91518,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,15805,0x110110201100,[.raw 2 0x35d7f5f 31 0x132020b0414370a36053546312d2f192c0a230621061a1419021106105519]⟩,⟨2,59972,0x110011000121,[.raw 2 0x35f5fdd 8 0x12e020137020c04]⟩,⟨2,43875,0x1021001000011,[.raw 2 0x1f7dff5 14 0x131012f012c060132020b020406]⟩,⟨2,0x22793,0x11011000012,[.raw 2 0x3d75ff7 8 0x130020136020b04]⟩,⟨2,0x199be,0x1121001010011,[.raw 2 0x177ddf5 10 0x135020c020b06013202]⟩,⟨2,54329,0x121001010011,[.raw 2 0x377ddf5 10 0x135020b040132020c04]⟩,⟨2,39985,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c0205320f310a2f0a2e052d0a220620041d02190418040f1917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10969.length) := [(10843,0,0),(22679,0,1),(21346,0,2),(23032,0,3),(22342,0,4),(22230,0,5),(22886,0,6),(22242,0,7),(22236,0,8),(22887,0,9),(21930,0,10),(22472,0,11),(21313,0,12),(11078,1,1),(23607,1,2),(21339,1,3),(22563,1,4),(21879,1,5),(21513,1,6),(21899,1,7),(21957,1,8),(21560,1,9),(22759,1,10),(22147,1,11),(23580,1,12),(11347,2,2),(22984,2,3),(23401,2,4),(21371,2,5),(22591,2,6),(21320,2,7),(21442,2,8),(22533,2,9),(22466,2,10),(23031,2,11),(22429,2,12),(10450,3,3),(21965,3,4),(22163,3,5),(21648,3,6),(22451,3,7),(22652,3,8),(21751,3,9),(22454,3,10),(21355,3,11),(23038,3,12),(0xca8dd,3,15),(0x71581,3,32),(29385,3,40),(0x4dac9,3,44),(0x3366f,3,47),(0x109bfa,3,53),(0x167fb0,3,55),(0x2bb763,3,56),(11369,4,4),(21948,4,5),(21700,4,6),(21726,4,7),(21671,4,8),(21655,4,9),(22727,4,10),(22713,4,11),(23411,4,12),(11121,5,5),(22712,5,6),(22604,5,7),(22781,5,8),(22817,5,9),(21905,5,10),(21623,5,11),(21379,5,12),(10837,6,6),(22608,6,7),(22455,6,8),(21667,6,9),(22351,6,10),(22005,6,11),(22739,6,12),(11344,7,7),(22696,7,8),(22611,7,9),(21850,7,10),(21966,7,11),(21385,7,12),(0x2bd0e,7,54),(11260,8,8),(22377,8,9),(21942,8,10),(22271,8,11),(21535,8,12),(10805,9,9),(22365,9,10),(22153,9,11),(22746,9,12),(11142,10,10),(22455,10,11),(22361,10,12),(10819,11,11),(22905,11,12),(0x6eed5,11,25),(0x8a567,11,44),(0x1b4044,11,47),(0x1a8837,11,54),(11104,12,12),(0x22eb55,12,44),(0x1f8ef,12,54),(0x9ec82,13,49),(0x32092,13,52),(1347,14,44),(76651,17,47),(29610,18,44),(0x27958,19,49),(51933,20,49),(0x1b73e,22,49),(17473,23,49),(9374,24,24),(0xf42f0,24,35),(35523,25,32),(0x94b5e,25,44),(0x8334d,25,49),(0x5e74c,26,44),(0x8ad8a,26,47),(39279,28,49),(80076,29,49),(0xcb4f4,31,35),(0x5a733,31,44),(0x33dcb,31,49),(0x101fb8,32,36),(33991,32,46),(0x20b33,32,48),(0x1fea9,32,56),(0x1f086,33,44),(0x98e14,33,49),(0xc8c9a,34,46),(0x425f92,35,35),(8588,35,36),(0x1355a4,35,46),(0x97a2e,35,47),(5415,35,50),(28241,35,54),(0x14d2b2,35,56),(0x1a3a31,36,50),(0x13233f,36,51),(0x7bbe4,36,54),(0xeea0e,36,56),(15512,37,54),(3672,39,54),(2368,40,54),(0x2c1bc,44,45),(73618,44,56),(0x4e7df,45,46),(0x87732,45,47),(0x7be20,45,54),(0x1ab047,46,52),(0x7e0a3,46,53),(0x6cb04,46,54),(0x993ee,46,55),(0x11bc62,46,56),(0xe4e17,47,51),(78122,47,52),(59947,48,53),(0xd9b6c,49,55),(26758,53,53),(0x5c38b,53,56),(0x26f1d,54,56),(0x2cd86,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(537,![11,-30,-40,1,-35,27,8,29,25,8,-16,-17,-34]),(48006,![2,-1,-2,1,4,-1,0,1,0,-3,3,1,-2]),(3709,![3,-3,3,-4,-2,1,-3,1,1,-3,1,-2,3]),(423,![31,-32,29,-40,-16,9,-28,10,9,-27,10,-18,34]),(830,![2,3,0,29,-19,34,-14,6,-15,-25,3,40,8])]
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
theorem conclusion : AffineWireTree.Solves t10969 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10969

namespace W113Vega13.C00.N10971
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10971
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10971.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xae46e83,0x10101000120,[.raw 2 0x3dddfdf 10 0x12f0201380222020306]⟩,⟨2,0xe6e8d1e,0x10102000110,[.raw 2 0x3ddffd7 12 0x12f02013801320131020308]⟩,⟨2,0x2b6f05b,0x10110201100,[.raw 2 0x3dd7f5f 8 0x132020131020104]⟩,⟨2,0x37f313e,0x1101010110021,[.raw 2 0x17775fd 10 0x138022204012f020304]⟩,⟨2,0x6a173ec,0x20110101100,[.raw 2 0x3fd775f 10 0x132020135020c020b06]⟩,⟨2,0xa797f78,0x11011000012,[.raw 2 0x3d75ff7 8 0x130020136020b04]⟩,⟨2,0x4067455,0x1101021010011,[.raw 2 0x177ddf5 6 0x13802013202]⟩,⟨2,0x3afb8bc,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c0205320f310a2f0a2e052d0a220620041d02190418040f1917]⟩,⟨2,0x2ede25f,0x121001010011,[.raw 2 0x377ddf5 10 0x135020b040132020c04]⟩,⟨2,0x52a9f1,0x1021010111001,[.raw 2 0x1f7757d 32 0x19370f3646350a340532372c042846233c220420101a10180c0f01821b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10971.length) := [(0x188be,0,0),(0x31663,0,1),(0x3108f,0,2),(0x3181b,0,3),(0x310c4,0,4),(0x3183a,0,5),(0x3172f,0,6),(0x312d2,0,7),(0x31559,0,8),(0x31439,0,9),(0x31366,0,10),(0x31279,0,11),(0x31657,0,12),(0x189cc,1,1),(0x316b4,1,2),(0x3135e,1,3),(0x31683,1,4),(0x311cd,1,5),(0x313ca,1,6),(0x31567,1,7),(0x31520,1,8),(0x3151a,1,9),(0x31569,1,10),(0x31636,1,11),(0x3141a,1,12),(0x187a8,2,2),(0x3193c,2,3),(0x30fb9,2,4),(0x31948,2,5),(0x31811,2,6),(0x3124d,2,7),(0x315b1,2,8),(0x313f7,2,9),(0x31311,2,10),(0x31212,2,11),(0x316e8,2,12),(0x187ca,3,3),(0x3195d,3,4),(0x3135b,3,5),(0x310d2,3,6),(0x31727,3,7),(0x31200,3,8),(0x31506,3,9),(0x315c3,3,10),(0x315ac,3,11),(0x311f4,3,12),(0x5f9ddcfd,3,34),(0x4213e643,3,36),(0xe1db781c,3,44),(0x117cafdf0,3,49),(0x83a59ce2,3,53),(0x187db,4,4),(0x3182f,4,5),(0x31806,4,6),(0x31250,4,7),(0x3163e,4,8),(0x31400,4,9),(0x31336,4,10),(0x3125d,4,11),(0x316e7,4,12),(0x3379da61,4,44),(99926,5,5),(0x31382,5,6),(0x315dd,5,7),(0x31717,5,8),(0x31541,5,9),(0x31651,5,10),(0x31902,5,11),(0x3141c,5,12),(0x188f9,6,6),(0x31694,6,7),(0x312b0,6,8),(0x3150a,6,9),(0x31598,6,10),(0x31575,6,11),(0x312af,6,12),(0x189be,7,7),(0x315b9,7,8),(0x31463,7,9),(0x31406,7,10),(0x31401,7,11),(0x315fd,7,12),(0xa14172,7,44),(0x188f2,8,8),(0x31493,8,9),(0x314bc,8,10),(0x313b1,8,11),(0x3131e,8,12),(0x18a54,9,9),(0x31486,9,10),(0x31453,9,11),(0x314dc,9,12),(0x18a17,10,10),(0x313c9,10,11),(0x31531,10,12),(0x18924,11,11),(0x3151c,11,12),(0x10d71f0ba,11,53),(0x18998,12,12),(0x601fc61,13,54),(0x2615cab,15,51),(0x17b08b87,15,54),(0x114c578,18,32),(0x1139f03c,18,50),(0x47ca491,20,54),(0x3b83368d,24,34),(0x116a6cc2,24,44),(0x10da6b13,24,47),(0x6a23da7,24,48),(0x108c0f6,24,50),(0x1281abdb,24,51),(0x534340d,24,53),(0xb949ada,24,54),(0x1b36df6,24,55),(0x173be417,25,44),(0x161fc971,25,49),(0x5236a4b,26,34),(0x7538154,26,44),(0xd50398a,26,52),(0x1be05d3,26,53),(0x45cf4f9,26,54),(0xc1b10a2,29,47),(0x91197a8,29,54),(0xa3a8f17,29,55),(0x4dfb959d,32,36),(0x10daa9f4,32,48),(0x3357a3ef,34,35),(0x10b4f8ce,34,47),(0x9dd1715e,34,48),(0x1c2f212a,34,51),(0x551ac28f,34,54),(0x8ae324fa,34,55),(0xa682e053,35,35),(0xfb1b242d,35,52),(0x17872e4b,35,56),(0x5ed884f9,36,44),(0x70985fb0,36,49),(0x3d5949f2,36,50),(0x4ab6d03e,36,51),(0x4e0f7e44,36,55),(0x3c632a,42,54),(0x14258a14,44,46),(0x1c22c6b1,44,47),(0x31d67ef8,44,48),(0x9f829ec,44,50),(0x957513f,44,52),(0x4cb51494,44,55),(0x20753309,45,52),(0x3532a623,45,54),(0x3d71599d,46,49),(0x3369c1e,47,47),(0x41e1e7f5,47,48),(0x1a00012c,47,50),(0x45cae9f3,47,51),(0x1b7ff4e3,47,52),(0x17fb8190,47,54),(0x2c2a3075,47,55),(0x1ca7274e,49,53),(0x1474a4fe,49,56),(0xcd83a2c,51,52),(0x2fe6db52,51,53),(0x263460dd,51,54),(0x4a274744,52,52),(0x5ae97bc,52,54),(0x2909194f,52,55),(0x105df95,53,53),(0x3355f183,53,56),(0xefc1e72,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x17054cf,![3,-4,-2,-2,-4,1,0,1,4,3,-1,-3,-3]),(0x302aadb,![1,4,4,-2,-4,-1,-1,-2,0,2,-3,1,2]),(0x6fe93,![31,-16,40,-34,38,-34,-25,18,-8,5,12,20,-17]),(0x14e362,![1,-10,0,23,-6,-40,16,-8,31,2,3,20,14])]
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
theorem conclusion : AffineWireTree.Solves t10971 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10971

namespace W113Vega13.C00.N10972
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10972
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10972.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc790f42e75067632a,0x10102001110,[.raw 2 0x3ddff57 10 0x12f0203040131020704]⟩,⟨2,0x15630ba6ad877abc14,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f0201310207020306]⟩,⟨2,0x115b7455e5bec51a6,0x120110101100,[.raw 2 0x37d775f 10 0x132020b040135020c04]⟩,⟨2,0x976f4a73fcf3bd83a,0x10110201100,[.raw 2 0x3dd7f5f 8 0x132020131020104]⟩,⟨2,0xa6cddf0260d0bc098,0x110210001110,[.raw 2 0x35f7f57 43 0x1340201fa3805d5360aad3103f43007cf2f01fa2c102a132806d22402841d02a21903cc1802841211981b]⟩,⟨2,0x112bd8c1b7985d4ea,0x20101000110,[.raw 2 0x3fddfd7 27 0x12f02053805370f350a2c01280a230a22061a0218040f3c0b1e17]⟩,⟨2,0xa7ac02a433cb385ba,0x21011000011,[.raw 2 0x3f75ff5 12 0x130020138020c020b020408]⟩,⟨2,0x77e702bca50ea85e,0x121011000011,[.raw 2 0x3775ff5 12 0x130020b040138020c020406]⟩,⟨2,0x4181d94fb363f446,0x110100201100,[.raw 2 0x35dff5f 24 0x138020b04012a01290128012701261421141a461901af11]⟩,⟨2,0x199d146733a4d2cac,0x11011000012,[.raw 2 0x3d75ff7 8 0x130020136020b04]⟩,⟨2,0x6fb7e630dd3a50aa0,0x1020110101100,[.raw 2 0x1fd775f 27 0x14380a37052f052c052b0219041804170610040f23150135020b04]⟩,⟨2,0xa847fe90dd0102c82,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110138020b04]⟩,⟨2,0x121eee191f3a33f54,0x21001010011,[.raw 2 0x3f7ddf5 35 0x13502643801e1377d341932012a0428052601c82228180a163c12018c10140f04f11b]⟩,⟨2,0x302e5f7451b97b214,0x121001010011,[.raw 2 0x377ddf5 27 0x135020b0414380a37052f052c052b0219041804170610040f2315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10972.length) := [(0x29b840f4bc08f6ae4,3,38),(0x1ee42879c4c8f75dc,3,40),(0x4ea426243b04ea5c,3,41),(0x101cbd333eae1345f0,14,26),(0x1b36815c53c9495d58,15,56),(0x11251f0c0303a21680,16,35),(0x1ce4a26d34245e9aca,16,55),(0x1a0b34f0fe2d649756,17,47),(0xa02b178358173fdc4,18,18),(0x931d82398ac8d5464,18,29),(0x1cb178d92d3ace2048,18,48),(0x4053e7134d0d09690,19,26),(0x1177a5f9659c159300,19,49),(0x991a97758502696fc,19,55),(0x149c47e31562f40c4c,21,52),(0x19f6942e1fa041adf6,22,52),(0x12ce54c59fea4a9b08,23,44),(0x3440a22ff0097a1f30,23,49),(0x1b60afb535f3085ce6,23,56),(0x1ce1532fa06714290,24,27),(0x19a2281d00cbad225c,24,29),(0x2a17a2ee0314e93b0,24,31),(0x11df94217296c4f52,24,40),(0x1370f01a30f0dcb43c,24,48),(0xd9e086e7037f8e340,24,51),(0x12885d7902d9c5f2e0,24,54),(0x35d814ab3ad79792a,24,55),(0x194a1ecf32e0ecc2a0,24,56),(0x7d4e82895607602c4,25,26),(0x437e1a1c1f15eee0a4,25,35),(0x8c44d56657f9e2f0,25,44),(0xa2e113f572babb71c,26,26),(0x1b31f7ff9f945c835c,26,44),(0xf5659267405bc586e,26,45),(0x1ef59e0c3e09c8c9f8,26,47),(0x51a2a402cdf30c312,26,51),(0x95b7483cbabd5e1a6,26,52),(0x8037fae65b3a9978,28,52),(0x218752c2d7fa55a30,29,29),(0x34a6865eeceaa32a40,29,46),(0x1277d947dec8c4cc30,29,49),(0x10f3cb471da8c6f066,29,51),(0xfa0c6c252d6ccaa94,31,44),(0x5be0f8344ac45751c,31,53),(0x9fc57784aa42b5b1e,31,56),(0x6bfabcb49354fe780,32,44),(0x11001578f46d51af44,32,52),(0x69da9116163f51cfc,32,56),(0x72379830ae1694ea0,33,33),(0x17c26689cd24d359b2,33,53),(0xbb953687c497a2042,33,55),(0xd696fa2705f5754c4,33,56),(0x4cc99b3cd926a710a,36,55),(0xe3eb4213b4ba58a5,38,44),(0x24a11f99be3f3d788,38,52),(0x76f7c55a37e90a6b,38,53),(0x37a65965968fb8912,38,54),(0x13becadadd02bd2df,38,56),(0x9215d9b7a8db9715,39,49),(0x1552148367e591945,40,44),(0x3c7060f76ff9ce2c9,40,53),(0xf373ab68d239feca,40,55),(0xdab1640c13d41e6a,41,49),(0x77be095d89f05118,41,52),(0x2f88434f62cadd9eb,41,55),(0x5976223fe99f8d48,42,52),(0xb81556a7fdf6e756,42,53),(0x29fc4ad587df8158e,42,56),(0x28f2adc6dcd1553f23,44,46),(0xde479b3df086cf6e5,44,55),(0x2547193008aeedc02b,47,49),(0x7a314a71c5b5a08970,47,51),(0x2b71021e283f200dc7,47,55),(0x32b66fc1cf6947ae25,48,48),(0xd4a0f81b143a580ed,51,51),(0x2d1a207830dd83a872,54,54),(0x24b65ef2aa679daee3,54,55),(0x23c6115b9d586a5bca,54,56)]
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
theorem conclusion : AffineWireTree.Solves t10972 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10972

namespace W113Vega13.C00.N10976
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10976.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xcf1b2a01b2b8f53c64,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f0201310207020306]⟩,⟨2,0x49b1a7d17f9ef9c5cc,0x1001010101120,[.raw 2 0x1f7775f 14 0x137020304013501340131022408]⟩,⟨2,0x9adccbd9da9154039c,0x1120010001111,[.raw 2 0x17f7f55 35 0x1390138012c06233632350a3223315f2f03286e220e20061d041c08191e1804126e1b]⟩,⟨2,0x58c2a9679e3e60bbb6,0x1001010200110,[.raw 2 0x1f77fd7 16 0x137020135013401320231022402030c]⟩,⟨2,0x147a90df27fbf8d3918,0x1001010100120,[.raw 2 0x1f777df 14 0x13702013501340131022402030a]⟩,⟨2,0x550d1fcd0275c9c376,0x10110201100,[.raw 2 0x3dd7f5f 8 0x132020131020104]⟩,⟨2,0x4480f488613802c6d6,0x110110201100,[.raw 2 0x35d7f5f 18 0x1340132013106013701350131022402030a]⟩,⟨2,0xd20490d19910485406,0x20101000110,[.raw 2 0x3fddfd7 31 0x12f021e39143819351e342d31052e282c022832220620061a0a18020f371b]⟩,⟨2,0x674b7a5e274b5c827,0x110101010021,[.raw 2 0x35dddfd 14 0x135013401310224080137020304]⟩,⟨2,0xbbca5487121743b15,0x110101011021,[.raw 2 0x35ddd7d 14 0x13501340131022402030a013702]⟩,⟨2,0xfe0aa2be9a42dd156,0x110011000210,[.raw 2 0x35f5ff7 27 0x13902193805350f33052f052c0a22021d0a180217021604122317]⟩,⟨2,0x102a6398db39ef70970,0x11011000012,[.raw 2 0x3d75ff7 6 0x13002013802]⟩,⟨2,0x380dbc203de0a41dab,0x110012000110,[.raw 2 0x35f7fd7 25 0x13902053805350a2f052c0220021902180417021608121915]⟩,⟨2,0x8267d735308cb6e37,0x110012001110,[.raw 2 0x35f7f57 27 0x1390203040538143105300f2f052c0a240a22021d041804171415]⟩,⟨2,0x8b29925d7e2e716ee6,0x110210001110,[.raw 2 0x35f7f57 25 0x134020538143105300f2f052c0a240a22021d041804171415]⟩,⟨2,0x846d0f717b9a95d3e,0x1101012111001,[.raw 2 0x177757d 10 0x1310207020306012f02]⟩,⟨2,0x45b6a10966b7029650,0x121001010011,[.raw 2 0x377ddf5 12 0x13501340131060132020c04]⟩,⟨2,0x48ec509505a5c92648,0x1121001010011,[.raw 2 0x177ddf5 12 0x13501340131020c08013202]⟩,⟨2,0x4c2ee7d87167f6b27e,0x1021001000011,[.raw 2 0x1f7dff5 16 0x131012f012c06013401320131020408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10976.length) := [(0xa082be08e1d1d4a820,3,38),(0x303e8c9970c0f674c,3,40),(0x188d3e1de9e7961cb38,13,44),(0xbf8f61e20d5cb2c986,13,52),(0x2d52f59091d784c8f70,13,53),(0x39367173e69c439539c,13,56),(0x774eb17d7884e4dd168,14,36),(0x139fce7cd280c196600,14,44),(0x1740b747b1014c78c6c,14,47),(0x5efdafa43651c173a8,15,24),(0x2cf5c475ac5782f4a14,15,46),(0x1af09a24bab6e83df8,15,56),(0xacb12319d275f77c6c,16,24),(0x25ecd3caae38b27d286,16,44),(0x54e9048f7948aa69c6,16,51),(0x3b2c4acf3148a334ec4,16,56),(0x4478e1dd96afe877640,16,57),(0xfb880ee62408b2ba4c,17,44),(0x337f77861ad3bb9540,18,18),(0xeb7a9648204fe34aae,18,49),(0x125e7430cf3bb9ed2b8,19,49),(0xdc20a21c79d87738e2,19,51),(0x5668a778558b81b838,19,56),(0x1f9ddfa35b87a7f1778,23,34),(0x284980aba3076d55e14,23,44),(0x20984cdc736e2ea46c4,24,25),(0x121ac20ef3bbf77f678,24,29),(0xbdc05e197d35f0b548,24,32),(0xa36c32426a8620cda4,24,33),(0x43c8898fe8ff3f1aac0,24,34),(0x2d3d480d65cc6b7832c,24,36),(0x13fa2c47e7359ea563a,25,44),(0x21616251690b2bfad72,25,49),(0x1f89edc4550e17f958,25,51),(0x2564620320adfa7b89c,25,57),(0x2a4219942f132bb22b4,26,44),(0xcabc2adae185aacffa,26,49),(0x10470e25d583b32058e,26,56),(0x2d3cd55c02db4af422c,26,57),(0x970c9713ab6913307c,27,34),(0x1736ef7d99270411024,28,49),(0x613fbb71a7f44fb7b6,29,49),(0x87bc41d0fad7ae2b20,29,56),(0x150b327a93e75763d7c,30,49),(0x513501357e5ab90f06,30,57),(0x8320d92e5459dc8620,31,34),(0x11c54c7e347531d279a,31,53),(0x36f3b3e67f5e74c7f8,32,48),(0x163e4b879f203f779e,32,50),(0x33b6e13d6ac21e63804,33,57),(0x8feb6262f0b75a13e,34,42),(0x97f3e0148de5e62975e,34,46),(0x4f38af26b6c9bf4bda,34,50),(0x11644bcd73e37f90be0,34,51),(0x26a63d91fd00cde0bc,35,42),(0x6e6a739fc04a790b0c0,35,50),(0xb678b0ceea4fcd7d42c,35,55),(0x29ef2d9a9a8a2c3862,36,38),(0x3b17c94d687a190352,36,40),(0x798eb8b77fb2bb1b574,36,50),(0xc4bc44685c40eb85942,36,51),(0x141d7f0752fefd082d,39,44),(0x140663e804662a908d,39,49),(0x1d7d9529c0c4e28612,40,50),(0x884e07938bbb1a631,41,57),(0x5ee12586ffef72a5287,46,53),(0x2a113b0e8269f18ae0a,47,56),(0x35cf672801a18f70f3c,48,54),(0x41e068be9a06d7d9e65,50,50),(0x1712654c39136d795ba,51,54),(0xf171157612a216909c,51,55),(0x4f4502b4d82ede0a01a,54,54),(0x49e0b69ea168ffa89e7,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t10976 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10976

namespace W113Vega13.C00.N10977
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10977
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10977.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xee8bc61594c18,0x110201000110,[.raw 2 0x35fdfd7 8 0x12d020139020704]⟩,⟨2,0x5a3bb9a16804a,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f0201310207020306]⟩,⟨2,0x16a0e9679e5744,0x1001010100120,[.raw 2 0x1f777df 14 0x13702013501340131022402030a]⟩,⟨2,0x14053ea4c809c,0x1001010101120,[.raw 2 0x1f7775f 14 0x137020304013501340131022408]⟩,⟨2,0x6c92c200ec738,0x10110201100,[.raw 2 0x3dd7f5f 8 0x132020131020104]⟩,⟨2,0x400e284ba11fa,0x110110201100,[.raw 2 0x35d7f5f 18 0x1340132013106013701350131022402030a]⟩,⟨2,0x11e0c4baa84e44,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013902]⟩,⟨2,0x1056d5a2678d8,0x1001210111001,[.raw 2 0x1f7757d 8 0x139020704012d02]⟩,⟨2,0x6056f9a8c70,0x1021010001011,[.raw 2 0x1f77f75 32 0x12c02053605325531502f4b2e01290a2450222c20121d02191e18120f019b1b]⟩,⟨2,0x490974722d8ae,0x121001010011,[.raw 2 0x377ddf5 12 0x13501340131060132020c04]⟩,⟨2,0x1b4c0942ce64,0x110101010021,[.raw 2 0x35dddfd 14 0x135013401310224080137020304]⟩,⟨2,0x2707c2cd100a4,0x20110111100,[.raw 2 0x3fd755f 12 0x1320204040131012d012c06]⟩,⟨2,0x40361c7f89424,0x10102001110,[.raw 2 0x3ddff57 10 0x12f0203040131020704]⟩,⟨2,0xde8c6810223d8,0x1021001000011,[.raw 2 0x1f7dff5 16 0x131012f012c06013401320131020408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10977.length) := [(0xdadef37201fc0,3,32),(0xc2f2c4ab2ab658,3,57),(0x7bdca76ba91d5a,12,52),(0x20f0f8ed688f42,12,56),(0x102d17887bd4b4,13,46),(0xa572b03f37232,13,52),(0x641a3937e830c,13,53),(0x643f4990ef7cc,13,56),(0x18f1f74474fc3e,14,44),(0x43875208c047a,15,44),(0x1a0b2740a972a2,15,46),(0x3fe1d090a993e0,17,35),(0x1f7be1fc53626c,17,36),(0x1208924dc2cd2a,17,54),(0x15971c2db4b018,18,36),(0xcd481e8552a58,18,44),(0x1b52853ae72e94,18,47),(0x2bbca65ec9a1b6,18,54),(0x13f0279baf37e8,19,44),(0x16101d92431f0e,19,47),(0x325ada4be983a8,19,49),(0x19e9ab24ec1580,20,44),(0x93bba169da264,23,44),(0x8f3c3708773f0c,24,34),(0x886c2de4aeb058,24,36),(0x4362315a69862,24,44),(0x28e4c379b939d6,24,53),(0x1b6e098dff3488,24,57),(0x867643208d9fe,25,49),(0x218b35945a11a,26,47),(0x4aebb76002a14,28,54),(0x11a794acc8bba4,29,47),(0x3e4af4b340c14,30,49),(0x45c0021d563f4,31,49),(0xf231a6d770a56,32,53),(0xb23eefcaa504a,32,54),(0x2509426c32b90,33,33),(0xafdb82f908a0e,33,44),(0x41345dcad6c3e,33,47),(0x2ce7ad3020efee,33,52),(0x9880eefc84206,33,53),(0x1785255342b34,34,38),(0x12e85cda1e94386,34,46),(0x29b6546528ff48,34,49),(0x5a93a13ea3eb0c,34,50),(0x747f6d01bb53c0,35,46),(0x154b1c2d513a02,35,50),(0x554d9cf0c4f88,35,51),(0x3e747937ab57ee,35,52),(0xe04e4be16090d0,35,55),(0x10ebaab612608,36,40),(0xa9213095e79ac4,36,49),(0xd63889dbaad470,36,50),(0xd659db2d6263ec,36,51),(0x126d380b7d05b,40,57),(0x18c92c7316fb8,42,44),(0x37bc7b9b2ead00,44,47),(0x446eb12ae09a9b,44,57),(0x433b063a486d40,45,45),(0x18ffe0e84c8bf,45,52),(0x7019278164ed7b,45,55),(0x4045ef55428c98,45,56),(0xf972f3a624f2a,46,46),(0x5ac281be990824,46,53),(0xbf2a2fb2e34b5,46,55),(0x1d762f12bae4c2,47,52),(0x42397610935443,47,56),(0x4a3e3ed53efa02,49,50),(0x12e76100611ac9,49,52),(0x1257efb6a6ae48c,49,57),(0x565abc8ebc1a64,50,50),(0x2624e9f4b11bb4,51,54),(0xdde00f2a1694d,51,55),(0x2fd09f20e51fcc,52,56),(0x436bead23158,54,55),(0x53e592ac992839,54,57),(0x3082fa7d12808d,55,55),(0x61ea157d7ef9ee,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 78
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
theorem conclusion : AffineWireTree.Solves t10977 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10977

namespace W113Vega13.C00.N10979
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10979
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10979.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5cc893ffb1f6c,0x1001010101120,[.raw 2 0x1f7775f 14 0x137020304013501340131022408]⟩,⟨2,0x3f23cccc30ae9c,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f0201310207020306]⟩,⟨2,0x6827af87d20d26,0x1001010100120,[.raw 2 0x1f777df 14 0x13702013501340131022402030a]⟩,⟨2,0x14815c92212744,0x1001010200110,[.raw 2 0x1f77fd7 16 0x137020135013401320231022402030c]⟩,⟨2,0xacbc794d39520,0x20101000110,[.raw 2 0x3fddfd7 14 0x12f02013401320231012c02040a]⟩,⟨2,0x1f642d53d3c54,0x110101010021,[.raw 2 0x35dddfd 14 0x135013401310224080137020304]⟩,⟨2,0x1a1b2ddbea0eea,0x110012000110,[.raw 2 0x35f7fd7 23 0x139020535053205310f2f052c041a04170a12020f1913]⟩,⟨2,0xaa863e23aee00,0x110012001110,[.raw 2 0x35f7f57 25 0x13902030414310f2f052c0a240a22021d041804170a001413]⟩,⟨2,0x8b6d967ea129c,0x10110201100,[.raw 2 0x3dd7f5f 8 0x132020131020104]⟩,⟨2,0xd6400f2de3c8,0x20110111100,[.raw 2 0x3fd755f 12 0x1320204040131012d012c06]⟩,⟨2,0x557bdbb828dc4,0x110110201100,[.raw 2 0x35d7f5f 18 0x1340132013106013701350131022402030a]⟩,⟨2,0x25c670751ca2e6,0x120011000110,[.raw 2 0x37f5fd7 25 0x1390205320f31052f0f2c0a240a2202210220021d04180a15]⟩,⟨2,0xc638f5f58469c,0x121001010011,[.raw 2 0x377ddf5 12 0x13501340131060132020c04]⟩,⟨2,0x649b1a71121be,0x1021010111001,[.raw 2 0x1f7757d 12 0x1320131012c020408012d02]⟩,⟨2,0xd52607f5bac30,0x1120011000011,[.raw 2 0x17f5ff5 23 0x1390131012c0224080533052c0a220420021d04180a0d]⟩,⟨2,0x281fc123246902,0x1021001000011,[.raw 2 0x1f7dff5 16 0x131012f012c06013401320131020408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10979.length) := [(0x2193cb6ed5e2e0,13,33),(0x722eb0f98299c0,13,44),(0x18b36267b2bc7a8,14,34),(0x1e1bd7136796088,14,36),(0x8bc27ead9cf98a,14,44),(0x5ebfa7f967efe8,14,47),(0xf93322d523e5c,15,26),(0x3fb16b3fedbc64,15,36),(0x7711b998c6104e,15,46),(0x1eddfd8907408a,15,52),(0xac3dfb03e87a8,16,24),(0x4700e6df9dd754,17,44),(0x17ac20403f80c6,17,45),(0xbe302174fdc76,17,52),(0x86f603f01df4c,18,18),(0x25d38f406a0,18,32),(0x52444d15761e7c,18,44),(0x9968e541c5de32,18,56),(0x245e327143d9da,19,44),(0xb042f71884fb7c,19,49),(0x193875d323e476,20,44),(0x2ed1219e1e507c,21,34),(0xe4c94db45a54a,21,49),(0xa19a0502f9acc,22,49),(0x5b334d4d37787c,23,34),(0x47c5a7879c52d4,23,44),(0x450973e5c7f5bc,24,25),(0x20d4a60437c5b8,24,29),(0x2d66081d3abafc,24,32),(0x1a9c22f5bb0c938,24,34),(0x1440bf5edbba4c,24,35),(0x27daf7b63527c78,24,36),(0x3d37a8db383c92,24,44),(0x75573027ebd9c0,24,53),(0x2d7117c3adc018,24,54),(0x13caa579baf354,24,56),(0x32c2974e8ced0,25,49),(0x9c961f0d83eeba,26,44),(0x1b72fcb23db02a,26,53),(0xaab34e920be0d4,26,57),(0x480c65730ea2cc,28,49),(0x42a12f79859404,29,44),(0x16a887392cd380,29,53),(0x3a924953f32f1e,32,49),(0x2ab9b1b43ef87e,32,52),(0x3d104140bf1a2,33,44),(0x47f9f12f855d10,33,52),(0x173d79c741194fc,34,46),(0x1a10771577d3a80,34,50),(0x16a059d8bf89f78,35,50),(0x2d867d9b33247b6,35,55),(0x117145a4be193b8,36,46),(0x14f4cd6aa3564f2,36,50),(0x26fd1923670dbfc,36,51),(0x91408a619f51b,39,44),(0x96fc5584a9ac8,39,49),(0x541ed15d78658,40,50),(0x904f35dc720b9,40,56),(0x6bf4b5a100e87,41,49),(0x58be8a60c7946,44,44),(0x5ab71618425e74,45,47),(0x1903919f0832e24,46,53),(0x9200acc0208208,46,57),(0x5fb8e9b14210f9,47,52),(0x8cf49f28ead8f2,48,56),(0x8e9f0e0d5f0b4c,50,50),(0x411800f0c4bc89,50,56),(0x3c5edf81b06840,51,55),(0x27c8365843a2f0,51,56),(0x92d8f1595dc625,51,57),(0x65fcaf5c8ab3fd,52,57),(0x4d1f68a78c9b06,53,53),(0xef2ba9336d75cf,54,56),(0xff502ac9431b5d,55,55),(0x285a9a220c0efb,55,57),(0x2d2317a08c57be,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t10979 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10979

namespace W113Vega13.C00.N10980
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10980.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xecdc3a1bba5cde18,0x110201000110,[.raw 2 0x35fdfd7 8 0x12d020139020704]⟩,⟨2,0xa7ca2f559184d64,0x1001010101120,[.raw 2 0x1f7775f 14 0x137020304013501340131022408]⟩,⟨2,0xf1c70b690c01a1bc,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f0201310207020306]⟩,⟨2,0x1d0e9f2c0a50ad6ac,0x1001010100120,[.raw 2 0x1f777df 14 0x13702013501340131022402030a]⟩,⟨2,0x1eb935f6988e14c0,0x1001010200110,[.raw 2 0x1f77fd7 16 0x137020135013401320231022402030c]⟩,⟨2,0x20a66a59409245c6,0x1001210111001,[.raw 2 0x1f7757d 8 0x139020704012d02]⟩,⟨2,0x67ea00b4c101c402,0x110110201100,[.raw 2 0x35d7f5f 18 0x1340132013106013701350131022402030a]⟩,⟨2,0x163d3567590b6f13e,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013902]⟩,⟨2,0x268ccfe22fbf3a98,0x110101010021,[.raw 2 0x35dddfd 14 0x135013401310224080137020304]⟩,⟨2,0x10a442a806e72004,0x12011000010,[.raw 2 0x3df5ff7 12 0x13802013901340131020208]⟩,⟨2,0xacafc0ebaccceea,0x1101012111001,[.raw 2 0x177757d 10 0x1310207020306012f02]⟩,⟨2,0x1adef29d84806266,0x20110111100,[.raw 2 0x3fd755f 12 0x1320204040131012d012c06]⟩,⟨2,0x63fdbe1b7f64f9da,0x121001010011,[.raw 2 0x377ddf5 12 0x13501340131060132020c04]⟩,⟨2,0x404685be8fb81856,0x10102001110,[.raw 2 0x3ddff57 10 0x12f0203040131020704]⟩,⟨2,0x127d0db0783e570c8,0x1021001000011,[.raw 2 0x1f7dff5 16 0x131012f012c06013401320131020408]⟩,⟨2,0x1166d1e7c948b6d8,0x1021010111001,[.raw 2 0x1f7757d 12 0x1320131012c020408012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10980.length) := [(0x4b4ef285566382714,3,32),(0x49ccdc0686e81963c,3,54),(0xa1229fa8d01934fe4,11,47),(0x72e67f93d1aed958e,12,52),(0x31909eac57cc4c136,12,57),(0x3d7be90e855c09ac,13,33),(0x4f64e28f069b8972,13,51),(0x14d2b97327eeaf896,13,53),(0xb283624962e27c98,14,34),(0x4b25e20756ae47ba8,14,36),(0x2c615d9b4625e9d94,14,44),(0x35f4ff0fa6cebc04,15,26),(0xa3a7b66de63ef5c,15,33),(0x3742cdfe396b495a8,15,46),(0x3e5922f8b0d103b8,15,57),(0x23178d0cf82e2eb44,17,34),(0xb3c7aa929d6e200c,17,35),(0x3f7718ed44fba353c,17,36),(0x26b7cf15989919e2,17,47),(0x1179c5ca7c4236a9a,17,52),(0x13ffad7d125e3a44,18,36),(0x1145e23d08047247a,18,44),(0x4678c35daf58fd5f6,18,56),(0x27abb07ff617af8b4,19,44),(0x52c15068532ff5b28,19,49),(0x10f4e6e19241cb1b4,20,44),(0x30c514ff9a7b2416,23,44),(0x7cc76f13e2568fca,23,49),(0xbd0b03d679779bd0,23,56),(0x8b1ec611b1b4dca7c,24,34),(0xa8d71d69e52f0f944,24,36),(0xb3d8358342d98d98,24,44),(0x1d2d8e5655055a418,24,49),(0x232e7e2a27cdf62ea,24,53),(0x96203c60255c55e4,24,54),(0x2420ffa1f9030946a,24,56),(0xb8c58043dcc09972,26,44),(0x2665df64e892a1d42,26,47),(0x20352db3a1243939a,26,52),(0x2386c9745893f87e,28,56),(0x8ac5cac1ac47e918,30,49),(0x30d3aa9cf61b80b8,31,44),(0x78cfd89abfad4e88,32,35),(0x194590622dac9f080,32,54),(0xb7fd9709b6994ba4,32,56),(0x6f4b9da71b3cb46c,33,33),(0x621811139f770f72,33,44),(0x1b10c33ea8e741c4,33,52),(0x67603dc96ec56222,34,38),(0x1bbca79f533743b2ba,34,46),(0x82d5d5278238fbe5e,34,50),(0xa65760879d212770,35,50),(0x1466d8f6b1f51642a6,35,55),(0x447b907a79b9af34,36,40),(0x13d82ebc5567008d66,36,50),(0x9ff735354ef2c0bf0,36,51),(0x447af3561c4ee8a8,39,44),(0x484fabc214a32bf8,39,49),(0x99334320ace0768,40,56),(0x481ca6f72a5060b8,40,57),(0xa4f915a559b35fcb,44,44),(0xab5bf31700094a6b2,45,45),(0x1f5f7de4215f96f08,45,47),(0x3a5aeadc161437a92,46,46),(0x61ebcb970560f0332,46,53),(0x14565fddd94dd975f,47,52),(0x3aab4f3a428e1da5c,47,55),(0x720d836d7e6d2f10a,48,56),(0x5a84847df0ef94d6f,49,50),(0x6ac603757816d696f,49,57),(0x40babe7410502ecaf,50,50),(0x1fce1656972c8eda0,50,56),(0x1f2ea1532afba9fde,51,55),(0x1941f524bded7cc93,51,56),(0x3d8877e3ead0f3fe3,55,55),(0xd3d4f13b8ce78e45,56,56)]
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
theorem conclusion : AffineWireTree.Solves t10980 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10980

namespace W113Vega13.C00.N10982
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10982
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10982.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x302029c5bd40,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f0201310207020306]⟩,⟨2,0x5a1ccd24d444,0x110201000110,[.raw 2 0x35fdfd7 25 0x12d0205370530052c0a240a220219061802120a0b0a000f15]⟩,⟨2,0x1c4315b3997c,0x10110201100,[.raw 2 0x3dd7f5f 8 0x132020131020104]⟩,⟨2,0xca2e77dec44,0x120101011001,[.raw 2 0x37ddd7d 27 0x1370205360531142f052c14231e22081802160210040e040d1917]⟩,⟨2,0x501ecc5e178,0x1001210111001,[.raw 2 0x1f7757d 25 0x5370530052c0a240a220219061802120a0b0a000f15012d02]⟩,⟨2,0x7505fee63e4,0x1101001210011,[.raw 2 0x177ddf5 8 0x131020104013202]⟩,⟨2,0x151cdba65304,0x1021010100110,[.raw 2 0x1f777d7 27 0x5360531142f052c14231e22081802160210040e040d1917013702]⟩,⟨2,0xbb4da27e17c,0x1121001010011,[.raw 2 0x177ddf5 10 0x135020c020b06013202]⟩,⟨2,0xeb80de729a0,0x121001010011,[.raw 2 0x377ddf5 10 0x135020b040132020c04]⟩,⟨2,0x19302e16868c,0x1021001000011,[.raw 2 0x1f7dff5 37 0x131012f012c060182374136733401b42e022802f2224620161d161a18196218300f02e819]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10982.length) := [(0x19d9b2e18cfb4,0,24),(0x22188ee3ea338,3,35),(0x3278f10816a36,3,54),(0x2dc048019c2c,13,46),(0x3b3e43cc8168,13,51),(0xa624c43dd594,14,44),(0x6830228cff18,15,52),(0x63e9e9e746e0,17,34),(0x2a2a7c5212d4,17,47),(0x525a7e26bda0,18,44),(0x19d9937d7a18,18,47),(0x7d0c8e6f9290,18,54),(0x170c769df1f4,19,49),(0x62c54fd18f90,19,56),(0x9a60849882c4,23,49),(0x9b6d5daa5a8,23,55),(0x528c1067d208,24,24),(0x2b186831b0d4,24,29),(0x15daa0b6398a4,24,34),(0x7746305eb8dc,24,36),(0x8b9a082393de,24,44),(0x125e5101f010,24,46),(0x5b5cc613a46a,24,47),(0x5fda50181520,24,48),(0x9fc579190abc,24,49),(0x6b7b52b2620c,24,55),(0xc57d5df6d83a,25,54),(0x4a8d9d7f9f48,25,55),(0x9ff82c303a8,25,56),(0x584e4a96a618,26,35),(0x3e97a46202d0,26,45),(0xe53310dacb8,26,46),(0x2183e5054850,26,47),(0x27bb716ee9bc,26,49),(0x24e027c20818,26,55),(0x676c72c08208,26,56),(0x5d3dd5c56ed8,29,46),(0x25e7453c4f4,29,47),(0x835d58affa80,29,49),(0x2b5219a0b040,29,51),(0xbab90edd9f0,29,56),(0x416649683166,30,54),(0x14565a082248,31,55),(0xaea8d2e8b0,32,34),(0x1f011c245568,32,52),(0x2bdb6efe9580c,34,46),(0x1784a4278e578,34,49),(0x9fd6c9ceb75c,34,50),(0x263376d1e675c,34,51),(0x8b5fe8091a7c,34,54),(0x143ae9930b268,34,56),(0x364ca9a96790,35,54),(0x174a3d1d9428,36,46),(0x268e5f2bb60dc,36,49),(0x4809ef4b00668,36,50),(0x3620e84793e0,36,51),(0x3cdf1813b008,36,54),(0x144b8b07024f8,36,56),(0xae270413ca2,41,49),(0x589458019ed4,44,44),(0x13035b9572144,44,47),(0xd0d096fc8a18,44,49),(0x11b253fd9fa46,44,50),(0x2933f58ac576,44,54),(0x22d0e23f36f0,44,56),(0x15c4c863077aa,45,45),(0x77e9dc43a06,45,52),(0x60e41554b5dc,46,46),(0x24eabf567948,46,52),(0x1a4986a8ee92,46,55),(0xecfd255269ca,47,51),(0x89ea74f72c89,47,54),(0x81d2c59bc480,48,50),(0xa20cab3a15ba,48,55),(0x16592c3129f82,49,50),(0x11ea496b3fd9e,50,50),(0x3fb1994d081b,50,54),(0x19815a399db6,50,55),(0x57affb96da40,52,52),(0x11789c0ba8e18,52,53),(0x2652df447098,52,56),(0x19b1fba9f664c,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10982 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10982

namespace W113Vega13.C00.N10983
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10983
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10983.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x27184cf8aec8038c74d2,0x110012000111,[.raw 2 0x35f7fd5 14 0x12e0201380131012f020c04030a]⟩,⟨2,0x12c0b75b8abb7fe0ca1a,0x10201000110,[.raw 2 0x3dfdfd7 25 0x12f020f380a2c0a24021f041a0812040f020e1e0b0a001915]⟩,⟨2,0x4426436489cfbc267fb2,0x110201000110,[.raw 2 0x35fdfd7 37 0x12d0204f13804f12c042a29280cf224281f501d039a1a02ca18281602a212089a0011e319]⟩,⟨2,0x60046728b1a5ee86e5b8,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f0201310207020306]⟩,⟨2,0x56c8c8bffc0c47b6cf66,0x110021000111,[.raw 2 0x35fdfd5 10 0x12e020138020c020306]⟩,⟨2,0x1edf856bce1dd0b0ef30,0x120101011001,[.raw 2 0x37ddd7d 27 0x1370205360531142f052c14231e22081802160210040e040d1917]⟩,⟨2,0x3714a8663a7999daad8,0x1001210111001,[.raw 2 0x1f7757d 37 0x4f13804f12c042a29280cf224281f501d039a1a02ca18281602a212089a0011e319012d02]⟩,⟨2,0x4304ffc2e2291ed583ac,0x110012001111,[.raw 2 0x35f7f55 16 0x12e02030401380131012f020c02030a]⟩,⟨2,0x7ccfb5087204baaa398,0x1001210111000,[.raw 2 0x1f7757f 12 0x138020c020306012d020004]⟩,⟨2,0x1aadcde3215249d0b98,0x10102001110,[.raw 2 0x3ddff57 10 0x12f0203040131020704]⟩,⟨2,0x2e1a5db1ad9efc67e136,0x20110101100,[.raw 2 0x3fd775f 10 0x132020135020c020b06]⟩,⟨2,0x301a32e5ae7891b0433a,0x10110201100,[.raw 2 0x3dd7f5f 8 0x132020131020104]⟩,⟨2,0x2699f1156734421ea84c,0x1021010111001,[.raw 2 0x1f7757d 36 0xa38193701873501963201a531052e01aa2c04281423301a041908183a0f02a21b012d02]⟩,⟨2,0x64dcba46f1baca2922,0x1101001210011,[.raw 2 0x177ddf5 8 0x131020104013202]⟩,⟨2,0x26e37a58f4b2499b5dd8,0x1021010100110,[.raw 2 0x1f777d7 27 0x5360531142f052c14231e22081802160210040e040d1917013702]⟩,⟨2,0x36a046af3b68aee0af0,0x1121001010011,[.raw 2 0x177ddf5 10 0x135020c020b06013202]⟩,⟨2,0x19c9f64f82d7eced6a94,0x121001010011,[.raw 2 0x377ddf5 10 0x135020b040132020c04]⟩,⟨2,0x69cb9a7326638d38d34,0x102101110000,[.raw 2 0x37dd5ff 14 0x1380131012d020308012c020204]⟩,⟨2,0x249353e1f749346d96c6,0x1012001000011,[.raw 2 0x1dfdff5 29 0x131012f012c060a380537053405330a23021f021a041802111e0b0f15]⟩,⟨2,0x3318bb47b37c419f6130,0x1112001000011,[.raw 2 0x15fdff5 27 0x131012d012c060a380537053405330a23021f021a041802110f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10983.length) := [(0x7120de24132bcbf3917c,0,15),(0x3560c95ebb746f545cec,3,13),(0x80e85acaec81a1ed2238,13,26),(0x15c41e59d0dff382b9a,13,46),(0xe3d9473827b87504dcd2,13,51),(0x1930fec081ed9945019bc,14,34),(0x17d289f2ee72aba8a304,14,46),(0x1748cec064d16a3be2c3c,14,52),(0x198bde2b6fca13f547c8,15,26),(0x6bb73bb394b70bcdfe6,15,44),(0x2027f12bb2b165ce4d6a,15,51),(0x2ca043019b0e019bff4e,15,52),(0x53b521097d02cb320568,17,34),(0x340a7497ee2c3cadcb8a,17,45),(0x1f4e3dd32b971d5c6f1c,17,56),(0x64d4e2deeef827134002,18,49),(0x7549eb0cc2f5e14d3c02,18,54),(0xaa28bda4601bb554046e,19,49),(0x58aa68bd96fcf6e16384,20,47),(0x62c3888cb56fcd6129ba,21,44),(0x302cfba595889d521430,21,52),(0xef951a8f64d2b6dabcc8,22,34),(0x58b91b43f1a66ab84cfa,23,44),(0xd0e2032ec5576c49b79a,23,56),(0x30930d529646622e37574,24,34),(0x17d16dfad6e592576b4c,25,35),(0x5eb30356675378ec7d4c,25,44),(0x199e18b70cb81d7468be,25,49),(0x23b4a9cfad2c0184624c,25,51),(0x3f37f46314e710c9c2f2,25,54),(0x71cfdb60e3d2e40cbe4e,25,55),(0x10d0ef7fd0ae3571eaa4,26,26),(0x34f1302848291f20af80,26,44),(0xb0a9728873fc26bcd68,27,35),(0x2d6e53789fc5f866a3d0,27,47),(0x23617e22d51f417e493c,28,35),(0xcafb9a599d24f2555c2,28,47),(0x3260bc9b4e9a4ef3f0f8,29,35),(0x8b10a199e31b5a6dab8e,29,47),(0xb66a8b7adb1a279dc5d0,29,49),(0x2afb490794302f7af5584,30,35),(0x2756d6cb10b569ceefb0,30,44),(0x1d09dbea7677ea5db4aa,30,46),(0x13ee49afb9161e1ca4ce0,31,35),(0x10cbbfb1dd2219b4d0a0,31,44),(0x52cdac08a918a9ffc7b6,31,54),(0x4a9bcbacab95e07b2412,32,55),(0x481ec6d4d87e13eea018,33,45),(0x20f76c55835bf5c72e3ee,33,52),(0x4eea386885ef108751ae,33,53),(0xa9d713c469040343d98,34,38),(0x123ae8944b9c678c92ec,34,42),(0x3ac5534286f59a08d84,36,38),(0x23debfa0bde65bf6ebe4,36,40),(0xe3d6d53d5ed289dfc52,36,42),(0x114316d4616dcaea44908,36,50),(0x14ed6a1331c14074643d,38,44),(0x3635fc4db3507118ab9,39,47),(0x865e1cd9de20c604a3,39,49),(0x1e147173d156dccee4be,40,44),(0xefd651750bd9d5778a0,40,46),(0x12ab5201b912eac01e4e,40,55),(0xd60067277571e105785,41,46),(0x1ede002ae6ab63194744,41,49),(0xab7657a686069461dd3,41,55),(0xadd6055297f704ccd46,42,44),(0xfaf0af7716ed65559b9,42,47),(0x13c156643fbc65734a092,46,46),(0x13d48382892d7d62278ce,50,56),(0xfc9b08d276ef644e1a81,51,56),(0x962558fcab572bcd5b42,54,54),(0x1240bbc1797de86d85c97,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10983 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10983

namespace W113Vega13.C00.N10985
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10985
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10985.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2f645cebf6180,0x20110101100,[.raw 2 0x3fd775f 12 0x132020131012d012c020408]⟩,⟨2,0x8356a8ee9ea8,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f0201310207020306]⟩,⟨2,0x3820bcb856ce4,0x110101000210,[.raw 2 0x35ddff7 10 0x12d0201360204020306]⟩,⟨2,0x172f9126bde18,0x1001010111201,[.raw 2 0x1f7757d 10 0x1360204020306012d02]⟩,⟨2,0x202fa80b1c250,0x11021000011,[.raw 2 0x3d7dff5 8 0x130020135020404]⟩,⟨2,0x17e6adfa77490,0x11012000011,[.raw 2 0x3d77ff5 14 0x1300201350131012f020402030a]⟩,⟨2,0x2ac3e68240e4,0x20110111100,[.raw 2 0x3fd755f 12 0x1320204040131012d012c06]⟩,⟨2,0x97f11a22f298,0x1001010100201,[.raw 2 0x1f777fd 10 0x13602012d0204020306]⟩,⟨2,0xf9fc7fb2cbd4,0x110210001110,[.raw 2 0x35f7f57 27 0x1340205362331192f0a2c1e240a22041d021c021a061806172317]⟩,⟨2,0x729c52f06a0,0x11201010011,[.raw 2 0x3d7ddf5 25 0xa360f2f142c0a24042106200e1d021c081906182315013502]⟩,⟨2,0xaa68141f3c54,0x2011001010011,[.raw 2 0x3d7ddf5 12 0x131012f012c020408013502]⟩,⟨2,0xc21de72cb844,0x1021010001011,[.raw 2 0x1f77f75 17 0x12c020536052d0420021d0219020f0a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10985.length) := [(0x1b1a2f2d1e320,3,13),(0xe8b6546fad030,3,29),(0xb38d169e4b38,3,38),(0x1b00eeae7d80c,3,39),(0xbe8e9f06afb48,3,45),(0x72e48c684bdd8,4,26),(0xf241078bb7fe0,4,33),(0x13a974576dd37c,4,44),(0x137c7d8568280,12,13),(0x1af60a5577787c,12,44),(0x9d455680fcb0,13,13),(0x1301d0459f248,13,46),(0x3969ca0daf454,13,47),(0x34b9582582788,13,49),(0x1159a6c7a6b98,14,49),(0x88b175f8109c,14,53),(0x11e03002f688,15,26),(0x1a7d277e86e30,15,33),(0x1c04812fde8e8,15,44),(0x122420a37a11c,17,47),(0x616354d518648,18,47),(0x45210d9282f54,18,49),(0x1192f30113680,19,49),(0x4160817a49b4,23,49),(0xc830b30c6d78,24,29),(0x12fba5df23c7e0,24,34),(0x8310ae7f2f8e8,24,49),(0x3bc0efc80cfbc,24,52),(0x292fadbf2ce3c,24,54),(0x107b56101906a8,25,35),(0x2e5130dfb653c,25,44),(0x68aeb316f950c,25,45),(0x11d46c535503c,25,47),(0x21cbd596136b0,25,48),(0x487d58fb63334,25,52),(0x197d57acb4204,26,44),(0x35d2f692649c4,26,52),(0x9375dd72fe1ec,26,54),(0x8d684338098,29,32),(0x840c34ae9bb0,29,33),(0x47903858f33a0,29,36),(0x13ad986193d68,29,46),(0x762876f33d398,29,49),(0x3472f0805e3c2,29,53),(0x6557e2c163194,29,54),(0x303788ad4c868,31,49),(0x366631467ebd0,32,34),(0xe7e1b37c12f80,32,35),(0x22dc59448f5ab0,32,36),(0x32fc8fd5313b4,32,47),(0x4b13379a49f40,32,48),(0x2cb078076854,32,50),(0x2f35635e213c4,32,52),(0x5822428cb1f0,33,33),(0x3f662172d3aac,33,44),(0x3b788f4ec59f4,33,49),(0x26cf9f5c725a0,33,54),(0x1ec957030e58d4,34,46),(0x10eadcc401b20a,34,53),(0x1bc99f093dee50,35,35),(0x106c61d41281dc,35,52),(0x10671053cf6248,35,53),(0xa4bc91380b88,36,40),(0x29c2b4e0c05db0,36,44),(0x23231b2e019160,36,54),(0x160890a32c7c,39,46),(0x2241697b1412,39,53),(0x9409fa8b7c14,40,54),(0x1189ecee65b5fa,44,46),(0x6b19f774f4baf,44,53),(0x17c5b9487c95dc,45,46),(0xe5d22c3db579e,45,47),(0x12374aa168f60c,45,53),(0x7d5e412b4c714,46,52),(0xe21a9613537f4,47,47),(0x8bfaec665a300,47,49),(0x1107b55937d440,48,48),(0x2e4f13d6a4783,51,53),(0x4b68a17706f50,53,54),(0x75016719fbb0c,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 74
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
theorem conclusion : AffineWireTree.Solves t10985 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10985

namespace W113Vega13.C00.N10987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3639ba4724d3182642a4,0x1000210111100,[.raw 2 0x1ff755f 23 0x1370224040a3505330a300a2d052c0a22061d04121411]⟩,⟨2,0x82ef7e95b413028424dc,0x1001010111200,[.raw 2 0x1f7757f 8 0x13702012d020004]⟩,⟨2,0x831214d5bd3c4ed339b4,0x1002010111100,[.raw 2 0x1ff755f 21 0x137020a3505330a300a2d052c0a22061d04121411]⟩,⟨2,0xf171d3ad38f864c8deaa,0x20110101100,[.raw 2 0x3fd775f 12 0x132020131012d012c020408]⟩,⟨2,0x630746182886b4c73260,0x110101000210,[.raw 2 0x35ddff7 8 0x12d020137020004]⟩,⟨2,0x57fc101959c9bd876c62,0x110102000110,[.raw 2 0x35dffd7 14 0x12d02013701310130022402030a]⟩,⟨2,0x29ea0064bfad79033442,0x110101000211,[.raw 2 0x35ddff5 8 0x12d020004013702]⟩,⟨2,0x288ce985b0ae7f51c566,0x110110201100,[.raw 2 0x35d7f5f 25 0x134013201310605360f310f2f052c0a22041a041902121411]⟩,⟨2,0x13eaf776aba9f145ab2a0,0x11021000011,[.raw 2 0x3d7dff5 8 0x130020135020404]⟩,⟨2,0x1895a2dad7d999243a84,0x11012000011,[.raw 2 0x3d77ff5 25 0x130020a3705360f350a310a2f04210220021902120a0c1415]⟩,⟨2,0x7997b5842608e9a557a2,0x112101000011,[.raw 2 0x35ddff5 21 0xa3505330a300a2d052c0a22061d04121411013702]⟩,⟨2,0x6f7a488809709d5afdfa,0x1001010111201,[.raw 2 0x1f7757d 8 0x137020004012d02]⟩,⟨2,0x6806c85139a3f462a02,0x110210001110,[.raw 2 0x35f7f57 23 0x1340214310f2f052c0a240a22021d041804170a001413]⟩,⟨2,0x41ab2c5391d7de53f4f4,0x110110001120,[.raw 2 0x35d7f5f 21 0x1340205360f310f2f052c0a22041a041902121411]⟩,⟨2,0x1a441269fecbae0946ce,0x1001012110001,[.raw 2 0x1f775fd 16 0x1370131013002240801360135013306]⟩,⟨2,0x636d7a961ac4d0ce1e48,0x1001001210011,[.raw 2 0x1f7ddf5 25 0x5360f310f2f052c0a22041a04190212141101340132013106]⟩,⟨2,0x79456606d03f23f3b7fc,0x110102001110,[.raw 2 0x35dff57 16 0x1360135013306013701310130022408]⟩,⟨2,0x3f1b78e012bf6f927fe,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c0205320f310a2f0a2e052d0a220620041d02190418040f1917]⟩,⟨2,0x21fa13832f736f365b20,0x2011010001110,[.raw 2 0x3d77f57 12 0x137012d012c060131022404]⟩,⟨2,0x6276ca6b19bf02c398,0x1001012100101,[.raw 2 0x1f777dd 16 0x137013501310130012f02000c013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10987.length) := [(0x152c607348cf87e88638,13,18),(0x23a739a1e1e4137b98134,13,44),(0x1cfba11d7b84937637ed4,13,49),(0xa66edcfca35ae7f09022,14,44),(0x12a8b1086dae31b96335a,14,53),(0x11f28846a531cfb3d5358,15,33),(0x5033729fea1ccf90904a0,15,34),(0x36dfd94e1480880bb5f98,15,44),(0x128aefdceb9d9b0b4468,15,47),(0x18de971044815ad23249c,16,46),(0x290bf5c0a8e6e869ec64,16,47),(0x5810305c3f959b4a6bee,17,55),(0x27b149523db336975740,18,24),(0x338c273a93f056574570,18,29),(0x1882c2de98ea1d984c,18,40),(0x14624072625c175eb0952,18,48),(0x157648ec4b19af3ae6456,21,47),(0x8c6aeca118d2c28b99ac,22,46),(0x2889ac6429178c232657c,22,53),(0x7e5e5cc8f0149f6dc346,23,44),(0x128a50a6bc24e14b9884a,23,49),(0x5b57c4bacfc3487b1278,24,24),(0x4394e0c6e3fa15295764c,24,34),(0x139b1fdd255668b6d51c4,24,44),(0x1fa17f44af0aa4b2a11c2,24,49),(0x3d3b8d459549a79241fdc,25,35),(0x33419816884a6b5dc6ce6,25,44),(0x236ab6b463d7e99286794,25,51),(0x1417142d43655ed597042,25,54),(0x4df28ba7a2b5a8fda664,26,34),(0x2487147d404b69e19d9a4,26,35),(0x11b0c92f43e1c2546a2b0,26,49),(0x1a4ef69d6bfe2dfdf11e8,26,55),(0x27aa465f0d4c1cbaada0,27,34),(0xd102cb224094cd33651c,27,49),(0x4c1f012bde2aee511d34,28,48),(0xcb7c5b00b3d4d3a6e424,28,53),(0x1abdad0cb4ddf7810c20e,29,49),(0x1241721ef71d01f1d50e8,29,53),(0x2a7f8d6669f0ada6979a4,30,35),(0x14f6e3fba6e6d638f6888,31,34),(0x126a6d5f590110a8847a4,31,35),(0x18518ba95d41463a868a4,31,45),(0x9b6c64f4c806552bbff8,31,51),(0x3c0788bda0a1b25e2140,32,32),(0x10ea3b34a06007a622d0,32,33),(0x138886cbf95c3a02aa69c,32,36),(0x310bbd70ce12de40d68c,32,47),(0xd065aefa2c5d90ab2422,32,54),(0xdb218c4864b50a0f7498,33,33),(0x5e5c3ccc360c3c96f822c,33,44),(0x256d4d1bd399c57ccebee,33,47),(0x44c12ad1ab8353eb6e4fe,33,49),(0x111306ef9389e7fcbb424,33,51),(0xe9914460a4459598d146,33,53),(0x65e6f34da302e5797f2a,36,40),(0x993995474a9d2849d62,38,44),(0x15d5a395b59409c98866,38,47),(0x23a760bc7b20428d9068,38,53),(0x1c53524b30b0ab5fe642,38,54),(0x90b9b940f36ad397439,39,48),(0x8f483732c1cedf59f19,39,54),(0x4f5e9a692ddd238fb2e,40,49),(0x36fb4fde7d913b786987,40,50),(0x255578319b5fd0595db2,41,47),(0x6bb724d53d8dc3d84c22,41,49),(0x16e9293aab4e079e0c0f,41,51),(0x69ddeb3aa824876e032,42,47),(0x1ccb314c50ae4aac4644,42,53),(0x65bdfd083df7b342470a,44,46),(0x114a2c29de031603f109e,47,47),(0x6be74cde3feffb8fdfc9e,48,48)]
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
theorem conclusion : AffineWireTree.Solves t10987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10987

namespace W113Vega13.C00.N10988
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10988
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10988.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x393cc81b78d34e7c,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x22c7d8ca4a09a414,0x11021000011,[.raw 2 0x3d7dff5 8 0x130020135020404]⟩,⟨2,0x1cd56f831dc23038,0x11012000011,[.raw 2 0x3d77ff5 14 0x1300201350131012f020402030a]⟩,⟨2,0x1815415f60e429e8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x2e4b41a1f07fe1c,0x20110101100,[.raw 2 0x3fd775f 12 0x132020131012d012c020408]⟩,⟨2,0x14bb66c22c0a68f0,0x20101000110,[.raw 2 0x3fddfd7 14 0x12f02013401320231012c02040a]⟩,⟨2,0x12a66fb13c3bcf9c,0x110110201100,[.raw 2 0x35d7f5f 25 0x134013201310605360f310f2f052c0a22041a041902121411]⟩,⟨2,0x79b278510d8f27c,0x20110111100,[.raw 2 0x3fd755f 12 0x1320204040131012d012c06]⟩,⟨2,0x99214d2fadc6f5c,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c0205320f310a2f0a2e052d0a220620041d02190418040f1917]⟩,⟨2,0x3733611c65f3044,0x110110001120,[.raw 2 0x35d7f5f 21 0x1340205360f310f2f052c0a22041a041902121411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10988.length) := [(0x1016b956c5d8a80,3,13),(0x2f6901b5e38424d8,3,14),(0x11dc605dbb9adf60,3,38),(0x8ea67b7f8ccd000,3,39),(0x12855b10080fc80,3,40),(0x2fb1612e45f2d18,3,41),(0x1300b0b4cfd690050,12,44),(0x4feb8a4d05ff7888,12,47),(0x278af021a69aba8,13,24),(0x4d29944d0188eec,13,54),(0x93139947e93908c,14,46),(0x248b8e3321b8e8bc,14,53),(0x777aa710d04c4d0,14,54),(0x13cf721c127f6548,15,15),(0x9acd17e49394d28,15,32),(0x47ab290e89235c04,15,44),(0x2306b0cab4300314,15,46),(0x4848814039fae228,16,35),(0x19a37501a2fcb810,17,47),(0x12a62cdbefd0b80c,18,47),(0x44a6e4cb764de128,19,49),(0x180491ef2b9321a0,22,35),(0x4330a464dde1f758,22,36),(0x71f3ea4a235b18d8,22,46),(0x300f1578d8e290c8,22,53),(0x2f4c092e93bcd75c,23,44),(0x821f550d4f1fad8,23,47),(0x3040facae66930da,23,49),(0x146133c0264cc988,24,24),(0x3a7b8a8334de468,24,38),(0x299d67a7a61cad5a,24,49),(0x125fd6bcd060b158,25,32),(0x86c3b9823e966f58,25,35),(0x6f99238ee3b86124,25,44),(0x2fc3d01f7a17b2c4,25,47),(0x298e14fff6437124,25,48),(0xe0bb54890875b52,25,49),(0x13ca325d7329fe38,25,51),(0xd822fc15e7a7fb8,25,55),(0x1697ff6c367a08,26,47),(0x2bc325c7c4cb2942,26,49),(0x336386f9359540b0,26,54),(0x8cca176e9c8fa10,27,49),(0x3e0f58248bfd0d4,28,46),(0x4218a8b3737acd4c,29,46),(0x4c83191bc5daddaa,29,53),(0x27e7429bb4d964d4,29,54),(0x159335f25dacee40,30,35),(0x3a036582db77fde8,31,35),(0xd470fb0514790b0,32,32),(0xec6db1dd1608ccf8,32,36),(0x116b66e3a3ac240,32,40),(0x9803889934aaa7c,32,44),(0x50fa64fd5df2958,32,50),(0x18d8b17761c34108,33,33),(0xfa17351ed660a978,33,35),(0x38ded5c1ffb41c8,33,36),(0x90ecf54cb71115f8,33,44),(0x3d8548f715c37784,33,47),(0x5d1bc62bc2e9fc14,33,49),(0xa2a432dc01ced928,33,55),(0xa6d5efbc23b26668,34,36),(0xaed00fd79bd2c1a,34,53),(0x22fbcb19d915c54,35,40),(0x1d52b6e31deea4c,35,41),(0x4c5e0eaafaf165b8,36,50),(0xb985941808306bc,36,51),(0xb1742af258c3e984,36,55),(0xcf8120bef3d72c,38,44),(0x32c1cb7bc9b90e9,39,49),(0x1392982d787ba80,40,46),(0x43d4e6c47de9e6,41,49),(0x1804db1b6de3e9e,42,46),(0x232a3612fbd8341,42,49),(0x45810cf11a2f6294,43,47),(0x6d2891328713739d,44,53),(0x59f0b81afabb59a,46,46),(0x19a0b0661710ebda,47,47),(0xcd2b3e11e5036366,48,48),(0x83e7dbdb29baeee1,51,53),(0x274e73142b8d7d04,51,54),(0x4d1b40c9a436cbaa,52,53)]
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
theorem conclusion : AffineWireTree.Solves t10988 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10988

namespace W113Vega13.C00.N10991
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10991
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10991.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xa3ae69fef278fca8,0x110101001210,[.raw 2 0x35ddf77 10 0x12d0203040136020004]⟩,⟨2,0xe235c727e20ac804,0x10102001110,[.raw 2 0x3ddff57 10 0x12f0203040131020704]⟩,⟨2,0x1c746bd761a912e08,0x110102000110,[.raw 2 0x35dffd7 10 0x12d0201340207020306]⟩,⟨2,0xa3a1791db3c6fee,0x110102001110,[.raw 2 0x35dff57 10 0x12d0203040134020704]⟩,⟨2,0x614cbb33152b65e,0x11021000011,[.raw 2 0x3d7dff5 12 0x1300201360224020b020308]⟩,⟨2,0xcab78b87620e075e,0x11012000011,[.raw 2 0x3d77ff5 14 0x1300201360131012d022404030a]⟩,⟨2,0x1f3d140210e6a5d70,0x111021000011,[.raw 2 0x357dff5 12 0x130020b0401360224020306]⟩,⟨2,0xe49b834a7546107e,0x1001010110201,[.raw 2 0x1f775fd 10 0x136020004012d020304]⟩,⟨2,0x1809ae528939e51ca,0x10112001110,[.raw 2 0x3dd7f57 10 0x12f0207020306013102]⟩,⟨2,0x3bd3c94596826eb4,0x111012000011,[.raw 2 0x3577ff5 16 0x130020b0401360134012d022404030a]⟩,⟨2,0x487f52bfdd088a48,0x1101010110201,[.raw 2 0x17775fd 12 0x136020b020006012f020304]⟩,⟨2,0xa1ec5bee9dddc3a,0x20101000110,[.raw 2 0x3fddfd7 31 0x12f0232360531052e3c2c0328322332221221061c041a060f020d6e0b5f1b]⟩,⟨2,0x130b889a7f991e448,0x1001010110200,[.raw 2 0x1f775ff 21 0x13602053505330a2d0a220221041f041214031411]⟩,⟨2,0x2a6addbc88316af2,0x10121001011,[.raw 2 0x3dddf75 12 0x13002240203060136020b04]⟩,⟨2,0xa9363d7e242ad740,0x110121001011,[.raw 2 0x35ddf75 12 0x1300224020b020308013602]⟩,⟨2,0x100a02573df4b3dc0,0x20110101100,[.raw 2 0x3fd775f 12 0x132020131012d012c020408]⟩,⟨2,0x10976761080c8160,0x120110101100,[.raw 2 0x37d775f 14 0x132020b040134012d012c020408]⟩,⟨2,0x6abd535e0f1c905e,0x10110201100,[.raw 2 0x3dd7f5f 8 0x132020131020104]⟩,⟨2,0xf97b6d387e9c4fd6,0x110110201100,[.raw 2 0x35d7f5f 10 0x132020b040134020104]⟩,⟨2,0xa7a61441c4b8b09a,0x1001012111001,[.raw 2 0x1f7757d 10 0x1340207020306012d02]⟩,⟨2,0xc0e6da6201538c18,0x1101020110100,[.raw 2 0x177f5df 12 0x136020b0401300224020306]⟩,⟨2,0x8da6b1ab76d4b0fe,0x1121010001011,[.raw 2 0x1777f75 29 0x12c020b043c3605353c343c323c2f02290a2414211c20041d02197d17]⟩,⟨2,0x7b9e009aa1ff2e9e,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1340201040132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10991.length) := [(0x420ed0ab68830fa4c,3,29),(0xc7a022a7c151ecf0,3,32),(0x2267b99b4db21908,11,40),(0x147dd7c2568868d48,13,35),(0x20f560c61f46a1090,15,32),(0x3319e2b07673d449e,15,44),(0x574b037d850c9e2a,15,53),(0x4fe7c2d6210fd7310,16,53),(0x12af9c6734acd708c,17,29),(0x9e02f562b5a2e690,17,34),(0x7ce5db81a37356e6a,17,47),(0x184b090d18ee87bd0,18,18),(0x16d2f798ef856ae20,18,24),(0x42225aab1ad3d7c,18,40),(0x6174babc1b6f0a64,18,53),(0x38f364ec45f7d9b6,19,49),(0x23fd65b54fcbb5192,19,52),(0x221bbb7b7b2b737b0,19,53),(0x1d5dd300bb0bd97dc,19,54),(0x7ad30bbdb9a22bfc,22,53),(0x8672ffbf4f91656d2,23,44),(0xabc45c5a04fba3c8,24,24),(0xf76d02521ce122d0,24,34),(0x9aa67b3d8fdd5c21c,24,50),(0xf89d1fa7d4f8a138,24,51),(0x5c81c0bb31d684eb0,24,52),(0x470dd79cd224460f4,24,53),(0xa13bb0686effd7ec4,25,35),(0x6ee18fcd060e5656,25,44),(0x304eafbe1d61cabaa,25,47),(0x15272b48e65b09a5a,25,52),(0x4378206750f63660c,26,44),(0x775f1a4b237fdf1fe,26,54),(0xae77ac491ac98e274,28,36),(0xfc00318d00bd8d34,29,33),(0x903676c5de6c66212,29,49),(0x265cecde6fc24f8b4,29,53),(0x841cec16baba6bc6a,29,54),(0x6d7f90db63a189950,30,35),(0x8f44324d5008451e,30,45),(0x308bf675ffe3caefc,31,44),(0xb8e0358d0889b24e2,31,45),(0x660f6bc60b2a8b10,31,47),(0x74a893bc0b94d6c4c,31,49),(0x5df1b7364204eed8a,31,50),(0x17881cad92c2ff15e,31,51),(0x10a0e7fcb5c286be8,32,32),(0x14252c4a4977bd338,32,36),(0xded63106f0a29026,32,44),(0x5d4147a141b3c6e90,33,34),(0x14d4d5b1def1fbb8a,33,44),(0x33e1171ef554f7fa,33,45),(0x5f4a6b2a5bd3c48b0,33,53),(0x6eaf4cb2879af07a,34,38),(0x3efe28060820b6f6a,34,46),(0x217bcf9be2086c6ae,34,53),(0x108519c5b6bfa143d0,34,54),(0x59de38db18940390,35,39),(0x11d1523f6739ef488,36,40),(0x21ead38832f1c3c170,36,51),(0xc110ce7fb64ad734,38,44),(0x97f9453726f9c16,40,50),(0x796ff205d1dbbe71,41,52),(0x9220f1acac600819d,44,46),(0xb55a29ec46d762f9,44,54),(0x2cdff3a759ec95946,47,47),(0x1058d5d8fe82d51bee,48,48),(0x321d286a57002f12d,50,50),(0x6e60069638d0f228c,53,53)]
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
theorem conclusion : AffineWireTree.Solves t10991 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10991

namespace W113Vega13.C00.N10993
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10993.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x108d8ea6d6f246d0bc,0x111021000011,[.raw 2 0x357dff5 10 0x130020b040137022404]⟩,⟨2,0xa713cd257a394e74c,0x111012000011,[.raw 2 0x3577ff5 16 0x130020b04023701360131012f02240a]⟩,⟨2,0xee6d4b44ed16cfb88,0x110102000110,[.raw 2 0x35dffd7 12 0x12d02013701360134020708]⟩,⟨2,0x4933634935ddb2f76,0x20101000110,[.raw 2 0x3fddfd7 27 0x12f0214370a310a2e142c01280a231e220421041d040f140b2317]⟩,⟨2,0x34ff50d7e4a330d3a,0x10112001110,[.raw 2 0x3dd7f57 12 0x1370136012f020708013102]⟩,⟨2,0x5ea7e291eee0f88f2,0x10102001110,[.raw 2 0x3ddff57 12 0x1370136012f060131020704]⟩,⟨2,0x26a4eb030f9d73bb8,0x110102001110,[.raw 2 0x35dff57 12 0x1370136012d060134020704]⟩,⟨2,0x3466f11e537efd8be,0x10101200011,[.raw 2 0x3dddff5 41 0x8cc364b3506873406a03206872f01c82e022a082964240af822321d01e6195a130b911b0137020b04]⟩,⟨2,0x2815f25270f154f18,0x110101200011,[.raw 2 0x35ddff5 37 0x39036643401fa3201af31642e02932d012a0429322404a6220a1d46191e13048d1b013702]⟩,⟨2,0x320008429088e7f26,0x2111001000011,[.raw 2 0x357dff5 12 0x131012d012c060137022404]⟩,⟨2,0xed925d8be0d717904,0x10110201100,[.raw 2 0x3dd7f5f 8 0x132020131020104]⟩,⟨2,0x6591b77cc5350beae,0x110110201100,[.raw 2 0x35d7f5f 10 0x132020b040134020104]⟩,⟨2,0xb4fbbd09ed54a868e,0x1001010111201,[.raw 2 0x1f7757d 8 0x137020004012d02]⟩,⟨2,0x1760280e84cb6bd9c,0x1101012111001,[.raw 2 0x177757d 12 0x13701360131020708012f02]⟩,⟨2,0x6ef0dd3dba0c7cada,0x20110101100,[.raw 2 0x3fd775f 12 0x132020131012d012c020408]⟩,⟨2,0x5515e88fd52b1360,0x120110101100,[.raw 2 0x37d775f 14 0x132020b040131012f012c020408]⟩,⟨2,0x31a00a9ac993e86a8,0x1100120111100,[.raw 2 0x17df55f 10 0x1370224020b06013002]⟩,⟨2,0x91f28460568f5431e,0x1001010112100,[.raw 2 0x1f775df 6 0x13702013602]⟩,⟨2,0xa7c3fe115eacadab6,0x110201001011,[.raw 2 0x35fdf75 23 0x136020a3505320f310f2d0a22041d02190e1814071913]⟩,⟨2,0x3204ab5ea2b5cf33a,0x1121001010011,[.raw 2 0x177ddf5 12 0x131012d012c020408013202]⟩,⟨2,0x18c23e3863cf31948,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1340201040132020b04]⟩,⟨2,0x4dfec0fec5049dfa0,0x1121010001011,[.raw 2 0x1777f75 29 0x12c020b04053514340a32142f0a2e0a220a20061d04190618040f2317]⟩,⟨2,0x2a63ee4044ee54030,0x1001012110100,[.raw 2 0x1f775df 12 0x1370134012d020708013602]⟩,⟨2,0xefffa65d62253bfe,0x110102001011,[.raw 2 0x35dff75 12 0x1360201370134012d020708]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10993.length) := [(0x4ccc54ef99e9a5272,13,44),(0x2aeb72541c8085c7fc,13,54),(0xd82fb319d03d3ecf4,15,32),(0x1d134b0cb32c6a2cc,15,34),(0x170bd2d0cdef969b18,15,44),(0x3a1d76cda3f2cd5f00,15,53),(0x19f22b60e053256414,16,55),(0x913763c3ead830562,18,53),(0xfda62a4257f80f062,19,47),(0x32fff5d11b3247e964,19,49),(0x45ba8df8b9df88926,19,52),(0x3642cb5c74e836f8a,19,53),(0x894d56df9b7031d94,20,55),(0x13cab936117e43989e,22,53),(0x3051423a540f547f48,23,44),(0xf5f6001ff98f771e8,24,24),(0x1222f171d39f81978,24,40),(0x2a18f4d1954b43673e,24,50),(0x2b2d8d6a877a6c763e,24,51),(0x41d7965a96a5af758a,24,52),(0x5a2b8359ab0ff7d254,25,35),(0x200bd7726f9006cf00,25,44),(0x65888c626af7bfe2,25,47),(0x1ecd9919680604a526,25,49),(0xc76f3e2a24f30a138,25,52),(0xf433ced8b16a25242,26,45),(0x19492e10473969ccee,26,55),(0x15f90eaa8ca7732de0,27,49),(0x64a03e07fdb2895710,28,36),(0x18927e3fe0a5587b0,29,32),(0x7c7bf7f3fbf6887e8,29,33),(0x303822b8647cb2cc48,29,36),(0x1b19e3374edc2b5898,29,49),(0x3c268b49b868951174,29,52),(0x555dd6235cb9177b46,29,55),(0x34e5b768146f3c10dc,30,35),(0x500ab729d33b64bb4,30,45),(0x76e8cff637e83c512c,31,34),(0x133fe58247c33341e8,31,44),(0x5756c4013a2be90a7e,31,45),(0xd8e85935ecdc37dce,31,48),(0x46e09db0c70afc3112,31,49),(0x11fd7c9c36ba5a001e,31,50),(0x5551caf6d85555d8e,31,51),(0xb21ba951243b85e80,32,32),(0x1d4b21b5b2a59a88,32,33),(0x1663c6942b501ee664,32,34),(0x16a617e64eec44f25a,32,54),(0xfdb92c384d195d16a,33,44),(0x33ce9aff7ce064f038,33,53),(0x3bb679b4eebc9bf99e,33,54),(0x936ca967eaee055c72,36,51),(0x2849175dbc6d09f,38,44),(0x2f6868dbc4eca6558,38,54),(0x324dad86b8de083e,39,46),(0x1de7a76e8025b7df4,39,47),(0xeedbc7a2c40e5d4,39,48),(0x15922ac522a2ec22,40,40),(0x27f8d9a28a636f399,40,50),(0x68c392c4768a19d5,42,45),(0x1ff76e9db585b6f34,42,47),(0x21586692656e371c2,42,53),(0x2b2cce052935571bea,44,46),(0x1109d4972c097e0098,44,55),(0x603cbae97edf5f2482,46,48),(0x1d7f2f09469e2a08d7,47,47),(0x727b24a256530c6ce7,48,48),(0xf27d277c6690d53ad,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10993 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10993

namespace W113Vega13.C00.N10995
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10995
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10995.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1d76448b47d60,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x16361f7d96be34,0x10101000120,[.raw 2 0x3dddfdf 10 0x12f0201380222020306]⟩,⟨2,0x1a98d348c07d8,0x110102000110,[.raw 2 0x35dffd7 12 0x12d02013801340132020308]⟩,⟨2,0x27b9efa6d8dcc,0x1101010110021,[.raw 2 0x17775fd 10 0x138022204012f020304]⟩,⟨2,0x2c7d4602723ec,0x110110201100,[.raw 2 0x35d7f5f 10 0x132020b040134020104]⟩,⟨2,0xcc56b162c5180,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0xb196166158fd8,0x1101021010011,[.raw 2 0x177ddf5 6 0x13802013202]⟩,⟨2,0x260672c0ded00,0x110102001110,[.raw 2 0x35dff57 12 0x12d02030401380134013206]⟩,⟨2,0x67a2f25c0c73c,0x1021001000011,[.raw 2 0x1f7dff5 14 0x131012f012c060132020b020406]⟩,⟨2,0x4f0e3fc1003a4,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c020a350f3219310a2e192d0a220e20081d06190818040f2d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10995.length) := [(0x21fc948c73f368,1,52),(0x2e92dfe584c520,3,15),(0xcfd895d3eb1100,3,35),(0x4fce12d96ec6c,3,40),(0x50cd831579480,4,32),(0x728f032c8c948,4,49),(0xc7a31cf98b7dc,4,52),(0x1e53b70f874c30,11,26),(0xde5823afdccb20,11,53),(0xcfb84c3020378,13,44),(0x25afc36326d94,13,48),(0x10044816ba8818,14,44),(0x1170db6c4ea614,15,52),(0x142cdcd92ba4c,15,53),(0x31cf588e34a20,17,44),(0x13b4b21b97d4d0,18,53),(0x24a67eee95b6f0,24,24),(0x2c3c9af403acd0,24,35),(0x82eb408975c4,24,39),(0x46d7e3df7aaa6c,24,44),(0xdc506f864e5d4,24,45),(0x7b1bdcc3c1d3d8,24,47),(0x23bf55410b141c,24,48),(0x7fe8ba285acfe4,24,49),(0x4c0ca39f459f34,24,50),(0x2b73d73b588390,24,51),(0x31d98af2118874,24,53),(0x9fb048af4214c,25,44),(0x3dcad63311190,25,45),(0x1184c2677291f0,25,48),(0x2f27b428a7988c,25,49),(0x559f0f4ab3c10,25,51),(0x75a1b3507f740,25,52),(0x231ffa37dcbb20,26,35),(0x2fa9d46b9f98,26,38),(0x1b42816426c404,26,44),(0x1839131de8dc40,26,45),(0x36415c2b6a3fc,28,53),(0xac04251eb0928,29,32),(0x673a3cb3afdc,29,38),(0x30f9b81a9145e0,29,49),(0xebaa152927b08,29,52),(0x9ddd38be7e744,32,53),(0x10659d9b6f909c,32,55),(0x6b50bf7efe2b4,33,44),(0x696f7d1891fd2,33,53),(0x3e03e9a01c66c,34,38),(0x7bb6efa835b7c,34,46),(0x2c14967ce58dc,34,50),(0x3cd4206ad2c544,34,51),(0xc3c16d937b2ec,34,52),(0xbf1d59f515c7ba,34,53),(0xb2d575284a2588,35,35),(0x3b364acca9154,35,39),(0x2c0bb00000c480,35,46),(0x255680547fecac,35,48),(0x280fbe45e8ab30,35,51),(0x1e056dd7d18b1c,36,52),(0xf262deeb2cf4,38,44),(0xef3439bed68e,38,48),(0x66b1fb01a4dc,38,55),(0x18693c4f8d872,39,48),(0x286d641602aae8,44,44),(0x78a6ea7892c782,44,47),(0x3e36e2a871c9d8,44,52),(0xf5491f4ac1716,44,53),(0x1ca5570f1bf666,44,56),(0x26246e3c4d2322,45,47),(0xbf5e865d30dfc,45,56),(0x152623f613296e,47,49),(0x4c3a22e1aac64,47,51),(0xab8e9293a3480e,47,55),(0x1b7c627918617c,47,56),(0x22927849ba02cc,48,48),(0x4863c06750f54,48,56),(0x2e64d50e2fb7a2,50,50),(0x11c2a9c2439c1c,50,53),(0xc11ecd3b4a932a,50,55),(0x450e2d46a17bdf,51,53),(0xb5ca2faf79ba4e,51,55),(0x2c6b10c8e94bb4,52,54),(0x27cee8e1c1414b,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 76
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
theorem conclusion : AffineWireTree.Solves t10995 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10995

namespace W113Vega13.C00.N10996
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10996
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10996.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xf96d7c4f17480f8f121c,0x10102001110,[.raw 2 0x3ddff57 10 0x12f0203040131020704]⟩,⟨2,0x29214575ce7f8306ae6,0x110102001110,[.raw 2 0x35dff57 10 0x12d0203040134020704]⟩,⟨2,0x15f399c997110411eb21a,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x142e45d00f3d76369376e,0x121011000011,[.raw 2 0x3775ff5 12 0x130020b040138020c020406]⟩,⟨2,0xbe411ebf27653dcaf6b4,0x20101000110,[.raw 2 0x3fddfd7 29 0x12f0214380a310a2e142c01280a230a22041a0418040d3c0b28042319]⟩,⟨2,0xa2540c9f43a53a54eb68,0x1001210110100,[.raw 2 0x1f775df 27 0x53705350a310530052e0a2d0a22021d02190e18020f1417013602]⟩,⟨2,0x68d7d01bbd7f2559932a,0x10110201100,[.raw 2 0x3dd7f5f 8 0x132020131020104]⟩,⟨2,0x1f6eb9aecdbc901c5924,0x110201001011,[.raw 2 0x35fdf75 27 0x13602053705350a310530052e0a2d0a22021d02190e18020f1417]⟩,⟨2,0x5361007f227ac8b556c8,0x20100101100,[.raw 2 0x3fdf75f 22 0x1380202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x87849f3e382910320806,0x10100201100,[.raw 2 0x3ddff5f 25 0x138020531041e021b041a0a1902130212020f040d280b2315]⟩,⟨2,0x5f958eddbf8e7bedc9c2,0x110100201100,[.raw 2 0x35dff5f 24 0x138020b04012a01290128012701261421141a461901af11]⟩,⟨2,0x2a1fbb4439158e9e1be8,0x110110200110,[.raw 2 0x35d7fd7 12 0x12d02220207060134020304]⟩,⟨2,0x90782f52c9b0f9e8f36,0x1121011000011,[.raw 2 0x1775ff5 10 0x12b020b040138020404]⟩,⟨2,0xfdaa6efe7941ae24e8,0x1001012110001,[.raw 2 0x1f775fd 10 0x134020704012d020304]⟩,⟨2,0x2aa14a5a82a2b9894442,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110138020b04]⟩,⟨2,0x20c85f6f6dcc7cfe3cc4,0x1021001000011,[.raw 2 0x1f7dff5 14 0x131012f012c060132020b020406]⟩,⟨2,0x25eabfb23488e6d1f2d8,0x1021010110100,[.raw 2 0x1f775df 23 0xf3805350531052e052d1423021d0a18080d0f13013602]⟩,⟨2,0x5459ab4a02cefb90ef1e,0x1121010001011,[.raw 2 0x1777f75 23 0x12c020b04053505320531052f0420021d021902180a11]⟩,⟨2,0x1cb1b29ac1cd777cbaf6,0x1121010111001,[.raw 2 0x177757d 29 0x14380a310a2e142c01280a230a22041a0418040d3c0b28042319012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10996.length) := [(0x9207136aadcfc7766400,3,13),(0x1ebbd798fdc5b199801c,11,42),(0x7484a0385cd09af3004,13,17),(0xa71dfaa01b7ceafa248,13,18),(0xb246444afd0d85dba642,13,44),(0x5f62bfec6e7a49c49b90,13,52),(0x1343438fb7126e21a8f84,14,54),(0x145879deb915d827aadf0,15,32),(0x36a0a28e46aa469a5a576,15,53),(0x668cb673ca3ad13412e8,15,56),(0x1120d46dea73592f783f2,16,46),(0x69a3aa917c3573aa186a,16,49),(0x2a55985c4b002dc1204a,16,53),(0x105a1d94452cea8d30614,17,45),(0xc0c364e433471d6e018,18,18),(0x17c4227e6309acbe44166,19,46),(0x170d7dbd20bfe7680ed96,19,49),(0x11cf71a1c2c938817071c,20,46),(0x8733d4c4c5ebca69570,21,53),(0xc7d101cd85a686e5e2f8,22,53),(0x506bf8d05a2220b1c282,23,49),(0xcdb7d252977bff75b134,23,52),(0x4190b79335de2f608eba,23,53),(0x1e9742f0084584da68c0,24,24),(0x57d9100c835a733192a0,24,38),(0x320530cc93bc6a5899dc,24,40),(0xe5f9865b13790074f2c,24,42),(0x17642066603cae7c08074,24,48),(0x7c6deb95893e2752ff4e,24,52),(0x75cc5dfaf3e486693b48,24,56),(0x152cd6997e16e6b977f74,25,35),(0x20ec143d4bfc1188d968,25,48),(0x27d6c3e4ff555a66b2ae,25,51),(0xc7bf3f80bd758a2eab12,25,52),(0x6f64ebb595caa347af8,26,39),(0x4a3559366ed1e88972da,26,44),(0x83a1409c644152a80f76,26,47),(0x3da162b2733f36797fca,26,48),(0x8355e3a09ff44b734af0,26,53),(0x146d2f4335c440bd845da,27,48),(0x396be765f56f6a1e9c9c,27,55),(0x7290ebbb3070e5baf00,29,40),(0x27e096ab73def7ed45ae2,29,46),(0x137ac06d415e93ba963a8,30,35),(0xc17988a4eff5efd5e9b6,31,44),(0x228e06e466bf8afe5fbfe,31,49),(0x75403cd6a6494fe8aa5a,31,51),(0x1709659c4112471b0235a,31,53),(0x37a22cadd6dcb209e00c4,31,56),(0xd8fe60a27ced3dcd6388,32,32),(0x4a160f755147b9e2ba58,32,33),(0x2f76862566b45bbaeb456,32,54),(0x6adc9e311fe9040d511e,33,44),(0xb2e0717a60d3acf2a9c6,33,49),(0x1eb01dde034eafd106084,33,53),(0x28596597d5e5ed816834a,33,54),(0x11fd49e4d3dc64b1b186,35,39),(0x4f6a84f5264583745f04,38,44),(0x2edfdc5b6de4c3b13e6d,38,55),(0xb4099aea5ab3517c67b,39,51),(0xaf69719f373f0fd2262,39,53),(0xd0b965809ea781f4bb3,40,44),(0x5455573c26636dc3de65,40,55),(0x1a4a6aa444509b172719,40,56),(0x2c955c09c99e05c54c68,41,49),(0x9ab8247002da5d8b1dd,41,52),(0x62b2c193ed813e0e6a1,41,56),(0x12e00234baedb703d66,42,46),(0xe13242d5395238f4fca,42,53),(0x8281b244390e6a912f42,47,51),(0x3a027c4e9bb3ec28597de,48,48),(0x646990df6ff8055a2b1a,49,54),(0x1abc761ffbb585799d527,50,56)]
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
theorem conclusion : AffineWireTree.Solves t10996 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10996

namespace W113Vega13.C00.N10998
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10998
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10998.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x7a6e576de398e4,0x110102000110,[.raw 2 0x35dffd7 10 0x12d0201340207020306]⟩,⟨2,0xfd6c24508b9848,0x11021000011,[.raw 2 0x3d7dff5 8 0x130020136022404]⟩,⟨2,0x5c0d59a2b2dc38,0x110102001110,[.raw 2 0x35dff57 10 0x12d0203040134020704]⟩,⟨2,0x4f0cb98f8aa918,0x1001012111001,[.raw 2 0x1f7757d 10 0x1340207020306012d02]⟩,⟨2,0x3ef5c351cebf64,0x20110101100,[.raw 2 0x3fd775f 12 0x132020131012d012c020408]⟩,⟨2,0x46e209f2a81cac,0x10110201100,[.raw 2 0x3dd7f5f 8 0x132020131020104]⟩,⟨2,0x312212062946e8,0x10101000211,[.raw 2 0x3dddff5 8 0x133022404013602]⟩,⟨2,0x3f01805a700128,0x1101010111200,[.raw 2 0x177757f 8 0x136020133022404]⟩,⟨2,0x5c075342242c5c,0x110012000111,[.raw 2 0x35f7fd5 16 0x12e02013601350134012f012c02240c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10998.length) := [(0xdf51b7de5f0ee8,3,29),(0xe30ec2462043b0,3,32),(0x3e3a60003e00d18,3,44),(0x7b2eddfa001838,11,33),(0x2a040d9efabae8,13,26),(0x1d33aa9c88a030,13,33),(0x3368672d44dab0,15,15),(0x3930da944424a0,15,33),(0x29f196dd7b42670,15,36),(0x1afb277736d8988,15,44),(0x16c3a438cc688c,15,46),(0x89b724c53f248,16,34),(0x286c29897d9b86,16,44),(0x867f3ec16d3890,16,46),(0x10d2fa0bf81f680,17,34),(0xaa41f03d59c3dc,18,44),(0x28b35be12620a0,22,36),(0x4ed3a987a79d3a,23,44),(0x13f99a8e0f997b0,23,52),(0x415c6983cade968,24,34),(0x161207dee57161c,24,45),(0x490cccfae1ad8,24,46),(0x59a6b480514f84,24,49),(0xf5735ebd489920,24,54),(0x3bed2e3318e1d50,25,35),(0x2597405b700c9e0,25,44),(0xbc3ab1a60a103c,25,47),(0x690a220d72d344,25,52),(0x120a21e44161c20,26,34),(0x160fc96bc2ed086,26,44),(0x6154ca746f90b0,26,45),(0x4a271df3172190,26,46),(0x2b0f23e52c7a70,26,47),(0x79c53908b12c74,26,54),(0x9fe63a1527d80c,27,46),(0x3a223a181114d10,28,36),(0x179f8f87e40e8dc,29,36),(0x2bd0328f293340,29,46),(0xa8103938926628,29,49),(0x1bf195756f4ebc4,29,52),(0x1df9c05180173b4,29,54),(0xa06090a944ac88,31,34),(0x164f36b5cc9cd60,31,44),(0xfa8e0dddded630,31,48),(0x5d6148f9a85e70,31,52),(0x12338d6375f1f8,32,32),(0x3292a33ae614cb0,32,35),(0x1116f41771f6e38,32,36),(0x248c96e7866aa44,32,44),(0x4f3bbf2cd6f454,32,47),(0x4bbe5a1c2f5f00,33,33),(0xff81075b327718,33,35),(0x1c1a31856afc984,33,45),(0xb0f7efd0c5d168,33,54),(0x929bacf3a31224c,34,36),(0x5554295460651a8,34,46),(0x7741eb651267874,34,54),(0x3dfee9fa4dfb860,35,35),(0x16baeae6a2c4f8c,36,50),(0x5354611595d2a7e,36,51),(0x70bfd8450b18778,36,52),(0x396ae2ce3302d,39,44),(0x9a5e0c3c7b8fe,39,52),(0x1131a93121f2cd,40,44),(0x15c5040ca80f8a,40,47),(0xa5eb88968367a,40,50),(0xbef5ec1166c44,41,46),(0xefe0837c23066,41,52),(0xbd3c64574ceec8,44,44),(0x2d92ae73b255354,44,52),(0x61e20bc25505174,45,51),(0xcce33acca1484,46,47),(0x6d33555332a818,46,50),(0x4be07d1c2a9eda,47,50),(0xd8fcdd78565f0,47,52),(0x21534f6a04a2cc4,48,48),(0x1dc76f70d9d073e,48,52),(0x7197a5a4fadd6a,48,53),(0xbfbabe65789562,50,50),(0x14d52f920e9e52a,51,54),(0x2744e18384a1fcc,52,53),(0x1eecddebe00c7a0,53,53),(0x111be7e813f7b38,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10998 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10998

namespace W113Vega13.C00.N11000
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11000.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x7e0b662c7a7d6f4444,0x10201000011,[.raw 2 0x3dfdff5 25 0x136020535041b041a0a18021202110210040f020d280b2315]⟩,⟨2,0x433398551ab2306630,0x110201000011,[.raw 2 0x35fdff5 24 0x136020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x14226d83c8994a843e,0x110201000110,[.raw 2 0x35fdfd7 29 0x12d02233705360a311e2c01283c243c220c1d0a1932180a126e007319]⟩,⟨2,0x476dc539d85d370358,0x10102000110,[.raw 2 0x3ddffd7 30 0x12f02553719355531012801260a1f141a0a1918180a120a0f0a0e018719]⟩,⟨2,0x8f720b046e7d05ac5e,0x1021001000011,[.raw 2 0x1f7dff5 23 0x134012d012c060537052e0a220220021d0418020f0a0f]⟩,⟨2,0x3148f8ea77953fdd38,0x1021001010011,[.raw 2 0x1f7ddf5 14 0x134012d012c0204080132020b04]⟩,⟨2,0x39ab518477087c1a3e,0x110021001011,[.raw 2 0x35fdf75 19 0x1370205360531052e052d0a220818020d0a0f]⟩,⟨2,0x2463e7a92bf3f49f2e,0x20110101100,[.raw 2 0x3fd775f 12 0x132020131012d012c020408]⟩,⟨2,0x15f55eb4736368016c,0x1001210111001,[.raw 2 0x1f7757d 29 0x233705360a311e2c01283c243c220c1d0a1932180a126e007319012d02]⟩,⟨2,0x449696072cbf4f1058,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110136020b04]⟩,⟨2,0x2464429652c268e7a6,0x1101210111100,[.raw 2 0x177755f 25 0x535041b041a0a18021202110210040f020d280b2315013602]⟩,⟨2,0x20e0371596c8309ba8,0x10110201100,[.raw 2 0x3dd7f5f 8 0x132020131020104]⟩,⟨2,0x3b39c12e28f7193d40,0x110110201100,[.raw 2 0x35d7f5f 10 0x132020b040134020104]⟩,⟨2,0x8f423821c0d130034,0x1021010111100,[.raw 2 0x1f7755f 21 0x533052c0a2302200418020f020d0a0f0136020b04]⟩,⟨2,0xd7395ab20c700544,0x1001012111100,[.raw 2 0x1f7755f 29 0x23371434142f052e1e230420041a18180811040e060d28170136020b04]⟩,⟨2,0x170a666e3a6a2aeffa,0x120011001011,[.raw 2 0x37f5f75 21 0x1370205330a310a2f052c0a22021d0418040f0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11000.length) := [(0xb20c7f0aac0185840,11,38),(0x183ef5e77c88faefb8a,12,44),(0xdd9dde51b5eb13688,13,24),(0x138d5712575a1bc28ea,13,44),(0x3b9be53918444d60e6,13,51),(0x7091e73257a277370e,13,53),(0x140fa8b47f83598a516,14,44),(0x6ce3a73304446b8816,14,51),(0x3409d3fc6d6511f19e,14,52),(0xd7ffc78f33c961358,15,32),(0x6b4b43396196ae0588,15,33),(0x10adca87c194e314650,15,34),(0x3d6c35766541272c06,15,44),(0x285844556fa456b0d4,16,51),(0x3fe85edabe9cf1a1dc,17,44),(0xffde947e3bf60e00e6,17,45),(0x17c3802bdf66c79f1c,18,44),(0xf9ae721ddb637a3d8,18,49),(0x5b7af0ff4f9aaf20b6,18,52),(0x26c6a7430b599ff93e,19,44),(0x6acb3c33695dbef282,19,51),(0x38c5ec3135dd93b6a4,20,52),(0x1580e8505c4905f32e,22,47),(0x218fb9708aa35496c0,23,49),(0x932f7084d9b4ed1228,24,35),(0x1c4f8f90052da2fe10,24,38),(0xa0c04cb961423f0736,24,44),(0xa171972f18e60f09e6,24,48),(0x1ee472c8ff7645ff2e0,24,52),(0x25bbcebeff6ae65b954,25,35),(0x1bc7f796f6e1bd2460,25,51),(0xbdaef2e3e29d3e21f0,25,55),(0x10b790820a99191d384,26,44),(0x1e2e0a3aa632d0bd5b2,26,47),(0x1f05a641377cf8c5e46,26,52),(0xafeed4f3a33894302,26,55),(0x53ed7bb390678ed15a,27,47),(0x57e65f102c49a11382,27,55),(0x687098d35318490e2a,28,55),(0x980f257b0308e71c,29,29),(0x43547796b355fae94c,29,32),(0xb2668f50919ac82a06,29,47),(0x1c8113be5608650fa68,29,52),(0x7367f3fa1821fe34ce,29,55),(0xf008b901e0b7838668,30,35),(0x137f3f75736c22b89f4,31,34),(0x1bcbbfeb692a2a8ffac,31,35),(0x85d55c9526e4059c06,31,55),(0x2f697a3ec4373c6a1c,32,32),(0x4952b51e87c022fb0,32,33),(0x15a0fcc4ffeed181ece,32,55),(0x78bc92f3cae21b718,33,33),(0x67133413a02d2e99e4,33,34),(0x4b058d7f3c0dae1c7a,33,46),(0x7dcec56ffedf8cbd00,33,49),(0x14b8e24856586f81e1e,33,54),(0x643909cc39d694844,34,42),(0xd084fc2bcbb36db102,34,54),(0x27e8e9fd0ecf2c4c084,36,51),(0x13e8b92ddd2632f63,39,47),(0xb6a3065fff67ee961,40,52),(0x2df5e632b3cf920ee,40,55),(0xcb201c595d2b32057,41,51),(0x60748ead5a55c5d74,41,52),(0x95a58a9ba1f552763,42,47),(0x17cc33173950d228c4,42,52),(0x144124965595cf471c9,45,51),(0x180fe4e0b91df0c6746,46,46),(0x16f61999169c8c27426,46,50),(0x9d37e3b5d472224f42,46,51),(0x3b6a05f82bd223d1b9,47,53),(0x40245eca5cbcfd32f1,48,48),(0x160493d4970044642f4,48,53),(0x302917952a24337873f,50,50),(0xbf21670b3c175a3862,51,54),(0x11f2394425b5add320c,54,54)]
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
theorem conclusion : AffineWireTree.Solves t11000 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11000

namespace W113Vega13.C00.N11001
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11001.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x91143074f25ceb522ee,0x12011000011,[.raw 2 0x3df5ff5 10 0x130020137020b020306]⟩,⟨2,0x9ea7de6f24e77b4f724,0x112011000011,[.raw 2 0x35f5ff5 10 0x130020b040137020304]⟩,⟨2,0x55be577d2dda733ca6e,0x110201000011,[.raw 2 0x35fdff5 24 0x136020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x104bf2c66add9eadba0,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020137020304]⟩,⟨2,0x454a10cf5696fa43a10,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f0201310207020306]⟩,⟨2,0x77fecbc47b218c73886,0x110011001211,[.raw 2 0x35f5f75 8 0x12e020304013702]⟩,⟨2,0xaa844d9b4d8266f4a58,0x20101000110,[.raw 2 0x3fddfd7 14 0x12f0201320131012c020b02040a]⟩,⟨2,0x6ffdbdb129df80398ee,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110136020b04]⟩,⟨2,0x8050abe0c8525ead346,0x10201000011,[.raw 2 0x3dfdff5 25 0x136020535041b041a0a18021202110210040f020d280b2315]⟩,⟨2,0xc5e9ca7917fa9228602,0x20110101100,[.raw 2 0x3fd775f 12 0x132020131012d012c020408]⟩,⟨2,0x799128e9d675c07aba,0x10110201100,[.raw 2 0x3dd7f5f 8 0x132020131020104]⟩,⟨2,0x1b6b79c62f0185a9566,0x1021001000011,[.raw 2 0x1f7dff5 14 0x134012d012c060132020b020406]⟩,⟨2,0x2528e22686cbe0a328,0x1021001010011,[.raw 2 0x1f7ddf5 14 0x134012d012c0204080132020b04]⟩,⟨2,0x1b9b98b1b8a2a789ae0,0x1121001010011,[.raw 2 0x177ddf5 12 0x131012d012c020408013202]⟩,⟨2,0xdfc82838462abe2c,0x1001012111001,[.raw 2 0x1f7757d 10 0x1340207020306012d02]⟩,⟨2,0xb087d3c7a054e9b574,0x1001012110001,[.raw 2 0x1f775fd 10 0x134020704012d020304]⟩,⟨2,0x2e9e00434d431dcae3c,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1340201040132020b04]⟩,⟨2,0x168f349aadb32bea5b4,0x1021010111001,[.raw 2 0x1f7757d 12 0x1320131012c020408012d02]⟩,⟨2,0x1ab7c3387480bc1686c,0x1121010111001,[.raw 2 0x177757d 14 0x1320131012c020b02040a012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11001.length) := [(0x3e42e7f21709a41ff7f0,3,33),(0x449573e14769174af0,4,40),(0x3f4bb5d37fe5086cc7e,11,38),(0x20da1896b9ae66464308,12,33),(0x2680f79746f2316de5c,13,29),(0x7d942248940c5d72928,13,32),(0x60c2da2db0fa819c0c4,13,33),(0x1721bddcfaa4b9182cd0,13,44),(0x410ea24768b8a019a5a,13,51),(0xcb7923c8ee7737b8c8,13,52),(0x865585ae1fcd03693a2,14,54),(0x7b18d039807786e3988,15,26),(0xdfd22560da4177c488,15,40),(0x4db51975b71f334e6ec,15,44),(0x1db6902a6859ce6d43f8,15,46),(0x4addcedaa4e7370bbcc,16,52),(0x2b320f8a6aaaed65a3c,17,17),(0x6b29bf532987514908,18,47),(0x123bec8b2a493e5f092,19,52),(0x89c3bcf31bb81e51ae6,21,44),(0x1c7cde5f718548be4d38,22,46),(0x77043c402ab2d324560,23,44),(0x4cd415fa4c5ef9e8f82,23,49),(0x8732022ce760a38f3bc,24,24),(0x9885ae882b672b754a,24,38),(0x6ac017281ce548b5ea0,24,49),(0xa41a7ca131a43190bc6,24,55),(0x71bef2e751084b3d220,25,32),(0x1dc05745dac94f7a9680,25,34),(0x1fdb8b9674336d93317c,25,35),(0x2ff39d36fb259cd05980,25,44),(0x5b9e02c58684c536b72,25,49),(0xe521ec7f3b10df8194a,25,51),(0x13cd49ddac27068554ee,25,52),(0x8cbfeba890e8c7e29c4,25,55),(0x5263516f66984377f5c,26,35),(0xf5d53ae49dfd75fa16c,26,44),(0x437d891907f6bc59506,26,45),(0x7c82eb1705779e23f60,28,54),(0x11d93f70067af2da24,29,38),(0x7a1f2e67bc3360f38e,29,40),(0x22bb4887b3e78f8c35d8,29,46),(0x657fb774335d1685b44,29,48),(0x248a826cde0ea4c00614,30,35),(0x67b411705c06578460,31,32),(0x1b7b304beac4c8c055f0,31,34),(0x420b45245f50cb0a017c,31,35),(0x119269381190b42652d2,31,44),(0x1c092794c7220dbc995e,31,49),(0x245b358176c99b0f55d4,31,54),(0xe5b543e97dd8445024,32,33),(0x2be2ec3e0aba2892e214,32,36),(0x1937f74a6048d3b11566,32,53),(0xc0d74f2bfd91ce809a0,33,44),(0x7816b921b6681e76c40,33,45),(0x10a1047dc10a07171c6c,33,46),(0x1597d59a0bfcd9c61930,33,49),(0x1f392f1a737bb9417e3c,33,54),(0xd9390321cce09a768c,34,38),(0x7bda848b5ebfad9b50,34,40),(0x45de1bfdec4beb30eb0,34,46),(0x192dd72595d86df688c,35,41),(0x2498047fc8364cd55bc0,36,51),(0x3fc13e1604bbdb1619d,38,44),(0x4d96d65eeb90869d,40,40),(0x1150112701f0158dc1b,40,44),(0x95638d2add9e0d1aa6,41,44),(0x2bc02ec120827cb60a8,41,52),(0xc3d1f64c926103fe121,45,51),(0xfaee9d961f71df99c8a,46,46),(0x4f7d138b4e2505ab285c,50,50),(0x281a69e58ead0eec1658,52,53),(0x2700d95bc149ae5c9b6,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11001 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11001

namespace W113Vega13.C00.N11002
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11002.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1dd15a43944db038c,0x11012000011,[.raw 2 0x3d77ff5 14 0x1300201330131012f020302020a]⟩,⟨2,0x3b7c6a84a29b30920,0x11021000011,[.raw 2 0x3d7dff5 8 0x130020133020204]⟩,⟨2,0xe07ce0005fc4be98,0x110201000111,[.raw 2 0x35fdfd5 23 0x12d0200040a330530052f052c0a23021d061802120f11]⟩,⟨2,0x476eb516765d50f0,0x110012000111,[.raw 2 0x35f7fd5 25 0x12e020a330f310530142f052c0a23021d061802121e030f15]⟩,⟨2,0x2b89735fc3b4388e4,0x110021000111,[.raw 2 0x35fdfd5 21 0x12e020a330530052f052c0a23021d061802120f11]⟩,⟨2,0x3c8487d0aa89f9ccc,0x110101000120,[.raw 2 0x35ddfdf 19 0x12d020533052c0a22021d041a04191403140f]⟩,⟨2,0x163a12def694b8730,0x1001210111001,[.raw 2 0x1f7757d 19 0x533052c0a22021d041804171400140f012d02]⟩,⟨2,0x1f91eba3d6fa11090,0x1001010111021,[.raw 2 0x1f7757d 19 0x533052c0a22021d041a04191403140f012d02]⟩,⟨2,0x26910b705080658ec,0x1001210111000,[.raw 2 0x1f7757f 23 0xa330530052f052c0a23021d061802120f11012d020004]⟩,⟨2,0x22001f9e6f04b7470,0x20110101100,[.raw 2 0x3fd775f 12 0x132020131012d012c020408]⟩,⟨2,0x14e31cdf4ea3f6924,0x110012001111,[.raw 2 0x35f7f55 25 0x12e0203040a330f310530142f052c0a23021d061802120f13]⟩,⟨2,0x2e7368a5412a96b0,0x1021010001011,[.raw 2 0x1f77f75 30 0x12c02053305324631462f412e01290a233c222420101d1a180e0f018219]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11002.length) := [(0x8907f69583844f284,0,29),(0x5bd4026acbab94d90,3,13),(0xcd8c846e5f18b9a90,11,14),(0xb74c7633618c86dd0,11,26),(0xafeddce26346f0800,11,27),(0x44b418235773f9610,12,15),(0x3606c54afd77f3e50,13,26),(0x6d9177784142af20,14,24),(0xb405ac5d8686a408,14,34),(0x2613f0c922e04ee3e,14,51),(0x1dabdc7f72f126a8,15,15),(0x23bcd3d5147e99db0,15,33),(0x10548545ba75fb7188,15,34),(0xdeb48544669d80ece,15,44),(0x2f5e2413889f34408,16,46),(0x7018918a1bb8f884,17,47),(0xe9c4812d5690dbe4,18,47),(0x83e4571e54dac8674,18,48),(0x4dbf2061537958402,18,51),(0xa8016e6494dbd3c9c,19,47),(0x1fd219efbf9e549f8,20,47),(0x59bbafd8170230d84,22,51),(0x9d5df42839b7456b0,23,35),(0x79495c714584f1978,23,44),(0x5a159e218db4c1d90,24,24),(0x4b7a4157f1050498c,24,29),(0x1ab87f226888f3e0d4,24,34),(0x66f7f5204fecb7d8,24,49),(0x6585c113e06469c4,25,32),(0x813c2093caea551c8,25,35),(0x113390b2301e3e8ffc,25,44),(0x122c3cccbdca6c4e0,26,26),(0x1ae65137fe815a7d4,26,29),(0x197410bd77b4868dc,26,32),(0x71198fbcbe7a273ac,26,34),(0xf5b1676ed8f1523d0,26,35),(0x23af74868628d9ed2,26,44),(0x4f52adb0a0f182a2c,26,45),(0xbdb10560db3f31ca0,26,49),(0xbea21303fa1086c90,27,34),(0x22eb1a5aabffe3b38,28,49),(0xb9f0d33e8e53d4c1c,28,51),(0x23bece2b565319440,29,31),(0xe739c0a098ba0074,29,33),(0x3dd216bc93d61b89e,29,45),(0x563d45f58f8c4d4c8,29,46),(0xc67b1b2fa569fae10,29,47),(0x16c7fa3389083e45c0,29,49),(0x5bac94f17cf1d7cb0,30,35),(0x2541646f217432616,31,44),(0x2dd8e72f704d1c5a4,31,48),(0xb058f11ae020152,31,51),(0x482430b9fd60d9ffc,32,33),(0xd38f680fb414b941c,32,35),(0x3f7728cf4e48cfeb4,32,36),(0xc0877c8b642ba6470,32,47),(0x6f0b830d146e122f4,32,49),(0x8f23185efb557bbae,32,51),(0xf1c14bf1f44a1178,33,33),(0xa6c55d41f8fe04800,33,34),(0xf8d6e3315c6000ad6,33,44),(0xa08f0e6729912c50,33,49),(0x2af0de0a5e97966,34,42),(0x14ad17ad42ab5c610,35,39),(0x33941213e151a83c,35,40),(0x103a8e3212be6bac2,38,44),(0x7e818bdf5de7482,40,46),(0x1986298729458fdb8,40,47),(0x186abd924a30b76ee,40,49),(0x795643e6c01f20fd,40,51),(0x7772c478b8fefa9a,41,49),(0x2ea6f5a8ccb845dd,42,51),(0x16bf2048d3265dec5,44,44),(0x2c75b8fb0d2ed4571,44,46),(0x8931502ab2eb9bae0,45,45),(0xd346c05d5cbb5cb0c,46,50),(0x25ffd81728db9e174,47,47),(0x16f61cfce6d9a69118,48,48),(0xfc804c6c8d99ca3de,48,50),(0x499209ea84b82a456,50,50)]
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
theorem conclusion : AffineWireTree.Solves t11002 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11002

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve11002 : AffineWireTree.Solves t11002 goal := N11002.conclusion
theorem solve11001 : AffineWireTree.Solves t11001 goal := N11001.conclusion
theorem solve11000 : AffineWireTree.Solves t11000 goal := N11000.conclusion
theorem solve10999 : AffineWireTree.Solves t10999 goal := AffineWireTree.combine t10999 l10999 goal solve11000 solve11001
theorem solve10998 : AffineWireTree.Solves t10998 goal := N10998.conclusion
theorem solve10997 : AffineWireTree.Solves t10997 goal := AffineWireTree.combine t10997 l10997 goal solve10998 solve10999
theorem solve10996 : AffineWireTree.Solves t10996 goal := N10996.conclusion
theorem solve10995 : AffineWireTree.Solves t10995 goal := N10995.conclusion
theorem solve10994 : AffineWireTree.Solves t10994 goal := AffineWireTree.combine t10994 l10994 goal solve10995 solve10996
theorem solve10993 : AffineWireTree.Solves t10993 goal := N10993.conclusion
theorem solve10992 : AffineWireTree.Solves t10992 goal := AffineWireTree.combine t10992 l10992 goal solve10993 solve10994
theorem solve10991 : AffineWireTree.Solves t10991 goal := N10991.conclusion
theorem solve10990 : AffineWireTree.Solves t10990 goal := AffineWireTree.combine t10990 l10990 goal solve10991 solve10992
theorem solve10989 : AffineWireTree.Solves t10989 goal := AffineWireTree.combine t10989 l10989 goal solve10990 solve10997
theorem solve10988 : AffineWireTree.Solves t10988 goal := N10988.conclusion
theorem solve10987 : AffineWireTree.Solves t10987 goal := N10987.conclusion
theorem solve10986 : AffineWireTree.Solves t10986 goal := AffineWireTree.combine t10986 l10986 goal solve10987 solve10988
theorem solve10985 : AffineWireTree.Solves t10985 goal := N10985.conclusion
theorem solve10984 : AffineWireTree.Solves t10984 goal := AffineWireTree.combine t10984 l10984 goal solve10985 solve10986
theorem solve10983 : AffineWireTree.Solves t10983 goal := N10983.conclusion
theorem solve10982 : AffineWireTree.Solves t10982 goal := N10982.conclusion
theorem solve10981 : AffineWireTree.Solves t10981 goal := AffineWireTree.combine t10981 l10981 goal solve10982 solve10983
theorem solve10980 : AffineWireTree.Solves t10980 goal := N10980.conclusion
theorem solve10979 : AffineWireTree.Solves t10979 goal := N10979.conclusion
theorem solve10978 : AffineWireTree.Solves t10978 goal := AffineWireTree.combine t10978 l10978 goal solve10979 solve10980
theorem solve10977 : AffineWireTree.Solves t10977 goal := N10977.conclusion
theorem solve10976 : AffineWireTree.Solves t10976 goal := N10976.conclusion
theorem solve10975 : AffineWireTree.Solves t10975 goal := AffineWireTree.combine t10975 l10975 goal solve10976 solve10977
theorem solve10974 : AffineWireTree.Solves t10974 goal := AffineWireTree.combine t10974 l10974 goal solve10975 solve10978
theorem solve10973 : AffineWireTree.Solves t10973 goal := AffineWireTree.combine t10973 l10973 goal solve10974 solve10981
theorem solve10972 : AffineWireTree.Solves t10972 goal := N10972.conclusion
theorem solve10971 : AffineWireTree.Solves t10971 goal := N10971.conclusion
theorem solve10970 : AffineWireTree.Solves t10970 goal := AffineWireTree.combine t10970 l10970 goal solve10971 solve10972
theorem solve10969 : AffineWireTree.Solves t10969 goal := N10969.conclusion
theorem solve10968 : AffineWireTree.Solves t10968 goal := N10968.conclusion
theorem solve10967 : AffineWireTree.Solves t10967 goal := AffineWireTree.combine t10967 l10967 goal solve10968 solve10969
theorem solve10966 : AffineWireTree.Solves t10966 goal := AffineWireTree.combine t10966 l10966 goal solve10967 solve10970
theorem solve10965 : AffineWireTree.Solves t10965 goal := AffineWireTree.combine t10965 l10965 goal solve10966 solve10973
theorem solve10964 : AffineWireTree.Solves t10964 goal := AffineWireTree.combine t10964 l10964 goal solve10965 solve10984
theorem solve10963 : AffineWireTree.Solves t10963 goal := AffineWireTree.combine t10963 l10963 goal solve10964 solve10989
theorem solve10962 : AffineWireTree.Solves t10962 goal := AffineWireTree.combine t10962 l10962 goal solve10963 solve11002
theorem solve10961 : AffineWireTree.Solves t10961 goal := N10961.conclusion
theorem solve10960 : AffineWireTree.Solves t10960 goal := N10960.conclusion
theorem solve10959 : AffineWireTree.Solves t10959 goal := AffineWireTree.combine t10959 l10959 goal solve10960 solve10961
theorem solve10958 : AffineWireTree.Solves t10958 goal := N10958.conclusion
theorem solve10957 : AffineWireTree.Solves t10957 goal := N10957.conclusion
theorem solve10956 : AffineWireTree.Solves t10956 goal := AffineWireTree.combine t10956 l10956 goal solve10957 solve10958
theorem solve10955 : AffineWireTree.Solves t10955 goal := AffineWireTree.combine t10955 l10955 goal solve10956 solve10959
theorem solve10954 : AffineWireTree.Solves t10954 goal := N10954.conclusion
theorem solve10953 : AffineWireTree.Solves t10953 goal := AffineWireTree.combine t10953 l10953 goal solve10954 solve10955
theorem solve10952 : AffineWireTree.Solves t10952 goal := N10952.conclusion
theorem solve10951 : AffineWireTree.Solves t10951 goal := N10951.conclusion
theorem solve10950 : AffineWireTree.Solves t10950 goal := AffineWireTree.combine t10950 l10950 goal solve10951 solve10952
theorem solve10949 : AffineWireTree.Solves t10949 goal := N10949.conclusion
theorem solve10948 : AffineWireTree.Solves t10948 goal := AffineWireTree.combine t10948 l10948 goal solve10949 solve10950
theorem solve10947 : AffineWireTree.Solves t10947 goal := N10947.conclusion
theorem solve10946 : AffineWireTree.Solves t10946 goal := N10946.conclusion
theorem solve10945 : AffineWireTree.Solves t10945 goal := N10945.conclusion
theorem solve10944 : AffineWireTree.Solves t10944 goal := N10944.conclusion
theorem solve10943 : AffineWireTree.Solves t10943 goal := AffineWireTree.combine t10943 l10943 goal solve10944 solve10945
theorem solve10942 : AffineWireTree.Solves t10942 goal := AffineWireTree.combine t10942 l10942 goal solve10943 solve10946
theorem solve10941 : AffineWireTree.Solves t10941 goal := AffineWireTree.combine t10941 l10941 goal solve10942 solve10947
theorem solve10940 : AffineWireTree.Solves t10940 goal := AffineWireTree.combine t10940 l10940 goal solve10941 solve10948
theorem solve10939 : AffineWireTree.Solves t10939 goal := AffineWireTree.combine t10939 l10939 goal solve10940 solve10953
theorem solve10938 : AffineWireTree.Solves t10938 goal := AffineWireTree.combine t10938 l10938 goal solve10939 solve10962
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
    have v10835 : Valid t10835 x := by
      refine push_valid 38 t10834 ⟨l10834, false⟩ x v10834 ?_
      change 0 ≤ evalLinear l10834 x
      rw [e10834]
      exact hpos 1350 (by decide)
    have e10835 : evalLinear l10835 x = signedMass w 1731 := eval_mask w 1731 l10835 (by decide +kernel)
    have v10836 : Valid t10836 x := by
      refine push_valid 38 t10835 ⟨l10835, false⟩ x v10835 ?_
      change 0 ≤ evalLinear l10835 x
      rw [e10835]
      exact hpos 1731 (by decide)
    have e10836 : evalLinear l10836 x = signedMass w 1422 := eval_mask w 1422 l10836 (by decide +kernel)
    have v10938 : Valid t10938 x := by
      refine push_valid 38 t10836 ⟨negLinear l10836, true⟩ x v10836 ?_
      change 0 < evalLinear (negLinear l10836) x
      rw [evalLinear_neg, e10836]
      exact neg_pos.mpr (hneg 1422 (by decide))
    exact solve10938 x (fun j => hw.nonneg _) (weights_mass w hw) v10938
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
