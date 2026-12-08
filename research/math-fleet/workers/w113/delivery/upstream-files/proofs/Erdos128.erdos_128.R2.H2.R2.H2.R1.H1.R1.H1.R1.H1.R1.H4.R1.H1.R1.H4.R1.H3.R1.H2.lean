import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1746 := AffineClosure.negative t2 l2
def l1746 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2172 := AffineClosure.negative t1746 l1746
def l2172 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t2770 := AffineClosure.negative t2172 l2172
def l2770 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2771 := AffineClosure.positive t2770 l2770
def l2771 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t2839 := AffineClosure.negative t2771 l2771
def l2839 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2840 := AffineClosure.positive t2839 l2839
def l2840 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2841 := AffineClosure.positive t2840 l2840
def l2841 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t2842 := AffineClosure.positive t2841 l2841
def l2842 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2843 := AffineClosure.positive t2842 l2842
def l2843 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2844 := AffineClosure.positive t2843 l2843
def l2844 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2845 := AffineClosure.positive t2844 l2844
def l2845 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t2846 := AffineClosure.positive t2845 l2845
def t2847 := AffineClosure.negative t2845 l2845
def l2847 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t2848 := AffineClosure.positive t2847 l2847
def t2849 := AffineClosure.negative t2847 l2847
def t2850 := AffineClosure.negative t2844 l2844
def t2851 := AffineClosure.negative t2843 l2843
def l2851 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2852 := AffineClosure.positive t2851 l2851
def t2853 := AffineClosure.negative t2851 l2851
def t2854 := AffineClosure.negative t2842 l2842
def t2855 := AffineClosure.negative t2841 l2841
def l2855 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2856 := AffineClosure.positive t2855 l2855
def t2857 := AffineClosure.negative t2855 l2855
def l2857 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2858 := AffineClosure.positive t2857 l2857
def l2858 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t2859 := AffineClosure.positive t2858 l2858
def t2860 := AffineClosure.negative t2858 l2858
def l2860 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t2861 := AffineClosure.positive t2860 l2860
def t2862 := AffineClosure.negative t2860 l2860
def t2863 := AffineClosure.negative t2857 l2857
def l2863 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2864 := AffineClosure.positive t2863 l2863
def l2864 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2865 := AffineClosure.positive t2864 l2864
def t2866 := AffineClosure.negative t2864 l2864
def t2867 := AffineClosure.negative t2863 l2863
def t2868 := AffineClosure.negative t2840 l2840
def l2868 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,-1,-1,-1,1]
def t2869 := AffineClosure.positive t2868 l2868
def l2869 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2870 := AffineClosure.positive t2869 l2869
def t2871 := AffineClosure.negative t2869 l2869
def t2872 := AffineClosure.negative t2868 l2868
def l2872 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2873 := AffineClosure.positive t2872 l2872
def l2873 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2874 := AffineClosure.positive t2873 l2873
def t2875 := AffineClosure.negative t2873 l2873
def l2875 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2876 := AffineClosure.positive t2875 l2875
def l2876 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2877 := AffineClosure.positive t2876 l2876
def t2878 := AffineClosure.negative t2876 l2876
def t2879 := AffineClosure.negative t2875 l2875
def l2879 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2880 := AffineClosure.positive t2879 l2879
def l2880 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2881 := AffineClosure.positive t2880 l2880
def t2882 := AffineClosure.negative t2880 l2880
def t2883 := AffineClosure.negative t2879 l2879
def l2883 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2884 := AffineClosure.positive t2883 l2883
def t2885 := AffineClosure.negative t2883 l2883
def t2886 := AffineClosure.negative t2872 l2872
def t2887 := AffineClosure.negative t2839 l2839
def l2887 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2888 := AffineClosure.positive t2887 l2887
def l2888 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2889 := AffineClosure.positive t2888 l2888
def l2889 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2890 := AffineClosure.positive t2889 l2889
def t2891 := AffineClosure.negative t2889 l2889
def t2892 := AffineClosure.negative t2888 l2888
def t2893 := AffineClosure.negative t2887 l2887
def l2893 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1]
def t2894 := AffineClosure.positive t2893 l2893
def l2894 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2895 := AffineClosure.positive t2894 l2894
def t2896 := AffineClosure.negative t2894 l2894
def t2897 := AffineClosure.negative t2893 l2893
def l2897 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t2898 := AffineClosure.positive t2897 l2897
def t2899 := AffineClosure.negative t2897 l2897
def l2899 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2900 := AffineClosure.positive t2899 l2899
def t2901 := AffineClosure.negative t2899 l2899
end W113Vega13.C00

namespace W113Vega13.C00.N2846
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2846.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa05e879,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020a04]⟩,⟨2,0x22f842b,0x1011011020011,[.raw 2 0x1d75ff5 8 0x132020a04012b02]⟩,⟨2,0x1962b52,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f020131012e012c020308]⟩,⟨2,0x58fc24c,0x1001010111002,[.raw 2 0x1f7757f 12 0x12f0203040131012e012c06]⟩,⟨2,0x3e20a15,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x671f26,0x111011001211,[.raw 2 0x3575f75 10 0x12e0209020306013302]⟩,⟨2,0x225e174,0x111011020011,[.raw 2 0x3575ff5 8 0x135020704012c02]⟩,⟨2,0x143bb41,0x111011021011,[.raw 2 0x3575f75 10 0x1350207020306013302]⟩,⟨2,0x615d251,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x133020904012e020304]⟩,⟨2,0x1cbf940,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x7cb9ec0,0x110101001112,[.raw 2 0x35ddf57 12 0x131012e012c020308012f02]⟩,⟨2,0x3f21b56,0x1001100110002,[.raw 2 0x1f5f5ff 12 0x131012f012c06012e020304]⟩,⟨2,0xced2426,0x101001020011,[.raw 2 0x377dff5 10 0x13602012c020a020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2846.length) := [(0xac999,0,0),(0x1592ae,0,1),(0x1592a9,0,2),(0x1592db,0,3),(0x159282,0,4),(0x15946f,0,5),(0x1591a1,0,6),(0x159350,0,7),(0x15924c,0,8),(0x15939d,0,9),(0x159240,0,10),(0x15928c,0,11),(0x159235,0,12),(0xaca6e,1,1),(0x15944f,1,2),(0x1592bf,1,3),(0x159224,1,4),(0x158feb,1,5),(0x159255,1,6),(0x159106,1,7),(0x159564,1,8),(0x1591fb,1,9),(0x1591c6,1,10),(0x1593f0,1,11),(0x1592ad,1,12),(0x22f3f61,1,39),(0xaca24,2,2),(0x1592d7,2,3),(0x1592a1,2,4),(0x158ff6,2,5),(0x1592fe,2,6),(0x1591fb,2,7),(0x15932f,2,8),(0x15907e,2,9),(0x15922d,2,10),(0x1594d5,2,11),(0x1593e0,2,12),(0xac973,3,3),(0x1592c4,3,4),(0x1592c3,3,5),(0x1592e3,3,6),(0x1592b3,3,7),(0x1592e6,3,8),(0x1592ed,3,9),(0x1592db,3,10),(0x1592e4,3,11),(0x1592bf,3,12),(0x12862d91,3,17),(0xb8c7963,3,45),(0x5c2fb58,3,51),(0xac948,4,4),(0x159424,4,5),(0x1592df,4,6),(0x159440,4,7),(0x1590ba,4,8),(0x159274,4,9),(0x15932e,4,10),(0x1592cc,4,11),(0x159373,4,12),(0xacb3e,5,5),(0x1592ea,5,6),(0x1593bc,5,7),(0x159183,5,8),(0x15953d,5,9),(0x1593a8,5,10),(0x15910b,5,11),(0x1590d7,5,12),(0xaca0d,6,6),(0x1593c7,6,7),(0x159140,6,8),(0x1591bd,6,9),(0x1593d1,6,10),(0x1592e9,6,11),(0x15943e,6,12),(0x2f41de2e,6,34),(0xaca30,7,7),(0x158f71,7,8),(0x159129,7,9),(0x159398,7,10),(0x15936e,7,11),(0x15942d,7,12),(0x13f9da424,7,35),(0xf3dd574,7,49),(0xacd1b,8,8),(0x1597b9,8,9),(0x1591fb,8,10),(0x15902f,8,11),(0x158f6a,8,12),(0xacc61,9,9),(0x1592f9,9,10),(0x158f22,9,11),(0x158e6e,9,12),(0x39607d43,9,44),(0xac9e7,10,10),(0x159234,10,11),(0x159353,10,12),(0x574440c5,10,35),(0x34da946,10,39),(0xacab5,11,11),(0x15951b,11,12),(0x5f64ae5,11,52),(0xacb15,12,12),(0x20e35ff,12,56),(0x13e77351,13,35),(0xe681317,13,56),(0x4b96872,14,34),(0x18f61591,14,44),(0x1d06fe6,14,51),(0x54c8572,16,48),(0x1013d93,16,56),(0x1672f8e4,18,34),(0x57beb9,20,39),(0x7702cf,20,40),(0x3c612c9f,20,47),(0x825b9ea,20,49),(0x2341a2a,20,56),(0x1a411e4d,22,36),(0x97f93a5,22,43),(0x3320544,22,51),(0x3476728,22,54),(0xb476253,22,55),(0x14f4e789,24,35),(0x4390765,24,47),(0x158516d5,24,49),(0x126422db,24,52),(0xafd4735,25,47),(0x3479c8e,27,51),(0x20f9ad0c,29,48),(0x830a1a,30,47),(0x5284f40,30,49),(0x101139,31,52),(0x795d8a3,31,55),(0x3e5f15e0,32,44),(0x21400be8,32,49),(0xbab1ee,33,39),(0x9344b9af,34,56),(0x2e87e5a6,35,45),(0x3bd46b50,35,53),(0x1816b191,35,55),(0xf60562,36,38),(0x3536e19,36,39),(0xfe727d,36,40),(0x89239cfc,36,52),(0x32347215,36,54),(0x24f507,39,46),(0x1528500,39,56),(0x180f5ac,40,48),(0xb2377e,40,52),(0x1f580fd,40,56),(0x3db148d6,43,51),(0x148dcf79,44,54),(0x30879e15,45,47),(0x5a846303,45,49),(0x1cb8088b,45,56),(0xcd44d828,46,49),(0x4dc0cc9,46,51),(0xcd292fc,46,55),(0x629350d7,47,52),(0x79856e9,48,50),(0x2480b408,48,55),(0x30081930,49,50),(0x2e1516cb,49,53),(0x1d799c36,51,54),(0x176474c0,52,55),(0x3c9917b1,54,56),(0xa8ee93f,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd3061,![19,21,25,0,1,-22,-21,-3,-23,-40,-26,40,10]),(0x22d323,![8,-24,-13,0,14,23,8,20,-40,-11,8,4,8]),(0xda8c3,![15,-6,-16,0,0,25,-16,-10,24,40,-6,-20,-35])]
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
theorem conclusion : AffineWireTree.Solves t2846 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2846

namespace W113Vega13.C00.N2848
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2848.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x75bb82d,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1996e50,0x1000200110100,[.raw 2 0x1fff5df 12 0x13302013801320131020308]⟩,⟨2,0xb4ce91,0x1001010111002,[.raw 2 0x1f7757f 12 0x12f0203040131012e012c06]⟩,⟨2,0x12dc8626,0x101001020011,[.raw 2 0x377dff5 12 0x1360201380132012c020a08]⟩,⟨2,0x802e4c9,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1a6777b,0x201001010011,[.raw 2 0x3f7ddf5 23 0x13602323832371933192c012a0228012701260a107d13]⟩,⟨2,0x763052c,0x110101000112,[.raw 2 0x35ddfd7 12 0x131012e012c06012f020304]⟩,⟨2,0x73acb70,0x110101001112,[.raw 2 0x35ddf57 12 0x131012e012c020308012f02]⟩,⟨2,0x51978e1,0x1001100111002,[.raw 2 0x1f5f57f 12 0x131012f012c020308012e02]⟩,⟨2,0x1590737,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020a04]⟩,⟨2,0x5aa1d3,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2848.length) := [(0x71748,0,0),(0xe3147,0,1),(0xe2fdb,0,2),(0xe32a3,0,3),(0xe33ec,0,4),(0xe36c8,0,5),(0xe35dd,0,6),(0xe334c,0,7),(0xe2f43,0,8),(0xe30f8,0,9),(0xe3009,0,10),(0xe3523,0,11),(0xe31ba,0,12),(0x717ce,1,1),(0xe311a,1,2),(0xe327e,1,3),(0xe3341,1,4),(0xe3576,1,5),(0xe338c,1,6),(0xe365f,1,7),(0xe2dbd,1,8),(0xe2d4d,1,9),(0xe34cc,1,10),(0xe34c8,1,11),(0xe352f,1,12),(0x1c510411d,1,35),(0x6caf4b2,1,39),(0x716ac,2,2),(0xe325e,2,3),(0xe3605,2,4),(0xe364d,2,5),(0xe3666,2,6),(0xe313b,2,7),(0xe2e7c,2,8),(0xe3443,2,9),(0xe33b0,2,10),(0xe315e,2,11),(0xe34bf,2,12),(0x71929,3,3),(0xe3279,3,4),(0xe3259,3,5),(0xe328c,3,6),(0xe3275,3,7),(0xe3258,3,8),(0xe327d,3,9),(0xe3282,3,10),(0xe327c,3,11),(0xe3265,3,12),(0x3ce6339a,3,17),(0xc9ae90,3,38),(0x2945fcd,3,53),(0x6b63f72f,3,55),(0x71812,4,4),(0xe301a,4,5),(0xe2fe9,4,6),(0xe33f2,4,7),(0xe3493,4,8),(0xe2ff2,4,9),(0xe30bb,4,10),(0xe3423,4,11),(0xe30da,4,12),(0x71619,5,5),(0xe2e60,5,6),(0xe2fac,5,7),(0xe3883,5,8),(0xe35ec,5,9),(0xe32a5,5,10),(0xe2f6f,5,11),(0xe3154,5,12),(0x7173a,6,6),(0xe3357,6,7),(0xe3552,6,8),(0xe312d,6,9),(0xe33b2,6,10),(0xe31cc,6,11),(0xe32e7,6,12),(0x36c8a04b,6,34),(0x716cc,7,7),(0xe3431,7,8),(0xe36ac,7,9),(0xe2f85,7,10),(0xe3067,7,11),(0xe32f4,7,12),(0x13fdc5f,7,39),(0x41b89dea,7,52),(0x7172c,8,8),(0xe335d,8,9),(0xe370c,8,10),(0xe3160,8,11),(0xe3369,8,12),(0x718d7,9,9),(0xe366b,9,10),(0xe332b,9,11),(0xe2ea2,9,12),(0x71630,10,10),(0xe33d6,10,11),(0xe2b3d,10,12),(0x7d7c850,10,39),(0xc0cb5b,10,40),(0x62d96d3a,10,44),(0x17fcb1cc,10,47),(0x38418b71,10,49),(0xba9cabab,10,57),(0x717ee,11,11),(0xe3799,11,12),(0x3c0a30f5,11,48),(0x7174d,12,12),(0x64462a3,13,48),(0x7b61994,15,52),(0x2489134f,16,51),(0x168360fa,20,35),(0x301aea,20,48),(0xc12d78a,20,57),(0x8068592,21,56),(0x1379a8f8,22,35),(0x75f59,22,40),(0x9949352,22,43),(0x73e0487,22,45),(0xa744e6a,22,47),(0x47d4ddf,22,54),(0x19fcca47,22,56),(0x37edc0b,23,56),(0x288bdf,24,39),(0x3c0e04,26,39),(0xdba206,26,48),(0x1ba4e40a,26,52),(0xe71b48,27,48),(0x1bec1470,29,35),(0x22399a38,31,48),(0x4d8701e,31,52),(0xccc253,31,56),(0x3ba2a97,32,44),(0x19ebf2b8,32,49),(0x2fc12cb8,32,51),(0x5532b0e4,34,57),(0x64df2330,35,36),(0x59d8f81c,35,44),(0x27517d99,35,45),(0x5cf2e23e,35,47),(0x80e38880,35,50),(0xb4d8e85f,35,55),(0xcb09d9b9,36,57),(0x3618b1b,38,44),(0x1bd6d83,38,47),(0x179fd37,39,44),(0x71ecafa,39,46),(0x2267981,39,56),(0x860bd,40,47),(0x3d355e22,44,53),(0x12996485,44,55),(0xf6811e7,44,56),(0x29225b4c,45,47),(0x6eab8b53,45,49),(0x95528abd,45,57),(0x951ba3b6,46,49),(0x45957a0b,46,51),(0x1ae0156f,46,52),(0x4a066f01,46,55),(0x2f5cd084,47,52),(0x64ede1f,48,54),(0x6e421db0,48,56),(0x3caee585,48,57),(0x2629dd,51,51),(0x48e01ea,52,52),(0x25cb7784,54,55),(0x2cd520bc,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4a664,![13,12,23,0,-16,7,-15,-6,11,-11,-19,10,-40]),(0x102035,![12,25,-3,0,11,-19,4,1,-25,-40,-27,21,32]),(0x192fa0,![21,5,-11,0,14,-18,-8,-15,-5,18,31,-33,40]),(0x20bbbf,![22,28,28,0,-17,-40,-22,-17,38,11,-22,-4,-15]),(0x7041c,![19,-24,30,0,-23,-7,-32,40,3,-36,38,5,6])]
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
theorem conclusion : AffineWireTree.Solves t2848 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2848

namespace W113Vega13.C00.N2849
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2849.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x13a0e94b1ceb630afdf788,0x1000200110100,[.raw 2 0x1fff5df 12 0x13302013801320131020308]⟩,⟨2,0x2a02521a07168a1203d2,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201380132013106]⟩,⟨2,0x89979a30f0861c429c880,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201380135013206]⟩,⟨2,0x21cdba61819fb60725780,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x11c38a9c7d5592304d3f46,0x110101020001,[.raw 2 0x35ddffd 27 0x134020a3905370f36052d0220021e041a08180214020d14031917]⟩,⟨2,0x33544d88a5f233c39a0122,0x120101010001,[.raw 2 0x37dddfd 10 0x1340201390209020306]⟩,⟨2,0x24616735767c2270b60d80,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x1071f4649e8c83af5db360,0x100100210100,[.raw 2 0x37dfddf 18 0x138013601330601390131012f020604030a]⟩,⟨2,0xd6caa46e776c172189910,0x1001010121110,[.raw 2 0x1f77757 27 0xa3905370f36052d0220021e041a08180214020d14031917013402]⟩,⟨2,0x22c179ee47beab5fa469f8,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12f0205390a36193105301e2c0127282306210220021f0a1e02163219]⟩,⟨2,0x17c0822031873a0129234,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f020131012e012c020308]⟩,⟨2,0x4ad59aebfdaba54349fd2,0x110101000112,[.raw 2 0x35ddfd7 12 0x131012e012c06012f020304]⟩,⟨2,0x228d9321d7ce717cce76bc,0x110101001112,[.raw 2 0x35ddf57 12 0x131012e012c020308012f02]⟩,⟨2,0xb4aa91f0fae574406e52e,0x101101210001,[.raw 2 0x375ddfd 25 0xf3814360a330a31052f022004170215021214130139020304]⟩,⟨2,0x162431bcae4e0da3ffd6e4,0x1001100111002,[.raw 2 0x1f5f57f 12 0x131012f012c020308012e02]⟩,⟨2,0xf2fb4ee384df5afe9d4e8,0x1010010200110,[.raw 2 0x1df7fd7 27 0x1390205380f360a310f2b0a23021f041c08170216021202112317]⟩,⟨2,0x38095d2869eac0aa3f31e,0x1010010100120,[.raw 2 0x1df77df 25 0x13902143605310530052c021f02180217021402100a030f15]⟩,⟨2,0x74542a9f93a70abac926,0x100101210100,[.raw 2 0x37ddddf 18 0x1380136013302060801390131012f040308]⟩,⟨2,0x603280f147e1cbf4e5800,0x101001020011,[.raw 2 0x377dff5 15 0x136021e39053001280a210c181e0b]⟩,⟨2,0x14d012fb91a568675842b6,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x136020c04013802]⟩,⟨2,0x100b0a71e4094aefc2153c,0x201001010011,[.raw 2 0x3f7ddf5 23 0x13602323832371933192c012a0228012701260a107d13]⟩,⟨2,0x44d79761c261c38639f3e,0x110010200110,[.raw 2 0x35f7fd7 18 0x13901380136060131012f012c020602030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2849.length) := [(0xcc31c77a43c6e39f29414,3,42),(0x7774618575c610514a784,13,14),(0xdcdbdafe9779965fef6c0,13,18),(0x1176ad00a16b47b57033d6,13,45),(0x79e2ed2b15d4be3c460a0,14,19),(0x15992439bf4afc5fed6e40,14,22),(0x1a5124666490ebc82ed3e0,14,25),(0x344cd1821885795343fb4,14,33),(0x1cddb0b2b329175c91c5a,14,54),(0x49ee81d967ca7360688334,14,55),(0x2ee1c1356dadb83d19fdf8,15,43),(0x38d08900d71b2f0e4d33e4,15,44),(0x4da02bc1a320719ad38650,16,44),(0x19de182f276c2a088a96c,17,18),(0x3bce8fdfe3d39ff79c36aa,17,43),(0x242f04338497bae2bb1fc2,17,44),(0xe3850feed07d1c3ec633a,17,45),(0x3210862ce9e4eafacb7b0,17,51),(0x4e837c63abac3214353536,17,54),(0x4bf4ad3b34e1a46e701316,17,55),(0x2be91ade0cff67d281444,18,38),(0x5c3ff4c7b77c4492ce1b8,18,45),(0x132409db5e3b3e5c0b0eaa,19,44),(0x10cfab7791435e3430176c,19,45),(0x37345316a0c486940c4a5e,19,54),(0x79b436f998f4dfbdd9dda,20,39),(0x64cb52304f00ed2c63008,21,22),(0x1244e9d3d01fc90583f54,21,25),(0x75d84518d3adcd69bc5c,21,40),(0x16dc3a234b6c7426ae478,22,22),(0x3b49bff3aa47d93ef5cd4,23,25),(0x846139b6d8f9a323a91e,23,39),(0x1997dd9c4e712989f4d2e,23,40),(0x54a519273165b21ce4378,24,30),(0xdd69b590b9cb807db18d0,24,35),(0x44bf1124f5c386e56638c,24,39),(0xba07d9d9ae3e2f001a734,24,43),(0x24dab46a3943e11238138,25,40),(0x3587a1944667098fe2d0e,26,51),(0x14e480603d239aa10d9014,27,31),(0x34f64a4c9f9b267a65fc,28,40),(0x26eb4753ac1acbba7285e,29,39),(0x1715ee350bbef3e64d6774,31,32),(0x860014ca1290406e32134,31,39),(0x3380f20f48c1449a556416,31,56),(0x6edb964d004ef0d12c904,32,39),(0x3d16ae688cfc508a379aa,32,40),(0x21456bb576a591d75c712a,32,55),(0x201fde0ae3711c8e6658,33,39),(0x92ad8272e562683a26d19c,33,52),(0x2f6fdeb8d3587d739203b2,33,54),(0x2bb8b0ec03d6612b327de,35,38),(0x6868de16753026f8b240a,35,40),(0x3a3600ee9dd4380482308,36,38),(0x19cd5dbd7f5ae34f47955f,38,49),(0xde74287126519291f29da,38,51),(0x55cb6f729fd821aa0f6cb,38,52),(0x7d7d442899eb5d57bd7,39,39),(0x42ff12b0a604043f0ac56,39,45),(0x2a0e653c83c2f68756fe7,39,50),(0x808bed70ff76be62beff8,39,51),(0x11be5ee0efbd531b2ecc,40,40),(0x794cfbb38116d96dbe529,40,46),(0xb21a3598bcb890dbde45a,40,47),(0x202f5a189793e78daec6f,41,48),(0x439209f773d01eddfbc77,41,52),(0x8d2b46fb998eb413762b,42,46),(0x1a68a1aa00e66f17440e21,42,54),(0x15b8db7460817d01fc7974,42,57),(0x6fd8bfd69fb606d56ffdd1,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2849 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2849

namespace W113Vega13.C00.N2850
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2850
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2850.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x51b76ae312d674e0d0,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020135020704]⟩,⟨2,0x203913ef03fee377d0,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13302012e0209020306]⟩,⟨2,0x1264d4eb62a8c47027c,0x1000200110100,[.raw 2 0x1fff5df 10 0x1330201310207020306]⟩,⟨2,0x2a04648483a86bbefc,0x111011020011,[.raw 2 0x3575ff5 8 0x135020704012c02]⟩,⟨2,0x1d5c086b2245b2484c2,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f020131012e012c020308]⟩,⟨2,0x4572100d3fe7279cda,0x1001010111002,[.raw 2 0x1f7757f 12 0x12f0203040131012e012c06]⟩,⟨2,0x103a36a39fcd3cc6edc,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x133020904012e020304]⟩,⟨2,0x34d25be3266a7372394,0x101001020011,[.raw 2 0x377dff5 10 0x13602012c020a020706]⟩,⟨2,0xbfec458ff885c87e4,0x1010110121100,[.raw 2 0x1dd775f 10 0x12c020a020706013602]⟩,⟨2,0x39666e4fd144c28e00,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c04012e020304]⟩,⟨2,0x6c16884a17c16ab004,0x1001102111000,[.raw 2 0x1f5f57f 10 0x137020c020306012e02]⟩,⟨2,0x5d968a07cfc56e55fe,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012e020c020306]⟩,⟨2,0x1b11bf3cc8bad62948,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012e020c04]⟩,⟨2,0xbbc98d2012ea45e31c,0x1101210000,[.raw 2 0x3f5ddff 27 0x137020a360a300a2f0f2e0a2c0a23061602120a10020e0a031917]⟩,⟨2,0x9c95fcea414a7d474e,0x1101211000,[.raw 2 0x3f5dd7f 27 0x1370203040a360a340a330a2f0f2e0a23061602120a10020e1915]⟩,⟨2,0x1f28e8c029c2c10f540,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020a04]⟩,⟨2,0xfe981303384205f30,0x111211001011,[.raw 2 0x3575f75 10 0x1310207020306013302]⟩,⟨2,0x19ed003c1ceeb1ac120,0x110101001112,[.raw 2 0x35ddf57 12 0x131012e012c020308012f02]⟩,⟨2,0x2cc2b8ab4e22412106,0x111011200011,[.raw 2 0x3575ff5 10 0x1310223020706012c02]⟩,⟨2,0xa0a1646f26e7ac61be,0x111011201011,[.raw 2 0x3575f75 12 0x13102230207020308013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2850.length) := [(0x33dbab751692202a78,1,18),(0xdfdf4e762fb267e0a,3,39),(0xc45486095090bc61f2,3,40),(0xf9359953e30b73e4d44,4,49),(0xf0faba0977fb1d7e78,7,40),(0x7c60a1a38b23cca1db8,10,18),(0x1da1c6dc41e81fccf28,10,40),(0x329329516f7e091acc,10,42),(0x18a1819d013b406a090,12,45),(0x79da8d3abd477d063f8,13,35),(0x3b52c94ef59e90cf6f0,13,36),(0xa708e009ffc3fba77c,13,45),(0x4fc4e16db39f7493244,13,48),(0xc988491dabbb7fd468,14,20),(0x2062b0cd0304d4fe100,15,35),(0x1c915508c21eea45598,15,51),(0x13d05de2edb1f074e50,16,35),(0xb9e16f63e07d38ff64,16,47),(0x34dffb0a06eefe98d4c,16,54),(0x509c75b0312aab1c81c,17,44),(0xb00fc63f87aae1ded8,18,43),(0x4cff4c10347211e3c0,18,53),(0x181e79a95ae722c3ca4,19,54),(0x16384a26e36fc219db8,20,22),(0x7301f1e094b0ff84e68,20,35),(0x1c023fc264330716d8,20,39),(0x395def3debbf2753c6e,20,55),(0x138e431684b8feb98e0,22,24),(0x7c4ab06491bd77ab80,22,26),(0x2905321ea8e15b05604,22,43),(0x811fc92068ca997c18,22,47),(0x2921611b1f499582e14,22,53),(0x2a66b9448d24bd48276,22,55),(0x9e6e0ec45fc863b458,24,31),(0x64be243e3ce66707f98,24,35),(0xf5c26e742d0c38dd8,24,39),(0x121bdb01a6291d27f50,24,49),(0x535416da6f1c037a388,24,52),(0x6ccb65a28e25b67326c,25,47),(0x151d7113e700e523828,25,54),(0xccec28cc06e6b8842c,26,52),(0x4a7a2ae659eb0b044e,27,55),(0x32b35abe4a069cb5540,29,35),(0x363067225a2fd908b44,30,49),(0x1ae8001512b0d7f09b0,31,31),(0x747f5d4efc845885b00,31,43),(0x1ecf7db9cbfe4e7a916,31,55),(0x621e34102ea4046d574,33,49),(0x126dda2f221b81f148,33,54),(0xe29615841585d57890,34,47),(0x698940a11ca8d5cb10,35,41),(0x7860821c7550f4160d0,35,47),(0x4ccc876c463ceb414,36,38),(0xae12246645785e968c,36,40),(0x9e87fe32d96f69b2e2,38,44),(0x2f5e3b68636a61518,38,51),(0xe27ec0d7b71328d58,39,44),(0x90e58318d67bf267ce,39,46),(0x85d6077f074ae04096,39,50),(0x13532f779e01478e3b,39,55),(0x3f3747e39c8ccc2138,40,45),(0xd3bcb9a0cabf5648e,40,46),(0x4d2301c3cab0dd3a4c,40,55),(0x115eb45f74954b6ea8,42,51),(0xa0e381a1c5774ffbbce,43,44),(0x1675fa110e0ba6ade4c,45,45),(0xfdc777dac50c4ae8826,45,54),(0xfb517d1254e44b808de,46,49),(0xe7ab3d38c1b774c7226,49,50),(0x43156c9e5e713c5126,49,55),(0x28b65a2a3dd3a44c05e,54,54),(0xf694a9c703bd91cb3e1,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2850 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2850

namespace W113Vega13.C00.N2852
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2852
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2852.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,94584,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13302012e0209020306]⟩,⟨2,38317,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013601320131022308]⟩,⟨2,72303,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201360135013206]⟩,⟨2,0x1aa79,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f020131012e012c020308]⟩,⟨2,0x18cfa,0x1001010111002,[.raw 2 0x1f7757f 12 0x12f0203040131012e012c06]⟩,⟨2,0x191e8,0x101201010001,[.raw 2 0x377ddfd 8 0x137020136020104]⟩,⟨2,0x22698,0x121001010011,[.raw 2 0x377ddf5 6 0x13502013602]⟩,⟨2,82037,0x110101001112,[.raw 2 0x35ddf57 12 0x131012e012c020308012f02]⟩,⟨2,0x1bef5,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1370136012d06012e020304]⟩,⟨2,96114,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602013502]⟩,⟨2,8726,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,34571,0x110012000111,[.raw 2 0x35f7fd5 12 0x12e0201370136012d020308]⟩,⟨2,4284,0x1011011020011,[.raw 2 0x1d75ff5 10 0x1360135013206012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2852.length) := [(5127,0,0),(10372,0,1),(11072,0,2),(10505,0,3),(10387,0,4),(10172,0,5),(10573,0,6),(10417,0,7),(10876,0,8),(10563,0,9),(10306,0,10),(10007,0,11),(11036,0,12),(5262,1,1),(11276,1,2),(10527,1,3),(10495,1,4),(10019,1,5),(10507,1,6),(10203,1,7),(10839,1,8),(10673,1,9),(10360,1,10),(9941,1,11),(10896,1,12),(5437,2,2),(10537,2,3),(10898,2,4),(10345,2,5),(10009,2,6),(9899,2,7),(9957,2,8),(11179,2,9),(10674,2,10),(10653,2,11),(9628,2,12),(5261,3,3),(10482,3,4),(10466,3,5),(10558,3,6),(10510,3,7),(10555,3,8),(10515,3,9),(10554,3,10),(10558,3,11),(10474,3,12),(0x30ae8,3,13),(0x53901,3,17),(0x19d84,3,24),(22275,3,26),(53309,3,38),(0x20998a,3,48),(59774,3,53),(5194,4,4),(10313,4,5),(10542,4,6),(10468,4,7),(10711,4,8),(10538,4,9),(10389,4,10),(10180,4,11),(10851,4,12),(5289,5,5),(10857,5,6),(10843,5,7),(10926,5,8),(10105,5,9),(10403,5,10),(10353,5,11),(11074,5,12),(5259,6,6),(10734,6,7),(10313,6,8),(10406,6,9),(10637,6,10),(10922,6,11),(10245,6,12),(5446,7,7),(10543,7,8),(10194,7,9),(10577,7,10),(10842,7,11),(10567,7,12),(23031,7,39),(4993,8,8),(10639,8,9),(10753,8,10),(11109,8,11),(9764,8,12),(5365,9,9),(10435,9,10),(10110,9,11),(10595,9,12),(5237,10,10),(10347,10,11),(10794,10,12),(5094,11,11),(11395,11,12),(0x12b3ea,11,46),(0xaee2c,11,48),(4796,12,12),(0x8ae0b,12,45),(33191,13,14),(0x3fc5a,13,35),(0x8e1ac,13,44),(24803,14,51),(0x26e96,14,53),(0x31ca8,16,35),(42350,18,47),(0x1fa43,20,35),(0x1e630,20,45),(0x19a277,24,35),(0xb1a96,24,49),(0x4e93d,24,55),(0x26638,26,55),(0x4b15a,29,35),(0x297f8,29,45),(0x95a8a,29,55),(1983,31,43),(0x694b6,32,49),(0x14e594,34,45),(0xb575b,34,48),(0x6c83e,34,52),(47854,35,39),(33084,35,40),(0x287eab,35,47),(0x16c4ef,35,50),(0x894dc,35,51),(10976,36,39),(0x1f58b9,36,54),(45718,38,44),(21284,39,43),(43143,39,46),(10621,39,47),(3643,39,48),(6684,39,51),(10354,39,54),(31733,40,45),(26789,40,47),(563,40,48),(0x2c57b4,43,44),(0xae889,43,46),(0x391cf,43,49),(0x1e220,43,55),(0xa3146,44,45),(0xa883c,44,47),(0xa0cd2,45,45),(0x28726,45,48),(0x34ac2,45,49),(0x2c114,45,53),(0x5364a,45,54),(0x45506,46,49),(0x3ce7b,46,51),(0x86319,46,53),(0x92837,46,55),(0x2a9c0,47,51),(95140,47,52),(0x262c9,47,55),(0x3def7,48,53),(0x632cf,49,50),(44338,49,52),(0x7a3b3,50,55),(0x78a4f,52,52),(0x506ae,53,53),(0x67095,53,55),(68380,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(478,![9,8,5,0,10,-20,-10,-10,-20,-16,-9,38,40]),(570,![10,24,40,0,6,-23,-16,-27,-4,24,-1,-17,-12]),(497,![21,20,-25,0,13,18,-14,-3,-30,10,11,29,-40])]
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
theorem conclusion : AffineWireTree.Solves t2852 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2852

namespace W113Vega13.C00.N2853
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2853
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2853.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,85020,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,21406,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13302012e0209020306]⟩,⟨2,52055,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x133020904012e020304]⟩,⟨2,80677,0x101101210001,[.raw 2 0x375ddfd 12 0x131012f012b020608013702]⟩,⟨2,56283,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013601320131022308]⟩,⟨2,78040,0x120101010001,[.raw 2 0x37dddfd 8 0x134020137020904]⟩,⟨2,49218,0x1021010101110,[.raw 2 0x1f77757 8 0x137020904013402]⟩,⟨2,3991,0x1001010121110,[.raw 2 0x1f77757 12 0x1370132012b020908013402]⟩,⟨2,74007,0x111011020011,[.raw 2 0x3575ff5 8 0x135020704012c02]⟩,⟨2,52878,0x110101000112,[.raw 2 0x35ddfd7 12 0x131012e012c06012f020304]⟩,⟨2,67434,0x110101001112,[.raw 2 0x35ddf57 12 0x131012e012c020308012f02]⟩,⟨2,0x26c34,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f020131012e012c020308]⟩,⟨2,4553,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13601320131022308012b02]⟩,⟨2,32908,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,2098,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,28554,0x1011011020011,[.raw 2 0x1d75ff5 10 0x1360135013206012b02]⟩,⟨2,19948,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201360135013206]⟩,⟨2,0x20440,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2853.length) := [(4851,0,0),(10005,0,1),(10253,0,2),(10242,0,3),(10203,0,4),(10830,0,5),(9933,0,6),(10205,0,7),(10482,0,8),(10907,0,9),(9930,0,10),(9649,0,11),(9881,0,12),(4476,1,1),(10382,1,2),(10185,1,3),(10730,1,4),(11061,1,5),(9870,1,6),(10290,1,7),(10743,1,8),(9786,1,9),(9771,1,10),(10218,1,11),(9468,1,12),(4712,2,2),(10197,2,3),(9886,2,4),(10297,2,5),(10900,2,6),(10600,2,7),(10101,2,8),(10590,2,9),(10727,2,10),(9374,2,11),(10314,2,12),(5110,3,3),(10193,3,4),(10192,3,5),(10203,3,6),(10203,3,7),(10216,3,8),(10189,3,9),(10204,3,10),(10227,3,11),(0x32eea5,3,12),(0x93e3c,3,14),(0x5544c,3,18),(0x59083,3,37),(73396,3,38),(0x2629f,3,47),(4618,4,4),(10257,4,5),(10718,4,6),(10786,4,7),(9989,4,8),(10540,4,9),(11051,4,10),(9878,4,11),(9752,4,12),(4557,5,5),(10353,5,6),(9764,5,7),(9686,5,8),(10113,5,9),(10204,5,10),(11079,5,11),(10829,5,12),(4738,6,6),(9776,6,7),(10507,6,8),(10032,6,9),(9527,6,10),(10550,6,11),(10214,6,12),(4831,7,7),(10398,7,8),(9910,7,9),(9827,7,10),(10594,7,11),(10590,7,12),(0x1e8983,7,35),(4655,8,8),(10059,8,9),(10400,8,10),(10419,8,11),(11635,8,12),(4888,9,9),(9701,9,10),(11604,9,11),(9566,9,12),(0x130ddc,9,45),(4778,10,10),(10289,10,11),(10861,10,12),(4160,11,11),(10044,11,12),(0xca94a,11,45),(3926,12,12),(0x2214ab,12,46),(0x35bba,14,43),(0x221d6,14,44),(70279,17,43),(10734,18,53),(12371,24,39),(0x36d92,24,45),(0x8302c,24,49),(0x1a606,24,55),(93050,25,52),(0x289f2,29,45),(4784,31,39),(32781,31,52),(83169,31,55),(407,32,39),(0x59081,32,49),(5268,35,38),(0x1e6ca,35,39),(33108,35,40),(0x2233e4,35,44),(70816,35,46),(0x24467d,35,47),(0x22d07b,35,50),(31268,35,51),(0x19285,35,54),(0x2efe9,35,55),(68246,36,38),(15265,38,44),(27177,38,47),(25913,38,49),(50402,39,51),(3061,40,45),(0x32b44,43,43),(0x1c60a3,43,44),(0x2ab11,43,45),(0x379d2,43,47),(0x8abd8,43,48),(0x86425,43,52),(16032,44,46),(0x35a0a,44,50),(96669,45,45),(0x4bcfc,45,47),(0x2d20c,45,48),(0x7ea43,45,49),(0x23e26,45,51),(0x240e9,45,52),(0x16c7f6,46,49),(0x7edee,46,51),(95662,46,55),(0xa6b2b,47,47),(0x28a7c,47,55),(94755,48,48),(0x280c7,48,52),(0xe5ba4,49,50),(47938,49,53),(0x64965,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(418,![14,14,16,0,14,-27,-9,-16,-23,-13,-15,36,40]),(25,![17,-40,-19,0,6,19,19,27,-21,-36,9,6,15]),(2723,![22,20,0,0,-30,-23,21,8,-1,-13,31,40,-40]),(432,![4,37,-30,0,-21,-15,29,15,-27,26,24,-34,40]),(37981,![1,-1,3,0,-1,-1,2,0,-2,-1,-3,3,4]),(4221,![2,1,1,0,-1,0,0,-2,-1,4,-2,3,-3]),(339,![18,9,5,0,-7,3,-3,-16,-8,40,-22,31,-35]),(1689,![17,-10,-19,0,40,-25,12,-29,20,-13,-7,2,-8])]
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
theorem conclusion : AffineWireTree.Solves t2853 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2853

namespace W113Vega13.C00.N2854
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2854
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2854.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x416f0469e7d0061e,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13302012e0209020306]⟩,⟨2,0x43549a5d82b22c1e,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b020135013201310223020a0a]⟩,⟨2,0x72b74412bfa0eac,0x1001210101110,[.raw 2 0x1f77757 10 0x1350209020106013402]⟩,⟨2,0x401160056c94f156,0x110201010001,[.raw 2 0x35fddfd 10 0x1340201350209020106]⟩,⟨2,0x2488d896f2f31bf0,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f020131012e012c020308]⟩,⟨2,0x304a40b299a0be12,0x1001010111002,[.raw 2 0x1f7757f 12 0x12f0203040131012e012c06]⟩,⟨2,0x2b4f650eb12b72e,0x1001010211001,[.raw 2 0x1f77d7d 29 0x12f02030405350a3314310f2e0a2d052b0a230420021e021402101917]⟩,⟨2,0x35c1ad4c412c6e92,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0xd8ed1caaf800a06,0x1001210101100,[.raw 2 0x1f7775f 10 0x1350209040134020104]⟩,⟨2,0x1eded2d603852092,0x1000210110100,[.raw 2 0x1ff75df 10 0x1330207040131020304]⟩,⟨2,0x3ea7c0b4b65d04,0x1010210101100,[.raw 2 0x1df775f 12 0x135020a0401320131012b06]⟩,⟨2,0xbb3b74a68e38766,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x1350134012d020908012e020304]⟩,⟨2,0x13ffaec1790e30ce,0x110201010011,[.raw 2 0x35fddf5 10 0x1340201040135020904]⟩,⟨2,0x13472e1b3e47ab8,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013502]⟩,⟨2,0x74439713e613eb8,0x1001012100110,[.raw 2 0x1f777d7 12 0x135012e012d020908013002]⟩,⟨2,0x195339dc5f414772,0x110012000111,[.raw 2 0x35f7fd5 12 0x12e0201350130012d020908]⟩,⟨2,0x87bec6d5db13678,0x110101200110,[.raw 2 0x35ddfd7 29 0x5350a3314310f2e0a2d052b0a230420021e021402101917012f020304]⟩,⟨2,0x1bbe9a09fa8fecd8,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020a04]⟩,⟨2,0xb582b1f3abc8fe4,0x111011001211,[.raw 2 0x3575f75 10 0x12e0209020306013302]⟩,⟨2,0x13bc8baa8e47fbaa,0x101201010011,[.raw 2 0x377ddf5 12 0x1320131012b060135020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2854.length) := [(0x1f19146c53a82e90,3,13),(0xbdc350fdb59691c0,3,17),(0x760b98a82e4947d8,3,18),(0xd8b2773521171c,3,26),(0x5504bac8022462e,3,38),(0x344b0cc271b224c8,3,41),(0xfe774e18fa633904,9,29),(0xcddc552ac14149c,10,40),(0x19234ad4b0fe93cb4,10,49),(0x6da926a6fd1df3774,10,53),(0x61baf8cdf8b651d0,13,14),(0x15bc968775016e710,13,35),(0xf4aeb8a04c819a90,13,43),(0x13c277e4229cd328e,13,44),(0xe32c1892741ebca0,13,53),(0x31526d19b99e3400,14,14),(0xf5dfc00632e92ed2,14,43),(0x1985d1dd73cf407e,14,44),(0x7e18a354d3487d0,14,46),(0xc2cde4e3ac6134a,16,46),(0x30cad325c0088fcc,19,45),(0x13810a1e96a71507c,20,35),(0x80757e8f07b86c34,20,45),(0xa9189c21f7c47490,21,35),(0xfeeef150e565f48,22,22),(0x213c2b1868af120,22,38),(0x1debfa3c91d0e02,22,39),(0x1194239eb88e08da,22,46),(0x17d05e5c0e23f270,22,49),(0x3e1687ca8f21d38e,22,52),(0xc12aa23c899803c4,23,35),(0x5f300582c8622e80,24,34),(0x1196fb6f616da0aa0,24,35),(0xba60cfeb506b3ce,24,39),(0x15e4bd6d336631a6,24,45),(0x20abb370458c43078,24,49),(0x2e032d18b402b5c98,24,53),(0x66d37eda40ea6b12,25,47),(0x1a76b7d83fc49a7c,25,50),(0x5aba236e2ed0e740,26,48),(0x6dd559d23d9ae3c,26,50),(0x31b8234e27dcd3ae,28,45),(0x416b1af214dd2a98,29,29),(0x1800bfde85bb012a,29,45),(0x9a8da113a042b968,29,47),(0x11eb33c5054c76fd8,29,49),(0xc6f51024b26a20e,31,46),(0x256adb240fe43e3e,32,45),(0xa9c36df1f1b57b42,32,47),(0xff3ee4c1a445de66,32,49),(0x4251f5b4102f6b30,32,52),(0x9913be8cbe5297fa,32,53),(0xfb554766a63e2600,33,35),(0x1c6e58a25d1e2a7a,33,45),(0x115429de5ae0186c,35,38),(0x187b5c97abc5fd4,35,40),(0x4d1955f652e80da,38,45),(0x9c27e1cd84001c0,39,46),(0xb852360cfe06f58,41,45),(0x72526b94e1c2ab9,42,46),(0x2e60c334d481753f5,43,43),(0x268a5f2ac3da11f48,43,44),(0xff9386b5f806de57,44,45),(0x216c8aa6fa30514c,45,45),(0x40b0735c078c28e39,46,49),(0x33d527fe21dcb5fae,46,53),(0x1cffbdbe5bf4942da,47,47),(0x6a1bc4e81bb943a,47,50),(0x15019a50e176e093f,48,48),(0x14c55aa3b79eed48,51,51),(0xe10478696cbd8321,51,52)]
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
theorem conclusion : AffineWireTree.Solves t2854 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2854

namespace W113Vega13.C00.N2856
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2856.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x18b5f7681ba291182f4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xd205f7e7f72c647dd8,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12f0205350a3405330f310a2d0a230820081f04101913]⟩,⟨2,0xb2e861b391a14508e2,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f020131012e012c020308]⟩,⟨2,0x287f45cf4c662cfb90,0x1001010111002,[.raw 2 0x1f7757f 12 0x12f0203040131012e012c06]⟩,⟨2,0xc7ff90e4f5465e5604,0x1000200110100,[.raw 2 0x1fff5df 10 0x1330201310207020306]⟩,⟨2,0x509087a1e4f7e04b88,0x1001000111002,[.raw 2 0x1f7f57f 28 0x1350202933302932e042a0b29282102841f01961b2819280f088113]⟩,⟨2,0x5d27b014977e0e1410,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013102]⟩,⟨2,0x293e7ab522118c3ab4,0x1000210110100,[.raw 2 0x1ff75df 10 0x1330207040131020304]⟩,⟨2,0xd46ef13df02e054bbe,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13202012b020a04]⟩,⟨2,0x1b719db43ef1984482,0x110101012001,[.raw 2 0x35dddfd 6 0x13002013402]⟩,⟨2,0x27c9081ed1bfe18a4,0x1011011020011,[.raw 2 0x1d75ff5 8 0x132020a04012b02]⟩,⟨2,0x167392fad75bec94f2,0x1001100111200,[.raw 2 0x1f5f57f 21 0x535053405310a2c0220021d0418020e0f11012e02]⟩,⟨2,0x77b7e55d92ad31498c,0x1001010101210,[.raw 2 0x1f77777 23 0x1340205350a330a300a2e0220021d021b0218020e0f13]⟩,⟨2,0x94ad484c1a18876d70,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013002]⟩,⟨2,0x34fe4d07dc58e2a682,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2856.length) := [(0x4cdd05abfc80539104,7,39),(0x12de50358e676bc9180,10,39),(0x83c589fc3b88436d5c,13,13),(0x4541b545ac223c4f4c,13,14),(0xf5f0aedd8742522988,13,16),(0x56d4d4ea75911a8d34,13,33),(0x661ab1dc41951be100e,13,44),(0x2ff400dc8c571a4764,13,45),(0x1d89d890097540f11c,13,53),(0x1156653b0ef4863bbbe,14,43),(0x2b6d857f6b82265e9d2,14,46),(0x50fc54d36b1e519ba0,14,51),(0x16b14061ff59cc6bec4,15,51),(0x35abb7083a8993b659c,15,53),(0xadf79dd94707a8dc0,16,24),(0x517962bcb75c60cdb0,16,33),(0x1528a557a2728c6049c,16,50),(0xc6ed289a18bf67b34,17,43),(0xb05a2c72f3a78b756e,20,46),(0xf56675307144a43118,20,47),(0x905a4df275a3cbeac8,21,53),(0xb77c65e02e935e09ac,22,36),(0x482d26f93ad1e5f564,22,49),(0x13f4d3df0bf54e9316a,22,51),(0x7374b57a9d71105c12,23,47),(0x155d5f35c509d47a3c8,23,52),(0x1738e92a9bf287809c,24,25),(0x1b6ab1dfd6572bb6934,24,30),(0x4c8a7551b104acf1bd0,24,36),(0x16de71d9999f86a364,24,39),(0xad394e373672be3bb4,24,43),(0x76acbf48127c51dbd2,24,46),(0x148223e351de98f0364,24,47),(0x53bf9cc84224e9bd9a2,24,49),(0x11c7a38e0c346f2645c,25,29),(0x44711e058ff33a463c,25,50),(0x850ff6ab8b30ed158c,26,36),(0xf49258d9fe68137bc8,26,50),(0x1b6c8b1c898cd39dee0,26,51),(0x6003649efa14bf99a54,26,53),(0x251a62d272bb9a0f4be,27,47),(0x2341f9903a1f2b69c8,29,30),(0x474b22f85de4c4492c,29,39),(0x1fbe595412f23e5782,29,40),(0x1798f2c5863d6d84,29,41),(0xb1e4e82c222c616b7a,29,46),(0x454f8669fed6f344b94,29,49),(0x1b8b0cee1dcbc74d7f4,30,48),(0xe12bca73d3e1db9be6,30,50),(0xd3fb595778035e4da8,31,31),(0x272217edb8ef921ee4,31,43),(0x28291124a2c5377228,32,39),(0x4cbced4b34becb0abbc,32,48),(0x1240f06b301a6ab5afa,32,49),(0x40d647f860ab8ad82c8,32,51),(0x6973ebf6f2397e81aa,33,51),(0x22a7299014d014b4cae,33,53),(0x7a74d27073c4321e54,35,40),(0xe7f683cb91a3cd2248,36,38),(0x74b9e69bd58e20e94,38,39),(0x105330b7246e529ef36,38,53),(0x6eba8c4e659620d33e,39,43),(0xd27638cda030211478,39,46),(0x6134a8b93e2cb597c8,39,47),(0x100c2fb453ab64a2590,39,52),(0x6d133563b150ede160,40,46),(0x624a4763d5fa224093,40,47),(0x8970555302e10e39,40,52),(0xe1cdcee2e794acab6,41,52),(0x3550d2f132f21b92ba,41,53),(0x5676d942918679bdb3,42,46),(0x39edf8b3d11c42ea39,42,52),(0x34f2bb8c3057fbda226,43,51),(0x2a33f0aa37a05dd5bf0,45,45),(0x1f3d89a27d1d4b071e8,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2856 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2856

namespace W113Vega13.C00.N2859
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2859
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2859.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x20882,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1f683,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020a04]⟩,⟨2,97110,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,42172,0x1001010100112,[.raw 2 0x1f777d7 17 0x23401330131012f012e0200020d013002]⟩,⟨2,38125,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013002]⟩,⟨2,83216,0x1001210100110,[.raw 2 0x1f777d7 23 0x233578343c334131232f01293c240a1b0c187813013002]⟩,⟨2,43506,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020131020704]⟩,⟨2,0x1b906,0x110101012001,[.raw 2 0x35dddfd 6 0x13002013402]⟩,⟨2,26273,0x110101011002,[.raw 2 0x35ddd7f 17 0x13002023401330131012f012e0200020d]⟩,⟨2,378,0x110201011001,[.raw 2 0x35fdd7d 23 0x13002233578343c334131232f01293c240a1b0c187813]⟩,⟨2,23964,0x110101021001,[.raw 2 0x35ddf7d 19 0x13002013601350134012f012d012b0204020f]⟩,⟨2,63087,0x1001010210001,[.raw 2 0x1f77dfd 21 0x12f0205340a31052d052c0a230420041f02100f11]⟩,⟨2,7849,0x1001010110002,[.raw 2 0x1f775ff 14 0x12f02013401310130012e012c0a]⟩,⟨2,7725,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1a2c1,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12f0201350134013006]⟩,⟨2,25258,0x110101021110,[.raw 2 0x35ddf57 16 0x136013501340230012d012b0c012f02]⟩,⟨2,55761,0x110101001112,[.raw 2 0x35ddf57 14 0x13401310130012e012c0a012f02]⟩,⟨2,3581,0x1011011000211,[.raw 2 0x1d75ff5 8 0x136020604012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2859.length) := [(5903,0,0),(13390,0,1),(13101,0,2),(13076,0,3),(11271,0,4),(13194,0,5),(13507,0,6),(13495,0,7),(13246,0,8),(13344,0,9),(13462,0,10),(12919,0,11),(13064,0,12),(6357,1,1),(12465,1,2),(12534,1,3),(13129,1,4),(12805,1,5),(13129,1,6),(12989,1,7),(13136,1,8),(12778,1,9),(12860,1,10),(12393,1,11),(12204,1,12),(6396,2,2),(12905,2,3),(13182,2,4),(13072,2,5),(12932,2,6),(12838,2,7),(12927,2,8),(12591,2,9),(12907,2,10),(12280,2,11),(12719,2,12),(6580,3,3),(13377,3,4),(13046,3,5),(12498,3,6),(12553,3,7),(12728,3,8),(12814,3,9),(12868,3,10),(12553,3,11),(12944,3,12),(0x1ba99d,3,51),(5591,4,4),(13625,4,5),(13434,4,6),(13476,4,7),(13527,4,8),(13427,4,9),(13433,4,10),(12686,4,11),(13157,4,12),(6287,5,5),(12289,5,6),(12383,5,7),(12386,5,8),(12726,5,9),(12619,5,10),(13414,5,11),(13390,5,12),(6371,6,6),(12675,6,7),(12341,6,8),(12453,6,9),(12509,6,10),(13490,6,11),(13166,6,12),(27765,6,16),(0x188559,6,35),(43983,6,39),(6358,7,7),(12439,7,8),(12653,7,9),(12537,7,10),(13392,7,11),(12979,7,12),(6352,8,8),(12834,8,9),(12436,8,10),(13287,8,11),(13006,8,12),(6613,9,9),(12652,9,10),(13027,9,11),(12542,9,12),(6368,10,10),(12947,10,11),(13108,10,12),(6107,11,11),(11853,11,12),(0x575db,11,48),(6242,12,12),(0x9639a,12,45),(0x86abe,12,54),(0x1ee18,13,45),(0x5b3d8,13,48),(0xf5f86,13,52),(5386,15,45),(7221,16,50),(0x387d7,16,52),(0x19ce3,18,48),(0x54395,19,48),(0x2b941,23,34),(0x9cdd6,24,34),(0x3ac60,24,45),(0x55fee,24,52),(42603,27,45),(92986,29,44),(0xa9600,29,45),(0x6f4d6,29,48),(29784,29,49),(0x7ce16,29,52),(0x3d899,29,55),(31163,32,39),(2888,32,40),(72322,32,49),(8135,32,51),(0x4cba2,32,55),(0xef9a0,34,50),(43337,35,39),(0x14e90f,35,51),(0x13ee29,35,54),(0x22442,36,38),(99313,36,43),(9580,38,45),(53592,38,47),(48931,38,48),(59063,38,49),(41767,38,55),(47,39,39),(0x22755,39,52),(13886,40,48),(3715,41,45),(0x389e2,43,43),(0x161892,43,44),(0x93f1d,43,52),(0xcd23f,43,55),(0xaa830,44,53),(0x1268f5,45,47),(0x7a878,45,50),(0xd1531,45,51),(0x42da5,45,54),(0x3fb6d,46,49),(0x8e737,46,51),(0x3f518,46,55),(0x4e20d,47,47),(0x7105c,47,49),(0x2f23d,47,53),(0x1eb008,49,53),(0x171bc0,49,54),(0x1af9d7,50,55),(0x46aa9,51,52),(0x3442a,51,53),(0x34284,53,55),(0x243ac9,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(595,![10,18,13,1,18,-27,-24,-19,-21,-4,-14,40,29]),(909,![12,2,11,-14,-3,-5,25,11,-18,-40,7,-13,18]),(952,![11,23,-20,-40,-15,-20,22,26,4,12,-15,30,-25]),(580,![40,13,-6,-6,7,-15,-16,-4,-6,16,13,-32,-5]),(518,![17,-22,-17,10,-7,21,4,14,-40,17,15,19,6])]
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
theorem conclusion : AffineWireTree.Solves t2859 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2859

namespace W113Vega13.C00.N2861
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2861.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x1e2581f13135dfab2700,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12f0201350134013006]⟩,⟨2,0x5c5cae138a7c98fee38e,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12f0205371931052d192c052b0127322306210220061f061e02103219]⟩,⟨2,0x3dcaa9f5dab9df8cd0c,0x1000200110100,[.raw 2 0x1fff5df 12 0x13302013401310130020708]⟩,⟨2,0xd1249070787ab5aea34,0x1001010121001,[.raw 2 0x1f7777d 37 0x1340130012f06323801af3701af357d33193001af2b04270126282114100a0e280d02ac19]⟩,⟨2,0x3305664aa3635e40db48,0x110101012001,[.raw 2 0x35dddfd 6 0x13002013402]⟩,⟨2,0x6bfd95608f615dc1066,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b024b387d371931642f4b2e012a0528092702ac24019623141932160a1502931b]⟩,⟨2,0x220abf8b15bdd5e6be66,0x100100121100,[.raw 2 0x37df75f 29 0x12b020a385537193655320f2e0f2c02280126041f04151410080f7819]⟩,⟨2,0x112f5b27722148d3a510,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x13036f8ab0da571ac016,0x1001200110001,[.raw 2 0x1f7f5fd 14 0x131012f012c0601350134013006]⟩,⟨2,0x418de7f716415697b5dc,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x46b6e24796d6da11a856,0x111011020011,[.raw 2 0x3575ff5 10 0x137020b020706012c02]⟩,⟨2,0xae92fdc59cbbf0edd84,0x1011011200011,[.raw 2 0x1d75ff5 34 0x4b387d371931642f4b2e012a0528092702ac24019623141932160a1502931b012b02]⟩,⟨2,0x294728e402586c8f13be,0x1001100111002,[.raw 2 0x1f5f57f 14 0x13401310130012f012c0a012e02]⟩,⟨2,0x22dddbcf1c72985d11a0,0x1001010100112,[.raw 2 0x1f777d7 25 0x5381e3414331431192f142e052b041f041602122315013002]⟩,⟨2,0x2998b0b3fbeaae0aa9c0,0x1001010120110,[.raw 2 0x1f777d7 27 0x5370f3614350a340f2f142d142b041a0218020f020d2317013002]⟩,⟨2,0x34326a15959dfc11123c,0x1001010101120,[.raw 2 0x1f7775f 25 0x13402053805370a30052f0a2e052d052b1424061d04101915]⟩,⟨2,0x238c2bd56f92c4001ea2,0x110101010021,[.raw 2 0x35dddfd 25 0x53805370a30052f0a2e052d052b1424061d04101915013402]⟩,⟨2,0x138b572283a017c661d6,0x110101020110,[.raw 2 0x35ddfd7 37 0x323801af3701af357d33193001af2b04270126282114100a0e280d02ac1901340130012f06]⟩,⟨2,0x689573bbe5867875502,0x110101021110,[.raw 2 0x35ddf57 38 0x29338029337193602933502933402c530192e192c02ac2b012709264621641003f41b012f02]⟩,⟨2,0x1826175a983fb49d7406,0x110101001112,[.raw 2 0x35ddf57 14 0x13401310130012e012c0a012f02]⟩,⟨2,0xae295eb48c9eb16dc88,0x1100100121100,[.raw 2 0x17df75f 10 0x12c020b040137020704]⟩,⟨2,0x51d8abf3c4bf3b68ed6,0x110101200110,[.raw 2 0x35ddfd7 35 0x537463350312d2e192d0f2b0127322302210a20141e04160610731b01340130012f06]⟩,⟨2,0x63238877dbf62d0b5f4,0x110121000110,[.raw 2 0x35ddfd7 10 0x1350201340130012f06]⟩,⟨2,0x48024ff28913075e4c,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013602]⟩,⟨2,0x29fd65c8a3f2ab003da8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x1f3008cdc0d0e94529b0,0x1001001020011,[.raw 2 0x1f7dff5 10 0x13802012b020a020706]⟩,⟨2,0x5d56ee2bd3d472e9a53a,0x1001001010021,[.raw 2 0x1f7ddfd 12 0x13802013501340130022208]⟩,⟨2,0x956d9d88f1d17b1e3de,0x111011200011,[.raw 2 0x3575ff5 10 0x1310223020706012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2861.length) := [(0x1c1c8a2d2c7e2c1a573e,3,39),(0xcca95a7935dfff7364a,3,40),(0x2c47a4bd1fa27e130e24,13,18),(0x188b10babf2bd7c250f2,13,49),(0x1040448e5feb2d36a2df6,13,56),(0x24574e36ca6d38a2cd20,14,14),(0xedd87e3a22bb58c474c8,14,16),(0xad948ae8076fc472e05c,14,35),(0x5dfbf04adf91115c8a80,15,18),(0x7b9553ebb573bf19a18,16,16),(0xb43a4388c1eb0cd3e0,16,22),(0x764728a24acd7fa42fe8,16,43),(0xba1bdd1a68b2925c9632,16,48),(0x12803e34f82064174b746,16,52),(0x8f3ba8f915287ab8ed2a,16,54),(0x5f3cafca29b032fc5c52,17,43),(0x1acee20fb57064a94b58c,17,56),(0x6d8c1fd11aa6431eb560,18,43),(0x747ba19f568d4d846c20,18,54),(0x270815f5254e9aaa8f0a,22,52),(0xf0622acfd4484eb917c6,22,56),(0xd750527fc84eeb95224,24,39),(0x1271299151a4a3c2840e0,24,47),(0x6f45c862c9d06d2603f8,24,49),(0x357b880a1228e75da06a,25,49),(0xcf425a2c025cd46bd5f2,25,55),(0x19ff023a590ab08a62a0e,26,47),(0x155bd7ad0dfa662d5438,26,51),(0x67b7c8553f436dd651b4,26,56),(0x392e393cad3eb8847fd4,27,47),(0x7889d0bc150bd725d14,28,56),(0x129027b1b055c67c722b2,29,56),(0x1f34787956ddaf92f164,30,39),(0x7ca12165417b09cadab8,30,51),(0x1c9b6201591d9d2f62bc,31,32),(0x45ddcfbe6832cba94ca,31,40),(0x10aff4ececf81c8554a0,31,46),(0x478475035eca08f676d6,31,53),(0x37a465728deb7629c4d2,32,51),(0x5a52ec18bbf2e2324f90,33,48),(0x3c81f760c80c4747856e,35,38),(0x62d1b611693981cb9ca,35,39),(0x35ead8beda0eb8fb2f8a,36,38),(0x17605a90eba782f17764,38,43),(0x3a7eb2345f0b0715f3d,38,47),(0x1f50b753846af58efd15,38,49),(0x1668d443ec3ff13b956f,38,51),(0x27beedd976e8abc3bb68,39,43),(0x3c7d3c007c390469475,39,44),(0x2178a11ddbc2050724a7,39,47),(0x215bafa3924f38162baa,39,52),(0x31cdea4dc1bf28157d49,39,55),(0x1c59d46e4acb5e09369,40,40),(0x1186504c697ea283ad99,40,52),(0x1afe050aaedd9912bdc9,40,55),(0x1356fc558b731f522738,41,49),(0x1479aec5945a764507ab,42,47),(0xe605de21c57acb6940a,42,55),(0x291254c5ace7d43d86f28,43,44),(0x5efaf59e1dd2852b2ad8,43,51),(0x2815d28d60154235573ca,43,56),(0xbc9bcbbc9fc69da2fca3,46,46),(0x1442f737086e15f916999,46,54),(0x28694d4888c2921c8ddbc,49,53)]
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
theorem conclusion : AffineWireTree.Solves t2861 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2861

namespace W113Vega13.C00.N2862
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2862
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2862.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,10204,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013801370132020b08]⟩,⟨2,30867,0x100100121100,[.raw 2 0x37df75f 29 0x12b025537193655320f2e192c02280126041f04151410040f040d7819]⟩,⟨2,0x1e4da,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1d972,0x1001010110002,[.raw 2 0x1f775ff 14 0x12f02013401310130012e012c0a]⟩,⟨2,55617,0x1001010201110,[.raw 2 0x1f77f57 25 0x13402373323313c30232f192e01293c2302200c1e081c5515]⟩,⟨2,30284,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013002]⟩,⟨2,39780,0x110101012001,[.raw 2 0x35dddfd 6 0x13002013402]⟩,⟨2,81190,0x111011020011,[.raw 2 0x3575ff5 12 0x13801370132020b08012c02]⟩,⟨2,5605,0x1011011000211,[.raw 2 0x1d75ff5 8 0x136020604012b02]⟩,⟨2,25638,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12f0201350134013006]⟩,⟨2,65113,0x1001100111002,[.raw 2 0x1f5f57f 14 0x13401310130012f012c0a012e02]⟩,⟨2,16100,0x110101000112,[.raw 2 0x35ddfd7 14 0x131012e012c0601340130012f06]⟩,⟨2,43925,0x110101001112,[.raw 2 0x35ddf57 14 0x13401310130012e012c0a012f02]⟩,⟨2,0x1abd6,0x110101010021,[.raw 2 0x35dddfd 10 0x1370224020b06013402]⟩,⟨2,18700,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013602]⟩,⟨2,21429,0x1011011020011,[.raw 2 0x1d75ff5 29 0x5537193655320f2e192c02280126041f04151410040f040d7819012b02]⟩,⟨2,54741,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,57684,0x110120101100,[.raw 2 0x35df75f 6 0x13802013202]⟩,⟨2,88273,0x110110201100,[.raw 2 0x35d7f5f 8 0x13802012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2862.length) := [(2737,0,0),(4137,0,1),(4379,0,2),(4688,0,3),(5418,0,4),(4584,0,5),(3993,0,6),(4517,0,7),(4530,0,8),(4640,0,9),(4534,0,10),(4631,0,11),(4226,0,12),(2695,1,1),(4598,1,2),(4119,1,3),(4557,1,4),(4496,1,5),(5450,1,6),(4142,1,7),(4758,1,8),(4899,1,9),(4371,1,10),(4494,1,11),(4839,1,12),(2508,2,2),(4977,2,3),(4417,2,4),(4909,2,5),(3919,2,6),(4726,2,7),(4722,2,8),(4919,2,9),(4713,2,10),(4834,2,11),(4407,2,12),(2634,3,3),(4208,3,4),(4936,3,5),(4002,3,6),(5299,3,7),(4631,3,8),(4472,3,9),(5068,3,10),(4865,3,11),(4561,3,12),(2722,4,4),(4298,4,5),(4840,4,6),(4469,4,7),(4393,4,8),(4198,4,9),(4382,4,10),(4259,4,11),(4597,4,12),(2364,5,5),(4504,5,6),(5021,5,7),(4605,5,8),(4445,5,9),(4897,5,10),(4765,5,11),(4696,5,12),(2829,6,6),(3737,6,7),(4936,6,8),(5650,6,9),(4221,6,10),(4788,6,11),(4886,6,12),(2436,7,7),(4772,7,8),(5125,7,9),(4867,7,10),(5108,7,11),(4407,7,12),(2334,8,8),(4462,8,9),(4797,8,10),(4675,8,11),(4841,8,12),(1891,9,9),(4838,9,10),(4277,9,11),(5186,9,12),(2425,10,10),(4921,10,11),(4558,10,12),(2295,11,11),(4785,11,12),(0xcc2f7,11,44),(17455,11,48),(0x20c44,11,49),(2320,12,12),(0x569d1,12,14),(0xed3f9,12,46),(6669,12,52),(0x1e9ea,13,52),(0x65927,14,35),(0x74e49,15,48),(0x292a6,15,52),(55386,16,31),(43580,16,48),(0x683e1,17,48),(0x19e9f,18,35),(0x3d5b2,18,45),(45326,18,48),(12118,18,54),(0x1f485,18,55),(0x18bd1,24,34),(0x80bcc,24,45),(10356,24,48),(0x49cf2,31,48),(83718,33,48),(0x1e4a6,34,39),(30175,34,40),(6404,35,39),(0x18d0c3,35,50),(43916,35,51),(12357,36,39),(48800,36,40),(0xc486c,36,47),(0xa5df3,36,54),(0x2cf8a8,36,55),(0x3d383,36,56),(50112,38,49),(17468,38,52),(69,39,39),(6716,39,49),(43861,39,51),(1343,39,56),(1082,40,40),(15358,40,44),(7981,40,47),(12016,40,49),(42335,40,51),(5830,40,56),(0x508f3,43,43),(0x212275,43,44),(0x3b40d,43,45),(0x150931,43,47),(0x2abed,43,48),(0x1ed2ad,43,49),(0x116cd6,43,51),(0x11573c,44,50),(0xa8e87,44,51),(0x3b32f,45,52),(0xa0813,45,55),(0x42348,46,49),(0x953c0,46,51),(0xe86bb,47,47),(0xaf3ac,47,52),(0x1ce03a,47,55),(0x2e368,47,56),(0x18ce63,49,50),(98601,49,53),(0xfd044,49,55),(0x33d97,50,51),(0x60a37,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(537,![23,23,19,1,12,-21,-24,-25,-25,-11,-5,40,37]),(69,![10,1,14,-4,-10,-7,23,20,-9,-40,8,-16,14]),(753,![11,-25,15,26,-9,11,-40,23,-2,-9,13,7,-10]),(70122,![1,-2,-3,3,4,2,1,1,-4,1,-2,-2,3])]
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
theorem conclusion : AffineWireTree.Solves t2862 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2862

namespace W113Vega13.C00.N2865
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2865
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2865.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x65bb734f65999b38f1c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x348624414e95407a23a,0x1000200110100,[.raw 2 0x1fff5df 12 0x13302013401310130020708]⟩,⟨2,0x14354ead2a8b5ffb860,0x110101010021,[.raw 2 0x35dddfd 10 0x1380224020a06013402]⟩,⟨2,0x27300d924906876d510,0x110101011002,[.raw 2 0x35ddd7f 23 0x130020538193414330f31142f0f2e041f041602121e13]⟩,⟨2,0x3648bb5a4aa92cc8ec4,0x102101010001,[.raw 2 0x37dddfd 8 0x137020134020a04]⟩,⟨2,0x1925661c882c429628c,0x110101012001,[.raw 2 0x35dddfd 6 0x13002013402]⟩,⟨2,0x21f83664943de72662e,0x112101010001,[.raw 2 0x35dddfd 8 0x137020a04013402]⟩,⟨2,0x2715278dab7687ef14c,0x101201010001,[.raw 2 0x377ddfd 10 0x1370201340224020a06]⟩,⟨2,0x40f46cb26e1cc3b22c6,0x1001010100112,[.raw 2 0x1f777d7 23 0x538193414330f31142f0f2e041f041602121e13013002]⟩,⟨2,0x23e7ceb6e938087d45a,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013002]⟩,⟨2,0x147e24b8a73b69aca92,0x1001210100110,[.raw 2 0x1f777d7 25 0x1e37233578343c332331232f01293c240a1b0c147815013002]⟩,⟨2,0x4e299915f7c98ced34,0x1001010120110,[.raw 2 0x1f777d7 19 0x138013502340133012f020a0204020f013002]⟩,⟨2,0x3c30bbcc1d92f8685fe,0x101001010021,[.raw 2 0x377ddfd 10 0x1380201340224020a06]⟩,⟨2,0x3aabbb74ad36cde04ee,0x101001020011,[.raw 2 0x377dff5 10 0x13802012c020a020706]⟩,⟨2,0x55c1ae60e13947e12d4,0x1001010210001,[.raw 2 0x1f77dfd 21 0x12f0205340a31052d052c0a230420041f02100f11]⟩,⟨2,0x635ac40be47bdbfa450,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12f0201350134013006]⟩,⟨2,0x38bc1936105c681e050,0x110101020110,[.raw 2 0x35ddfd7 16 0x1380135012c020a0801340130012f06]⟩,⟨2,0x3da14c7e64cc10880a,0x110101021110,[.raw 2 0x35ddf57 16 0x138013501340130012c020a0c012f02]⟩,⟨2,0x1be7376106670c19dec,0x100101211000,[.raw 2 0x37ddd7f 17 0x1360205330a22021b04160215020d0f0d]⟩,⟨2,0x10ac166ef521b69707c,0x1010110101120,[.raw 2 0x1dd775f 10 0x1340224020a06013802]⟩,⟨2,0xb25e5183aa40f22620,0x1001200110001,[.raw 2 0x1f7f5fd 14 0x131012f012c0601350134013006]⟩,⟨2,0x44ad976a1c5f4a44c3c,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020a04]⟩,⟨2,0x3e649a7ef78dbdbeca4,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x1ab0b4d45f03f8d65a6,0x110011000112,[.raw 2 0x35f5fd7 14 0x12e02013401310130012f012c0a]⟩,⟨2,0x1e7bd4b7318aa5c512,0x111011200011,[.raw 2 0x3575ff5 10 0x1310223020706012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2865.length) := [(0x4a18667e08079963264,10,39),(0x1d364b3ad068dce380c,10,40),(0x2112e02c8e0d9477a68,12,13),(0x5b6d99b7c7d4d6c7398,13,14),(0xae6117285b26c909944,13,18),(0x1f898fd9e923ba63d0e2,13,44),(0xc20b6abeb0298cf64de,13,56),(0x7e9df8a8c20cb6350,14,15),(0x4b0f0353c78847852e4,14,16),(0x11c11c5a575e4ad868d4,14,35),(0x17fa655081d8cfc47416,14,44),(0x1b6fa25bc8692d04e682,14,46),(0x60bedc033667effbf36,14,48),(0xbe732f23543f1e9c50a,15,44),(0x6c4b3d2cd0f7ad245ee,15,54),(0x5d1e81ba5dc344f6fa0,15,56),(0x10a0f229a2e6afce7394,16,44),(0x15878cc73e5d85109a7a,16,46),(0x222a05939a72ef5d804,16,50),(0x506414b577b7fc8b2d6,17,44),(0x73b21682065b3b7519c,17,51),(0x47a544c9ea6a21a5aac,17,54),(0xba8c77944849ab0d6c0,18,56),(0x3ddc29eb8e8492ef9dc,19,56),(0x6838fca47cc836e65a,20,39),(0x452365f3e67fc82977a,20,49),(0x423840d8285e9a60144,21,47),(0x245a5625ee704b84810,22,22),(0x13f3ae1726d6bc2d8ea,22,38),(0x4601e9dc4692edd1446,22,45),(0x2cfbfc9d58ac8b6a010,23,35),(0x83a8b71ec711f14334,24,39),(0x1a274b768697be378f0e,24,47),(0x991fc72eeb1ff283462,24,49),(0xef68f9a6a1025b9c7a,25,45),(0x6ec0c04e45342a1e384,25,47),(0xa94ec36012f379ed4e,25,49),(0x78d9362ee381a313a0,26,51),(0x1f03b5bebdc3c88ea36,26,56),(0x5ea4ab07bd5413818a0,29,49),(0x6530087341b632cdad8,30,55),(0x10a1485c9001fbd7018e,31,54),(0x1a441a1b06edb6f1a90,32,39),(0x13e645348b89ae4aefca,32,51),(0x1e68722910652acfeec,32,55),(0x8b863e05586666f3604,33,48),(0x9b88c1d58a85e27ec8a,33,56),(0x2035cc3cafe4abe150de,34,50),(0x565d87035b275ee5c94,36,38),(0x1f05cb34e68bd05c9b5,38,47),(0x26abe4900a59dffdd65,38,49),(0x271885564f3bd2a02a3,38,54),(0x15ac5c76b64f6462c6,39,45),(0x128770875a77bf876fe,39,50),(0x32c2ad1b206cc93f18d,39,52),(0xfb61ee548d43f0953a,39,53),(0x53b03eb70fd716b297,40,46),(0x6a00d32d83dca0b597,40,47),(0x30a81b4dd6077c86092,40,48),(0xc1c003e87abf4659d0,41,45),(0xdef0eb20f48bd11ec7,41,48),(0x143c8cdeee0dcd8651c,42,46),(0xa2e8ad80b485d54c58,42,47),(0x1a8d449fe826638185,42,48),(0x47c9836a607c05638469,43,44),(0x131af08d4781c5723d48,45,45),(0x38ed7cfbd5e12e1b279d,49,53)]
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
theorem conclusion : AffineWireTree.Solves t2865 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2865

namespace W113Vega13.C00.N2866
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2866
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2866.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xd616632ec14c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x13bb82670eb68,0x112101010001,[.raw 2 0x35dddfd 8 0x137020a04013402]⟩,⟨2,0x1751f5b8dd340,0x1001010201110,[.raw 2 0x1f77f57 25 0x13402373323313c30232f192e01293c2302200c1e081c5515]⟩,⟨2,0xc9fa20aa63cc,0x1002010101110,[.raw 2 0x1ff7757 8 0x134020137020a04]⟩,⟨2,0x17f269b81e59c,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020a04]⟩,⟨2,0x3a401e683678,0x102101010001,[.raw 2 0x37dddfd 8 0x137020134020a04]⟩,⟨2,0x1203f73819814,0x1010210101100,[.raw 2 0x1df775f 8 0x138020137020104]⟩,⟨2,0x1264de4b2a854,0x1000200110100,[.raw 2 0x1fff5df 12 0x13302013401310130020708]⟩,⟨2,0x1f305aaf8d1c,0x110101010201,[.raw 2 0x35dddfd 23 0x5370a330a300a2e0220021d02180216020e0f13013402]⟩,⟨2,0x6319d1ac93a4,0x110121010001,[.raw 2 0x35dddfd 10 0x1350130012f06013402]⟩,⟨2,0x66b1850c061c,0x1001010100112,[.raw 2 0x1f777d7 17 0x23401330131012f012e0200020d013002]⟩,⟨2,0x77e898196c5a,0x1001010210001,[.raw 2 0x1f77dfd 21 0x12f0205340a31052d052c0a230420041f02100f11]⟩,⟨2,0xdbd44da7e78c,0x101201010011,[.raw 2 0x377ddf5 8 0x137020104013802]⟩,⟨2,0x827f6a7e0eec,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x1380137012d0601340130012e06]⟩,⟨2,0x2628d73ac2a8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0xb259fcdeb584,0x1001102111000,[.raw 2 0x1f5f57f 14 0x138013701340130012d0a012e02]⟩,⟨2,0x511db427c3ca,0x1001010110002,[.raw 2 0x1f775ff 14 0x12f02013401310130012e012c0a]⟩,⟨2,0xca854c66d218,0x1001100111002,[.raw 2 0x1f5f57f 14 0x13401310130012f012c0a012e02]⟩,⟨2,0x97fc3dfc2ce0,0x100101211000,[.raw 2 0x37ddd7f 17 0x1360205330a22021b04160215020d0f0d]⟩,⟨2,0x4d795a7b708a,0x110101201110,[.raw 2 0x35ddf57 21 0x5340a31052d052c0a230420041f02100f11012f02]⟩,⟨2,0xb22b362d05b2,0x110101001112,[.raw 2 0x35ddf57 14 0x13401310130012e012c0a012f02]⟩,⟨2,0x1922329da5894,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13202012b020a04]⟩,⟨2,0x4a7d23bb8ff8,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2866.length) := [(0xd4109c27076e0,1,50),(0x9ec21930ad2dc,1,55),(0x19fc58d77e360,3,13),(0x2f18d12a558b4,3,43),(0x25b64c09c1d0,10,39),(0x1487e505cdb398,10,56),(0x9224cb4557040,12,13),(0x1d58b958abcd8,13,14),(0x3b3164a449834,13,44),(0x250062ef1f1a4,13,48),(0x35cbea826abd0,14,35),(0xa142260ff7d64,14,43),(0x58ff8b229f4c4,14,44),(0x43c9a28d3178,14,51),(0x2cc9ec5f20048,15,48),(0x58733a859d248,17,35),(0xcf0476775020,18,45),(0x4a4b16d0ebdd0,18,48),(0x662bafa0e970,19,45),(0x3abb54df27c98,22,47),(0x93ba016098800,24,36),(0x69eed4fe40980,24,49),(0xb5d86f69a638,24,52),(0xa5ab8783034c4,24,54),(0x2b21027a5d110,24,56),(0x14349592b2f3c,25,45),(0x22ec63acffedc,25,47),(0x94ed3b2ab38c,26,45),(0x9d166356df76,26,47),(0x4f7b41ad73924,26,52),(0x1c1b48159ea4,26,55),(0x1005d1e70087e,28,47),(0x2c9f0fe40ff0e,29,47),(0x4df6671b44608,29,49),(0x1f16f965fb45c,29,50),(0x2b62612d6d634,29,54),(0x4f64722642c9c,29,55),(0xd6cb49576250,30,55),(0x50eaebc3eaad4,31,46),(0x3459eda8a1f94,32,47),(0xc09fb9b8626d8,32,49),(0x69a8385afcd60,32,54),(0x4b8b0631d46d0,32,56),(0x6289855473788,34,50),(0x1b85810a6942a0,34,55),(0x1c0ecadfd5bc0c,35,44),(0x13b22ada63f7c,36,50),(0x4ec495cc2373,38,47),(0x3535db08a606,38,51),(0x1ffdfa429ea4,39,46),(0x50c26aa01633,40,47),(0x1ed8c4386722,40,48),(0xc53aaf85aa,42,46),(0x1d730387fa60d4,43,44),(0xe4b51841c3340,43,48),(0x13eb34485a52,43,50),(0xe9792a702d4d0,44,44),(0x127a5cb45c808,44,48),(0x973e6af0b945c,45,49),(0xfc6602eeaa88,45,55),(0x84609e1823546,46,49),(0xcdd4a61b4038,46,51),(0xda530504eb0e6,46,55),(0x72a642cd9988a,47,47),(0x744facd820a14,48,48),(0x2e2113b22b10,48,54),(0x6d55572aa63b2,50,54),(0x3c5174f47e472,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t2866 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2866

namespace W113Vega13.C00.N2867
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2867
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2867.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x19b8f7941eef5db40f6ba7c6296,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020131020704]⟩,⟨2,0xec93c35c7225daf8dae5c864ec,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x15cd2d6cb29e9a403a4ac0549d2,0x1000200110100,[.raw 2 0x1fff5df 12 0x13302013401310130020708]⟩,⟨2,0x150b29338d0bec8158ec5e44580,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x12c0aa37e3c7ee848cca2c09928,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201370131012f020608]⟩,⟨2,0x23c2ce574a853541fab43af1d6,0x110101011002,[.raw 2 0x35ddd7f 17 0x13002023401330131012f012e0200020d]⟩,⟨2,0xe152839be78bfff31166e39a72,0x110101010201,[.raw 2 0x35dddfd 12 0x1330130012e020908013402]⟩,⟨2,0x1663f839b93372fdbbe61ae32f4,0x101101210001,[.raw 2 0x375ddfd 12 0x131012f012b020608013702]⟩,⟨2,0xad70ee9267919af9137b6a34dc,0x110121010001,[.raw 2 0x35dddfd 10 0x1350130012f06013402]⟩,⟨2,0x101558aa90733bc182ad1128158,0x1001010120110,[.raw 2 0x1f777d7 25 0x5370a340533052f0a2e052d052b041d0418020d0f15013002]⟩,⟨2,0x1367c2a2b75017f3d859cc656ca,0x1001010100112,[.raw 2 0x1f777d7 17 0x23401330131012f012e0200020d013002]⟩,⟨2,0x8143626f4a00a077d89f677d04,0x110101000112,[.raw 2 0x35ddfd7 14 0x131012e012c0601340130012f06]⟩,⟨2,0x1724137b635f6bc50e161594a9c,0x110101001112,[.raw 2 0x35ddf57 14 0x13401310130012e012c0a012f02]⟩,⟨2,0xb6aecd75f909b10a735d7f1c18,0x1001010110002,[.raw 2 0x1f775ff 14 0x12f02013401310130012e012c0a]⟩,⟨2,0xc42b1995de01d59cf230f8cb7c,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x12e82910778fa00c4c38267ba10,0x1001100111002,[.raw 2 0x1f5f57f 14 0x13401310130012f012c0a012e02]⟩,⟨2,0x2a228ed5c10eb1248d59349b66,0x1001020101110,[.raw 2 0x1f7f757 10 0x1340201350130012f06]⟩,⟨2,0x324ffe31abb5ce7980ad321840,0x100101211000,[.raw 2 0x37ddd7f 17 0x1360205330a22021b04160215020d0f0d]⟩,⟨2,0x15642ea6a74ec2787872867eaa4,0x101101010021,[.raw 2 0x375ddfd 10 0x1320131012b06013702]⟩,⟨2,0x305f431bea7792ab0471813e924,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020a04]⟩,⟨2,0xaff855181e2da72e653e8f5db0,0x1001011010021,[.raw 2 0x1f75dfd 10 0x1320201370131012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2867.length) := [(0x44af21129eaa83157a38a2a9390,12,32),(0x58d100f4c7a30aaed10ff388dac,12,45),(0x885636e6c89cf128cc5710573b4,12,46),(0x46001c38bb1683c7f20acf86e3c,13,44),(0x44cc8f26504a08050940d1b1290,13,47),(0xffda6c16ebb6398195952963876,13,48),(0xe4ae1cb182e2cc825480a448a0,14,35),(0x5fdd756ad1fcdff9e17172a92c8,14,43),(0x21a1b88d62749a9f31f289afd80,14,46),(0x2b90299ce4a4fe678c5f8657880,14,51),(0x8b02cc5edaad20a38e62091f0,14,55),(0xc2b12c301ab9a64dcfeac3d8f6,15,52),(0x57d18620909758f873efbab63ac,16,50),(0x31543a53bf70672f849802bad94,18,45),(0x32f64ebf8fbf1c9278e582c5178,18,46),(0x3f529979913a73acd773f3d3bf6,18,48),(0x1515aaaa07622bfceafd1f4d292,20,52),(0x46ef923909e8566f366b51cc9c8,22,47),(0xeba325b2929215e65ba9740cb0,22,55),(0xd1448876872b98a20b1291920,24,39),(0x22d8bfb11cba7105d72b0473f0,24,40),(0x38de8522195b32d57ebd4cdaf5c,24,47),(0x15c669a00830c69bd8081b26f918,24,49),(0x14af8b1c98669bd72125282d3d58,24,54),(0x866405b56529b22c5239aa39208,24,55),(0x9b4c1425cd6cbb001122b5775ce,25,47),(0x6115a8eec50fc1d4ad4ed950c4,29,39),(0x5918f398666b6e03e5fd509552c,29,47),(0x6c645094f638c62c8c848a28f8c,29,49),(0x7f74e5079e10d9fee51c23cff98,29,50),(0xcacdcf22fcd27948a1e0ee1acc4,29,54),(0x15c27838ceb355b91bcd3b2f1c08,32,36),(0x36cc9eb4c598073cfbf8045a30,32,39),(0x3937e10301fd20bd0ef4b81270,32,40),(0xb47d9500582807e8f3544f3a6e,32,47),(0xfd1731855a291f1ed43e3b60308,32,49),(0x42dbcc97da6b1372f41cb395b60,32,54),(0x60a1cd23651202043fd2d86b52,33,47),(0x4a5809923b5460a0e954bd5e7c,33,54),(0x4846e2e320f3a2fa3fe6f20f26,38,44),(0x111ab0d2b8ef79b235587ef62bd,38,47),(0x80acb675f69fda89c002794d36,38,51),(0x1682e31fce1c5b473ff413aa0bc,38,52),(0xf02736f3605d82a940d5a9fc26,39,46),(0x5ad1ed89c40280e9f555e6feea,39,55),(0xf5aba5bfed4bf60b558b0f14af,40,48),(0x6e778ed9c4294526bdd1c4aa4,40,55),(0x6e0c8b4cd88edee3c294c133a,41,50),(0x293916349193a635beab88054f6a,43,44),(0x10c735681a6f67cd12132c02af9b,43,48),(0x2944e47330c579d827b604a222f,43,52),(0x1fc0a3eb030b295e14a31c06aa3,44,52),(0xed453f5f4caae08afa290098b90,45,47),(0x42994d69be26dc1f1ee397f046c,45,49),(0x4d7e5afbc21c6fd19a416e840a8,45,50),(0x1a9206d5b223f9f5b7ae99dd57b8,46,49),(0xef2d2b15d37cb9d47443cf5aba4,46,54),(0x1bc25316ec1f01b7363b7c273c7,47,50),(0x16bb2b6c286f88b52ab9048f8dc,47,55),(0x664870f6ca09d62f552bed0c522,48,54),(0xa232380a3d07c19bfd67c82b0de,49,50),(0xba2c5e5d641b8d36827b02fa4f2,50,54),(0x77d324ab07506aab8a34db2d8f2,51,55),(0x708ba878bc03dbd9b68270975a4,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xf40e1e31448b761e7c8efc1a40,![1,-2,3,-4,0,-2,0,4,1,-3,-3,2,-3]),(0x1b842a7eb14e7f409ccf5a72398,![0,1,1,0,1,-2,-1,-1,-1,-1,-2,4,3]),(0x21168f0cd6e5df8e7ab9bfdb0,![24,30,-30,2,-24,2,15,-12,-37,40,16,23,-10]),(0x32181ba7629b1ff9cf2b9eba0,![23,-7,29,-6,-13,-14,-30,33,9,-2,-16,31,-40]),(0xa3f8fb34d8cba0f9ead6b87f68,![3,-3,4,0,-3,3,3,-3,-4,-1,-1,2,0]),(0xa45c4eafd300fc16cd3b522508,![2,-1,-2,0,-2,3,-1,0,0,2,2,-2,-4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 130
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
theorem conclusion : AffineWireTree.Solves t2867 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2867

namespace W113Vega13.C00.N2870
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2870
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2870.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x29e2c5268e236,0x101201010001,[.raw 2 0x377ddfd 21 0x135020534052e052c0a24021d0216041402100f11]⟩,⟨2,0x14ecb7d3e1aaa,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020131020704]⟩,⟨2,0xaf848ebdf2a,0x1000100211100,[.raw 2 0x1fdfd5f 26 0x12c027d33323101af2f192e042a012702ac233c1e321d02ac13]⟩,⟨2,0x3445f8fb8389c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1022348b75e4e,0x100101211000,[.raw 2 0x37ddd7f 27 0x1340131012b06052f052e052c0a22021d021602150214020e0f13]⟩,⟨2,0x13f791867586e,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f020131012e012c020308]⟩,⟨2,0x1dcc0da609f22,0x1001010111002,[.raw 2 0x1f7757f 12 0x12f0203040131012e012c06]⟩,⟨2,0xd0477e612240,0x110101001112,[.raw 2 0x35ddf57 12 0x131012e012c020308012f02]⟩,⟨2,0x5285fc43cf4a,0x1011010200111,[.raw 2 0x1d77fd5 27 0x52f052e052c0a22021d021602150214020e0f1301340131012b06]⟩,⟨2,0xeb3df3899cd0,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020a04]⟩,⟨2,0x22a4f097d33c,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2870.length) := [(0xa965b31dcc5a8,3,13),(0xff05e352f13c,3,14),(0x6b6d86daecdd0,3,33),(0x6dd249b8f914,10,16),(0xde9863564a9bc,10,36),(0x4b390c9543876e,10,49),(0xb806b9739ef20,12,13),(0x12ed2d5cf1f5c,12,45),(0x7c8068b558b4,13,13),(0x37d7cbad90dd4,13,34),(0x683989623261c,13,35),(0x12dd568228c71a,13,44),(0x173bf1d2e1f0c,13,45),(0x4a0847077f65c,13,48),(0x119a53e578778,14,43),(0xe4a2cc6fa4e2,14,44),(0x81e33437f6a6,14,47),(0x1d14de9fde922,14,53),(0x43c0502857b8,15,52),(0x598e29e11f02a,16,43),(0x1266018bc5f44,16,45),(0x5a91003569854,16,46),(0x332264280637e,16,51),(0x25342d7b9d63c,18,45),(0x2a55a773b54e2,18,51),(0x1b9977648a44a,19,51),(0x37e6a3de01a18,20,24),(0x6cca36a86c,20,32),(0x17c24683c66b2,20,43),(0x2fa6bdc9c9010,20,52),(0x2865bc64a3f2,22,38),(0xdf5e6cb95c4,22,39),(0x74750225bf4f8,22,44),(0x961174cee237a,22,47),(0x270bb70041f66,22,51),(0x568aa6f7a1ef8,22,53),(0x37964ecdee04a,23,43),(0xd5c64c011830,24,32),(0x7b214951fc7d8,24,34),(0x3f3b3f0384794,24,35),(0x31ab3b7827a52,24,43),(0x1bbd4c1d7f6e2,24,47),(0x1d84b8ce31e240,24,49),(0xcbda582aa0c34,24,52),(0x1e8a864df8792,26,44),(0xa6a77745838,26,48),(0x108d3353766be,28,52),(0xbb02d4130398,29,29),(0x18567055e95be0,29,34),(0x3ff551067e1e4,29,36),(0x734f93d49fcba,29,49),(0x3a80f2ac17084,29,52),(0xa6db3a90c092,31,43),(0x879d4bc5d1836,32,44),(0x189b56809b584,32,52),(0x4266d345f4a8,33,51),(0x53d12275b8152,34,45),(0x17ecb7c7b44bc2,35,47),(0xacf03982f72d4,35,51),(0x21e51ee74d87,39,43),(0xf7445fcc8549,39,46),(0xa56e71779b5d,40,43),(0x54cb27cf2b9,40,45),(0x1235fa86bfa4,40,46),(0x4a841164ce1a,40,52),(0xe0a635709f4c,41,52),(0x22ded64bc32684,43,44),(0x229314a5fc1b5,43,50),(0x238db5b824ee5,43,52),(0xfe95517d9b0e7,44,44),(0x53b2c84cbf309,45,45),(0x2eb972c8b91fe,45,48),(0xb840bea963e1e,45,49),(0x45c5b38b8ef9,45,51),(0x5d9977583f2c0,46,47),(0x1d7ff99f915033,46,49),(0xc007df3b4b8b5,46,53),(0x9d31f9b11341e,48,51),(0xc299eddde39e,49,51),(0x21de48f98c0815,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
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
theorem conclusion : AffineWireTree.Solves t2870 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2870

namespace W113Vega13.C00.N2871
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2871
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2871.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5cd59ce8176,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012c020908012e02]⟩,⟨2,0x4ae3cb14a688,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c020a35053414330f2f192e052d0a2b02200e1d0818060d2817]⟩,⟨2,0x213bc4d9696,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020131020704]⟩,⟨2,0x3403e84ef7e0,0x1001010111002,[.raw 2 0x1f7757f 12 0x12f0203040131012e012c06]⟩,⟨2,0x7395abdacd8,0x101101211000,[.raw 2 0x375dd7f 20 0x1340131012b02090801350131012f012e012c0a]⟩,⟨2,0x3079d2651b20,0x101101010021,[.raw 2 0x375ddfd 10 0x1320131012b06013502]⟩,⟨2,0x10947fe7a734,0x110101001112,[.raw 2 0x35ddf57 12 0x131012e012c020308012f02]⟩,⟨2,0x77ad521faea,0x1011010200111,[.raw 2 0x1d77fd5 27 0x535052f052c0a22021d021b02160215020e0f1301340131012b06]⟩,⟨2,0x3a2b740ee98,0x110101201110,[.raw 2 0x35ddf57 27 0x5351e31052d192c052b0127322308210220041f081e3717012f02]⟩,⟨2,0x264596d0abb0,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2871.length) := [(0x219d0bb98200e,3,45),(0x18f3791f6730,9,22),(0xe370ce1d584e,9,53),(0x1be9ba5e9434,11,14),(0x4f155a83cc00,11,48),(0x1e121f0e8c980,11,50),(0x268f9d5bec3c,12,13),(0xa5cf6f6c9690,12,14),(0xb06523439cdc,12,45),(0x10f5ff86f236e,12,51),(0xa98999cb134,13,43),(0x264f7ec256c0,13,44),(0x20f1a9b5a7fa,13,45),(0x134b3ed16f36,13,47),(0x8605bd8094f6,13,48),(0x37ba76f804c2,13,49),(0x148fce747292,13,51),(0x7ab67cfd8cae,14,44),(0x95d0b271d04,14,50),(0x5e4fd88cf0ba,15,43),(0x16f20837a594,16,45),(0x2ba5592152d0,16,48),(0x23f93afc4930,16,51),(0x1e5f79a2a994,17,43),(0x2f6251401856,17,44),(0xab8600291d0,18,51),(0x1395ffc76228,19,51),(0x11422f17d87c,22,22),(0x170ff0c392ec,22,24),(0x136a8407b36,22,39),(0x7ca8a5a3c60c,22,44),(0x9b091c02fa56,22,47),(0x3adc3bac48ae,23,52),(0x1f4a3b0663cc,24,24),(0x27ef1883ea98,24,27),(0xbd24c7f6c20,24,32),(0x1f109d173f3c,24,35),(0xc65d16230d2c,24,43),(0x2ed72d5e39a12,24,49),(0xfe7103a20bf2,24,52),(0x3094b039b352,26,47),(0x1ca8bda04cfe,26,48),(0x5bf2dc56fc22,27,52),(0x70758428946,28,52),(0x20ed7c36ba34,29,44),(0xf2de0e461aa6,29,47),(0x28fca628e5724,29,49),(0x10742e809fde8,29,52),(0x218b3109c1d4,30,52),(0xa953e155972,31,43),(0x116f0d34465ca,32,44),(0x2c655c64dcda,32,47),(0xf99e06de1efa,32,49),(0x81a2d95ce9ac,33,43),(0x3a4221294e0e,33,44),(0x80b880ee4d2,35,39),(0x9ca870f2672,35,40),(0x13f103777006a,35,51),(0x1f491eaf2c2,38,43),(0x4678cc67c1a,38,47),(0x4236d40bbc4,38,53),(0xe848c727170,39,46),(0x706ac1aa518,40,43),(0x51a51ccf8dd,40,51),(0xb346683b5a3,40,52),(0x3632cd0d454,40,53),(0x1c3ac3ccfd61,43,44),(0xfc61ebd4b107,43,50),(0xa761c6452435,45,45),(0xd05f74e5fb29,45,47),(0x4018a2f78f41,45,51),(0xb53c96d21404,45,53),(0x35eac04163291,46,49),(0x29a2b52756a6,47,47),(0x1604951e9637,47,51),(0xaf38a2d7ecb0,47,52),(0x5fbbec3463ba,48,50),(0x16160ff8d5f1e,48,51),(0x1a6dce1981f0,49,50),(0xb3ba19033207,49,51),(0x1d1fb68bea2ee,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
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
theorem conclusion : AffineWireTree.Solves t2871 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2871

namespace W113Vega13.C00.N2874
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2874
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2874.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x11ced16ef10b83532fb4,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020131020704]⟩,⟨2,0x318579fab48fb9ae7e86,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x34f7a7a54b8714387b0,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013502]⟩,⟨2,0xae1f27be1ed06fd0b1c,0x1000100211100,[.raw 2 0x1fdfd5f 26 0x12c027d33323101af2f192e042a012702ac233c1e321d02ac13]⟩,⟨2,0x1ce99fd68994a655b6e4,0x1001010111002,[.raw 2 0x1f7757f 14 0x133012f012c060131012e012c06]⟩,⟨2,0xbb5b3c62be69cdfeda2,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f0201330131012e022c08]⟩,⟨2,0x2ae61fc250dbc2c1b5ec,0x111001020011,[.raw 2 0x357dff5 8 0x13502012c020704]⟩,⟨2,0x11d46dcd0bca9a629c92,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13202012b020a04]⟩,⟨2,0xbcadb28790f1c8b704e,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020a04]⟩,⟨2,0x2b3806239bdf136aac,0x1011011020011,[.raw 2 0x1d75ff5 8 0x132020a04012b02]⟩,⟨2,0x30bd2681b9e109c65f36,0x1001000211001,[.raw 2 0x1f7fd7d 32 0x13602642f01962e322d322b012a042701962414201e1e1e1d0a18141401af19]⟩,⟨2,0x119896d50fd26ef8ef42,0x110011000211,[.raw 2 0x35f5ff5 23 0x12e020536053405330531052d0f2c02200618020e1413]⟩,⟨2,0x11ba17c302111f9f7a6c,0x110101001112,[.raw 2 0x35ddf57 12 0x1330131012e022c08012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2874.length) := [(0x11e4f27a3692ffb3bfec,10,32),(0x11b0a9e68a7e0ffd4d04,10,39),(0x14beb790ed605f3161e,10,40),(0x357f5733700aa06ddbd4,13,16),(0x74f4f3b2915cd547e6c6,13,44),(0x6fa68b41ce9f8e2ef89e,13,45),(0x67a641cd142b685a7106,13,46),(0x54ece21d10482c96ee8c,13,48),(0xd0946b3776ff134cce9e,13,54),(0x1457f5de619ef74cf5f8,14,14),(0x1c4b0f343beb0a2fca02,14,44),(0x462375e896a59a1f9084,14,46),(0x1f3d5aad36409b151d0c,14,54),(0x1b912c314ef39ed47ee,15,39),(0x8c350a05791a5453b7fa,15,54),(0x887ae864326e85472b8,16,16),(0x7aa80aa27a5f00227b4,16,32),(0x119709afaf5345b2952c,16,33),(0x65418fe8f291ee154fe,16,43),(0xb74a4cb453eb08793d4,16,45),(0x5089e86e85273e4c5a2e,16,46),(0x269637e308043add05fe,16,48),(0xd8181eb20b5b61155c,17,43),(0xd5b41aea3007c761a88,17,44),(0x61058aacdd51d8886bc,18,46),(0x28139290709222066fb6,18,53),(0x267ecb7a4ac86050136,20,39),(0x8bc8aeaf143b2ee406,20,40),(0x147145ea392b93d0e37a,20,49),(0xab3938f2b0417c27b18,21,29),(0x1da74d74ab5b649f4ff6,21,54),(0x3af647ca5d4b8eb93186,22,45),(0x118ae95b795a6a97c740,22,54),(0x1a336f31a1660c10660,23,24),(0xe6e7a1cf867435a1f98,23,43),(0xd0eaebafed1f819a66e,24,39),(0x2d282e5c894cc846d358,24,43),(0x9986ab343876a5ef8d7e,24,47),(0xa19056089cbf97a67924,24,49),(0x803028cb7223066e880,25,29),(0x4c04575417d1c5a1c4a8,25,47),(0x64dee0eb56074ff9cd6c,26,36),(0xac14533912fa071fe4e,26,45),(0x38a9005bc38503ca7b4e,26,54),(0x1819a3acaacb96ab1664,27,47),(0x207de7f48440fb6ec37e,28,45),(0x46504547733d96cfd84c,29,29),(0x94aaeb72cd83e7eb600,29,32),(0x31284af9ffe65c2b0ad0,29,36),(0x818d1d4e6744fb564,29,42),(0x93759958e8f50c48176a,29,46),(0x632540f0e37d3d6bc9ae,31,50),(0x20a775e0e5653744b42a,31,51),(0x6b3c64cf32ce04b384,31,52),(0x3b6e16a0e55cec0b01a,32,45),(0x3213de4bdc3b95a38f0a,32,48),(0x33d6bd606eb8f16a4c94,33,44),(0x60837dbcfbb6e69e3ede,33,54),(0xe10ed3054ea9263f2a0,35,40),(0x2622b811ed5f03d5c944,36,38),(0x1253df78d82e6a3a7bb06,36,51),(0x21907744eeb86787a74,38,43),(0xebfc24c889800f892c6,39,43),(0x854e1f46926d8a9e69c,39,44),(0x11a0f44b9a2e4f33509f,39,45),(0x215497174d62b6f05b51,39,46),(0xd0b48dc1ec744243c6f,39,51),(0x9d555ce634364c1c623,39,53),(0x2081f651ee1ed089063,40,46),(0x223589fd8aaf32281e,40,51),(0x5cb69a1471a12839e39,41,45),(0x7dd312082ece83edb61,41,51),(0x5b16e6f0821db325921,42,52),(0x1d5398facb2f9cd212877,43,44),(0x7f25c0ade22189a1014e,43,50),(0x3e1b205bad90ec095588,44,53),(0x7abb4caef2a672122063,45,45),(0x836e761489d3ff5d5f69,46,52),(0x19491dec2a7fa92f3f27,47,47)]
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
theorem conclusion : AffineWireTree.Solves t2874 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2874

namespace W113Vega13.C00.N2877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x26ff2eefa56ad519f30,0x210010000111,[.raw 2 0x3df7fd5 26 0x1380232374b304b2d322c4b2b022808271e183c121e0d029315]⟩,⟨2,0x4426b794023b7043238,0x110010000121,[.raw 2 0x35f7fdd 27 0x13802463705332d30462d322c01270a24081f12171c1408105f17]⟩,⟨2,0x1a54cb966f2f01411d4,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x12c02193805330a310a2f01270a230220021e081c0a192315]⟩,⟨2,0x14d1526b7ceaee72d18,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c02233623334131232f01290a240a1f0c185f11]⟩,⟨2,0x25173140c1f987a3e30,0x210010001111,[.raw 2 0x3df7f55 14 0x1380133012c060137012c012506]⟩,⟨2,0x1e4214f53f3c3a78d6e,0x210101011001,[.raw 2 0x3dddd7d 35 0x1300203a93803f43703f42f4b2d02de2c01962b032a25271e1a1e183c103c0e058a19]⟩,⟨2,0x232c4ca3592790351ce,0x110101021001,[.raw 2 0x35ddf7d 25 0x130026e38193601872d012a01260a1d1e1a2c180a0f01a013]⟩,⟨2,0x31e00af560e18789e,0x110101001112,[.raw 2 0x35ddf57 12 0x1330131012e022c08012f02]⟩,⟨2,0x132939d374e148f5626,0x110101020110,[.raw 2 0x35ddfd7 14 0x1360135012c060133012f012c06]⟩,⟨2,0xbd10f72ce67d1b2cb2,0x1001010111002,[.raw 2 0x1f7757f 14 0x133012f012c060131012e012c06]⟩,⟨2,0x39a1e8b727ffdd94dba,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12f0201360133012c06]⟩,⟨2,0x3014996c670689927de,0x1201010100110,[.raw 2 0x1f777d7 35 0x3a93803f43703f42f4b2d02de2c01962b032a25271e1a1e183c103c0e058a19013002]⟩,⟨2,0x32db5e57436a679b55e,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020a04]⟩,⟨2,0x2ccb5b3301ff3623952,0x101001020011,[.raw 2 0x377dff5 10 0x13702012c020a020706]⟩,⟨2,0x2a97e2a426c4f9f1f1c,0x201001010011,[.raw 2 0x3f7ddf5 30 0x1370202de3803a92c4b2b032a14280b2706261e1f1e165a101e0e058a17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2877.length) := [(0x2f6b9f015c47a087bac,13,18),(0x1b0faa25ce0168366c8,13,22),(0x29259ed2a76c83e9d34,13,35),(0x10b091374ff6dfe4c64,13,55),(0x83ab95d54af4d952a4,14,14),(0x79b24ec877eeccca640,14,16),(0x12e8260af152db4accc,14,18),(0x31f4ed40dac0f9f14ca,14,45),(0x59ae6d37ce648438176,14,55),(0x1524f7a0c4d7dd16b9b6,16,44),(0x33aa2af2c31196c4ca0,16,56),(0x2e41d40c9634f790b0,17,39),(0x37bf56d576aaf2185c4,17,45),(0x39922f7fe6615c80c68,17,55),(0x113670247e0c8a4de90,18,29),(0xd0b1145ba223676bb10,18,44),(0x7ce64cb6ff9f6a867ac,18,45),(0x22b4cebfd9fe58c0080,18,53),(0x1c84c0a2e3e32a2da46,19,45),(0x282a56e123b6bb51368,19,55),(0x27a1792fe8c23f25150,20,23),(0x1d23a4affccfb5c42f4,20,25),(0x13e63c01fb172d289e8,20,28),(0x68fd3063c0adafb1ee,20,39),(0x1f8bdd968fcf1b39816,20,47),(0x2b4504b9893c68e37ae,20,51),(0x61bc86610a1817d1fd0,20,55),(0x6ab5762c96974b6a4,21,24),(0x3d2e09421276acadc,21,38),(0x831e30e7f9feb78c30,21,40),(0x253d997f9c40a28550c,21,45),(0x245d9fed576aedc8d02,21,47),(0xc7920cb01cba349c8c0,21,54),(0x42270f6504d5a751a4,22,24),(0xaa6110b863fb3551f8,22,39),(0xe876189a63c9d88dc,22,41),(0xaa515d2b0b2e37e859a,22,47),(0x12c9067b7e1bd017b20,23,29),(0xd60cf40e77e216cde,23,39),(0xe650dcfb49984fdecb0,23,47),(0x4472fa4da14fd857742,23,54),(0x6996c11ef859052ded8,23,56),(0x1c3a9084cb752695b78,24,25),(0x25fff15ce823addd5cc,24,27),(0x1ecb8d096fb9de73644,24,30),(0x64a84d5b01866f559a,24,39),(0x5eee0d0263a8433ea8e,24,47),(0x10aefcac9906cbe3d2c,25,45),(0x53d95f72fc77fe54c5a,26,45),(0x247124a1fd5ffe4abc,27,39),(0x561d1d2bf8dbcfb48e,28,39),(0x6fafbdc62c2c874187e,28,44),(0x11e793598f4993a2830,28,49),(0x4886b9ae81d4ac2b39c,29,49),(0xbf845f638bfd47edcc,31,39),(0xa427d89d30a6377aa8,31,54),(0x386886f6a63126436ea,31,56),(0x212d46b03e00a5be28,32,39),(0x2d23abf2094211db04,32,42),(0xd2d058d0da16b3d16,33,39),(0x48c98f53098ec28ab34,33,49),(0x367adf3c1c285c25d42,33,56),(0x10d09d7c6867438fa8a,35,38),(0x2bb69fe408efc15328f,38,44),(0xda108f18aa4df65358,38,49),(0x2ed387212d7d0b4a,39,52),(0x36fb0ae93b0b04ca1,40,44),(0x39f0bf97a6a1dc3cea,40,45),(0x8b6e123c0d7dfaec4a,40,46),(0x1aaeedede514a291028,40,48),(0x6688b3699fd893fdee,40,56),(0x661e66d82d51f6cf1a,41,49),(0xc4a210c9f1bb27aa3a,41,51),(0x980608223c0e8553cd,42,44),(0x188bdeb5754074314b8,42,45),(0x6d53d6af87849b35a9,42,54),(0x11b2d6ba51a3fe30f5e,42,56)]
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
theorem conclusion : AffineWireTree.Solves t2877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2877

namespace W113Vega13.C00.N2878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x20455,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1b508,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020a04]⟩,⟨2,87208,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f0201330131012e022c08]⟩,⟨2,2098,0x1001010111002,[.raw 2 0x1f7757f 14 0x133012f012c060131012e012c06]⟩,⟨2,40749,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12f0201360133012c06]⟩,⟨2,15373,0x1001020111001,[.raw 2 0x1f7f57d 10 0x133012f012c06013602]⟩,⟨2,22225,0x111011020011,[.raw 2 0x3575ff5 15 0x13601350133012f0204020b012c02]⟩,⟨2,31779,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x1f3d9,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802012e02]⟩,⟨2,59354,0x1001200110001,[.raw 2 0x1f7f5fd 14 0x131012f012c0601360133012c06]⟩,⟨2,0x3791d,0x101001020011,[.raw 2 0x377dff5 10 0x13702012c020a020706]⟩,⟨2,45749,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,51774,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,44055,0x110101021110,[.raw 2 0x35ddf57 12 0x13601350133022c08012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2878.length) := [(4909,0,0),(9839,0,1),(9968,0,2),(9767,0,3),(10018,0,4),(10042,0,5),(9991,0,6),(9827,0,7),(9975,0,8),(9860,0,9),(9858,0,10),(10025,0,11),(9831,0,12),(4918,1,1),(9969,1,2),(9888,1,3),(9999,1,4),(10049,1,5),(9990,1,6),(9866,1,7),(10082,1,8),(9953,1,9),(9867,1,10),(9830,1,11),(9728,1,12),(4948,2,2),(10025,2,3),(9940,2,4),(9913,2,5),(9909,2,6),(9915,2,7),(9909,2,8),(9933,2,9),(9936,2,10),(9917,2,11),(10109,2,12),(4655,3,3),(10087,3,4),(10098,3,5),(10022,3,6),(9666,3,7),(9832,3,8),(9828,3,9),(9811,3,10),(10234,3,11),(9658,3,12),(0x292a47,3,45),(0x9f434,3,47),(4924,4,4),(9867,4,5),(9912,4,6),(10051,4,7),(9958,4,8),(10005,4,9),(9952,4,10),(9773,4,11),(9912,4,12),(4875,5,5),(9874,5,6),(9999,5,7),(9816,5,8),(9883,5,9),(9991,5,10),(10012,5,11),(10192,5,12),(4951,6,6),(9974,6,7),(9886,6,8),(9908,6,9),(9977,6,10),(9942,6,11),(10064,6,12),(0x29e4a,6,34),(4882,7,7),(9827,7,8),(9816,7,9),(9877,7,10),(10210,7,11),(10002,7,12),(4874,8,8),(9818,8,9),(9918,8,10),(10159,8,11),(10178,8,12),(4889,9,9),(9920,9,10),(10185,9,11),(10118,9,12),(4985,10,10),(10071,10,11),(9907,10,12),(0x45683,10,35),(28392,10,39),(53503,10,40),(0x8a686,10,44),(0x14d22c,10,47),(0x166010,10,49),(4798,11,11),(9681,11,12),(4581,12,12),(0x5284d,12,22),(0x2cc71f,12,44),(0x25662,12,45),(0x2361e7,12,48),(0xc0fb3,12,51),(0x21f20e,12,55),(28996,13,22),(0xcb951,13,35),(0x20d6f,16,35),(0x286cf,16,48),(32791,18,45),(0x2661c,18,48),(0x58081,20,35),(0x19224,20,47),(0x3c4af,20,56),(0x21ae4,21,51),(8821,22,38),(15372,22,39),(0x2bf05,22,44),(0x5d054,22,47),(0x25ced,22,51),(0x27f60,22,52),(0x4c47b,22,55),(23280,23,48),(0x85bb9,24,36),(0x481b4,24,48),(0x20f78,24,49),(0x110b28,29,35),(0x3ac3b,29,48),(0xd277b,31,34),(0x1bff1,31,48),(39527,32,44),(0x1e2720,34,44),(0x1b5690,34,56),(37326,35,39),(0x1e58cf,35,44),(2214,36,38),(4242,36,40),(2194,36,47),(0x6dffe,36,51),(0x153c4f,36,55),(70392,38,44),(30821,39,45),(22009,39,46),(26865,40,44),(21982,40,45),(39263,40,47),(0x76035,44,44),(0x93134,44,45),(0x156ec7,44,53),(0x12c3a7,45,47),(0x80d13,45,49),(0x113059,45,55),(62334,46,51),(0xba281,47,47),(77656,47,50),(0x1c1a0,47,51),(0x983c2,48,48),(0x289e3,48,50),(0xc8c75,48,51),(0x118329,49,50),(0xcfa4c,49,53),(0x142da5,49,54),(0x39d2d,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1193,![3,13,-6,2,4,-15,-6,-9,-19,-16,-1,23,40]),(40188,![1,-3,4,-2,-1,-1,-3,3,0,-2,3,1,0]),(898,![36,24,13,4,1,-11,-40,-22,7,10,-22,7,-21]),(638,![12,3,-4,40,-13,-12,-5,20,7,11,11,-19,14])]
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
theorem conclusion : AffineWireTree.Solves t2878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2878

namespace W113Vega13.C00.N2881
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2881.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x1f134b9af0fab7f73a62,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x12c02193905330a310a2f01270a230220021e081c0a192315]⟩,⟨2,0x1289164622d211a8ee2e,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02053905330220021d02190218020d0a0f]⟩,⟨2,0x4e86777079b39351c26e,0x210010000111,[.raw 2 0x3df7fd5 25 0x13902193819321931192d192c322b032802270a11320c6415]⟩,⟨2,0x306ace91a4110d210a26,0x120010000111,[.raw 2 0x37f7fd5 12 0x1390201370130012d020908]⟩,⟨2,0x23337b8a6aa7bf39e6de,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02053923370a3319310a30052f0f2d14230c1902160215040e2d19]⟩,⟨2,0x12ab64ca3692eff953e4,0x110101001112,[.raw 2 0x35ddf57 12 0x1330131012e022c08012f02]⟩,⟨2,0x6174dbcc4a574047210,0x101101210001,[.raw 2 0x375ddfd 20 0x131012f012b020608013901370133012d012c0a]⟩,⟨2,0x7ab10f15689dd1b0e1e,0x120101011001,[.raw 2 0x37ddd7d 12 0x1300201390137012d020908]⟩,⟨2,0x11bbc38525af58ea23d6,0x110101021001,[.raw 2 0x35ddf7d 25 0x130026e39193601872d012a01260a1d1e1a2c180a0f01a013]⟩,⟨2,0x607317164784cc2c8a,0x1001010120110,[.raw 2 0x1f777d7 25 0x6e39193601872d012a01260a1d1e1a2c180a0f01a013013002]⟩,⟨2,0x26857d64a52a5eac105a,0x1021010100110,[.raw 2 0x1f777d7 12 0x1390137012d020908013002]⟩,⟨2,0x1b26fe4cba0a8068480,0x111011200011,[.raw 2 0x3575ff5 25 0x193905330a310a2f01270a230220021e081c0a192315012c02]⟩,⟨2,0xca859768ea560f77448,0x110101020110,[.raw 2 0x35ddfd7 14 0x1360135012c060133012f012c06]⟩,⟨2,0x31d39c2683632fff9244,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12f0201360133012c06]⟩,⟨2,0x16ec002da5e809443d2,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f0201330131012e022c08]⟩,⟨2,0x45f0c3d0a9b0e8b54a6,0x1010010200110,[.raw 2 0x1df7fd7 25 0x1390137012d06053805310a2b0a23021c021b041702121411]⟩,⟨2,0x10a3dc03dfa322a6efee,0x1010010201110,[.raw 2 0x1df7f57 20 0x13901370133012d012c0a0131012f012b020608]⟩,⟨2,0x1a2a1f39537ed706e8e8,0x210101011001,[.raw 2 0x3dddd7d 25 0x130020f390538053205310f2f052d0a2c0a2b0127020e0f15]⟩,⟨2,0x1dc9ac97893cf13b9e2a,0x1010010101120,[.raw 2 0x1df775f 18 0x13901370133012d012c0a01320131012b06]⟩,⟨2,0xe51931ee97ebd812086,0x110001020011,[.raw 2 0x35fdff5 26 0x1390130012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x22f65f07ecb2ad910e2,0x120001010011,[.raw 2 0x37fddf5 12 0x1390130012d060137020904]⟩,⟨2,0xadcb8d7b5eb1d1e597a,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201370135013206]⟩,⟨2,0x813d39050f0cb37cdf0,0x101201010011,[.raw 2 0x377ddf5 10 0x1320131012b06013702]⟩,⟨2,0x2cda1cb10209fac2cf42,0x121001010011,[.raw 2 0x377ddf5 6 0x13502013702]⟩,⟨2,0x16c3c321803eb198f2fe,0x110100121100,[.raw 2 0x35df75f 10 0x1370135012b06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2881.length) := [(0x16a1929671de53f347e0,13,18),(0x1d82e8f929577d2e3f58,13,44),(0xe907669aa43bd7d885e8,13,56),(0x6808e27fccb64d0f2618,14,16),(0xa4e9834f510402e4a30,14,18),(0x5bf5eb179ce38d8372c0,15,57),(0x2a2885e5c2eba500a0c,16,22),(0xb9684d292727de2b9376,16,44),(0x28f73a5574262b7ad170,16,56),(0x1ab5381dac1dff73f444,17,17),(0xc5772988ac6487773e4,17,18),(0x6fdb53f5aaabef822c80,17,43),(0xd8ecc34e1d0e2cd72b0,17,44),(0x18e3d4320f03ef6409b0,17,56),(0x12be64115961b8f49598,18,29),(0x34866addea2a392a38c4,18,44),(0x3a36094dc703235845b2,19,44),(0x4d25a4b93cce638058f6,19,56),(0x9e3ffb58815c110eca88,20,51),(0xbc4b3ef9be48fcadcf6,21,39),(0x28e817b6c934f0368c56,21,47),(0x5bf3ca6170f6b71160e4,21,50),(0x404850d98f35296872e,22,39),(0x1adfc301402610c31268,23,29),(0x79ef4cc3fcf53cf90f12,23,47),(0x24c852d0ff65017ae588,23,57),(0x10c93387775c74a5e560,24,25),(0x2dd8005b4bd012887a4,24,28),(0x3ad11955cea057a0a2e,24,39),(0x5e2a7c3e7c89d6455f40,24,47),(0xb8ccf9e692096cfd4e4,25,25),(0x240d3cddcb034feb0a64,26,45),(0x61cffa4522ef73a012b0,27,54),(0x4d9cef0af88eb01bf0,28,39),(0xf8a5f2e0c104a555b08,29,31),(0x651e4f5ca34fd894cb68,29,49),(0x13164f164894529f848c,29,56),(0xcd821793b3141c25af7e,30,55),(0x6cd8ff6c3565657f870,31,39),(0x48e56fc5215979dc43ec,31,54),(0x18d5a8e6e01483f2d22,32,39),(0x198b86f39bf0893aae96,33,48),(0x1f698b783345f2dfc94,33,56),(0x4551182f1b249b2a98ac,33,57),(0x2f322735ad1570ea36c,35,38),(0xe439f742b8dae75b7dd,38,44),(0xbd00a43f96f88ee4493,38,45),(0xe5d3f5d7552c87b9bf,38,48),(0x1795066b2e02e5202e91,38,49),(0x79d49ba87fa54c86f7f,39,43),(0x21ec356b8b6a1bc2080c,39,44),(0x30a2502449d928ab3b4,39,49),(0x8b88190e4cccd595f7c,39,52),(0x7d44b183200da8943f0,39,56),(0x152bff8487fdc3f5fd9e,40,46),(0x288ac3cf8d0fc0bca9f,40,47),(0x61955b1199f5b43f23f,40,48),(0x7adb2dd1e08dc7473c,40,50),(0xf908b2e5f7804884fb6,40,55),(0x23078242bdaba9a3a3c,41,45),(0x761f81a82497441d893,41,50),(0x191baffc36f6aecb8e52,42,45),(0x602378362749b87ef9e,42,50),(0x49fcdb6be2203354f06,42,54),(0xd708ae522cf76999aca,42,57)]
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
theorem conclusion : AffineWireTree.Solves t2881 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2881

namespace W113Vega13.C00.N2882
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2882
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2882.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,66881,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02143705330f310530052f052e0a2d0a2306190216020e1917]⟩,⟨2,0x25609,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,33594,0x111011020011,[.raw 2 0x3575ff5 15 0x13601350133012f0204020b012c02]⟩,⟨2,80672,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f0201330131012e022c08]⟩,⟨2,11292,0x1001010210001,[.raw 2 0x1f77dfd 18 0x12f02013701330131012e012d012c012b0e]⟩,⟨2,15023,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12f0201360133012c06]⟩,⟨2,59647,0x110101021110,[.raw 2 0x35ddf57 12 0x13601350133022c08012f02]⟩,⟨2,23830,0x110101001112,[.raw 2 0x35ddf57 12 0x1330131012e022c08012f02]⟩,⟨2,37682,0x1001020111001,[.raw 2 0x1f7f57d 10 0x133012f012c06013602]⟩,⟨2,15866,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,12340,0x1001200110001,[.raw 2 0x1f7f5fd 14 0x131012f012c0601360133012c06]⟩,⟨2,0x1fbcf,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012e02]⟩,⟨2,11089,0x1011011020011,[.raw 2 0x1d75ff5 10 0x1370135013206012b02]⟩,⟨2,79873,0x101201010011,[.raw 2 0x377ddf5 10 0x1320131012b06013702]⟩,⟨2,0x1b487,0x121001010011,[.raw 2 0x377ddf5 6 0x13502013702]⟩,⟨2,48539,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,24985,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,26544,0x1020110101100,[.raw 2 0x1fd775f 6 0x13702013502]⟩,⟨2,57299,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201370135013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2882.length) := [(13221,0,0),(26319,0,1),(26485,0,2),(26362,0,3),(26349,0,4),(26349,0,5),(26138,0,6),(26536,0,7),(26400,0,8),(26312,0,9),(26221,0,10),(26534,0,11),(26208,0,12),(13252,1,1),(26240,1,2),(26347,1,3),(26348,1,4),(26358,1,5),(26649,1,6),(26161,1,7),(26251,1,8),(26479,1,9),(26596,1,10),(26107,1,11),(26581,1,12),(13334,2,2),(26241,2,3),(26362,2,4),(26240,2,5),(25887,2,6),(26717,2,7),(26509,2,8),(26153,2,9),(25948,2,10),(26905,2,11),(25855,2,12),(13200,3,3),(26463,3,4),(26375,3,5),(26494,3,6),(26196,3,7),(26328,3,8),(26370,3,9),(26497,3,10),(26188,3,11),(0x1ce300,3,12),(0x161367,3,45),(0x2322e8,3,47),(0x196ef7,3,48),(98921,3,51),(13166,4,4),(26463,4,5),(26314,4,6),(26335,4,7),(26353,4,8),(26405,4,9),(26384,4,10),(26267,4,11),(26471,4,12),(13201,5,5),(26478,5,6),(26221,5,7),(26313,5,8),(26394,5,9),(26430,5,10),(26181,5,11),(26504,5,12),(13590,6,6),(25722,6,7),(26152,6,8),(26685,6,9),(27103,6,10),(25540,6,11),(27143,6,12),(13467,7,7),(26554,7,8),(26106,7,9),(25789,7,10),(27128,7,11),(25662,7,12),(13238,8,8),(26244,8,9),(26163,8,10),(26692,8,11),(26080,8,12),(13242,9,9),(26599,9,10),(26034,9,11),(26640,9,12),(0x563f4,9,36),(0x18f3d0,9,56),(13518,10,10),(25603,10,11),(27023,10,12),(13728,11,11),(25442,11,12),(0x1fc0d1,11,44),(13566,12,12),(0xa58fe,13,35),(0x1fbd4,13,48),(0x18f89,13,56),(0x1e071,14,56),(37855,15,56),(0x6f752,16,35),(69214,16,48),(0x1e776,18,53),(0x19485,18,56),(0x2a11f,20,49),(11910,22,39),(0x21f8d,22,47),(0x1a9bc,22,56),(0x3df3a,24,35),(83310,24,36),(0x2af98,24,48),(0x8f684,24,49),(5647,26,56),(0x1235a2,29,35),(0x4e975,29,47),(0x1c195,29,48),(0x77b01,29,49),(0x8e2eb,31,34),(52899,32,44),(69916,33,56),(0x16ce4e,34,44),(0x1b9d9e,34,57),(78524,35,39),(0x3bbe3,35,44),(0x10f49c,35,47),(0x4065d,35,52),(0x790ce,36,43),(0xe2fa3,36,48),(0x195924,36,51),(0xa8076,36,57),(1120,38,44),(39924,39,44),(1641,39,45),(11158,39,46),(34994,40,44),(11404,40,45),(37297,40,48),(3935,43,43),(0x641c9,43,44),(0x14fc27,44,44),(0x1772e9,44,53),(0xbf7ba,45,47),(0x2f677,45,49),(0x5cf8d,45,51),(0xe199d,45,57),(0x1346f1,46,49),(0x49db4,46,52),(0x12f82a,47,47),(14382,48,48),(82980,48,56),(0x75cdc,49,50),(0xbd683,49,53),(0xbd912,49,54),(0xd5f69,51,55),(0x711c3,52,56),(0x65730,53,56),(0x71bc6,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(85729,![0,1,0,0,1,-2,-1,-1,-2,-2,1,3,4]),(343,![8,-11,20,-7,-1,-6,-34,29,11,-13,-31,40,-35])]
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
theorem conclusion : AffineWireTree.Solves t2882 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2882

namespace W113Vega13.C00.N2884
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2884
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2884.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1f307b78f7196b5af7940,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x5d43f4807b30f89ac938,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x1103cc95fda3568fbb212,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b022838233314310f30142d0a2414230e19081606150212140c4619]⟩,⟨2,0x101d8544cce9b51dec82,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c02233623334131232f01290a240a1f0c185f11]⟩,⟨2,0x106d1c2a70b5354c2381a,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020539053605350533052f0220021d02190218020d0f15]⟩,⟨2,0x15a7e3690a229e63760f0,0x120010001111,[.raw 2 0x37f7f55 12 0x1390201380130012d020908]⟩,⟨2,0x5e96102ccaf63132abb4,0x110010001112,[.raw 2 0x35f7f57 12 0x139020131012f012c020608]⟩,⟨2,0xb9c531d3087e14c07aba,0x110101021001,[.raw 2 0x35ddf7d 27 0x130020a39053805360534052f052e142d052b021a0618020d1417]⟩,⟨2,0xe3a3655c4aa86d4ae30,0x1010010201110,[.raw 2 0x1df7f57 16 0x1390137012d060131012f012b020608]⟩,⟨2,0x1309d0e021a6b465c8b4,0x101101211001,[.raw 2 0x375dd7d 20 0x1330131012f012c012b02060c01390138012d06]⟩,⟨2,0x391cc34f82d872855c74,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f0201330131012e022c08]⟩,⟨2,0x41fca2daf882517de3ca,0x1001010111002,[.raw 2 0x1f7757f 14 0x133012f012c060131012e012c06]⟩,⟨2,0x1c6d07ec45d440b1caf3e,0x110101001112,[.raw 2 0x35ddf57 12 0x1330131012e022c08012f02]⟩,⟨2,0x96fabdac117f2c073c20,0x1001010120110,[.raw 2 0x1f777d7 27 0xa39053805360534052f052e142d052b021a0618020d1417013002]⟩,⟨2,0x6e53c364b35cb70031e6,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12f0201360133012c06]⟩,⟨2,0xa470ce54ac7b80848162,0x1001100111002,[.raw 2 0x1f5f57f 12 0x1330131012f022c08012e02]⟩,⟨2,0x1197da865b65ab484f3b6,0x1010010200110,[.raw 2 0x1df7fd7 20 0x1390138012d0601330131012f012c012b02060c]⟩,⟨2,0x1bd28beaddfa4dc163ea8,0x121001010011,[.raw 2 0x377ddf5 6 0x13502013702]⟩,⟨2,0x6114b21d4cee590b5e70,0x1020110101100,[.raw 2 0x1fd775f 6 0x13702013502]⟩,⟨2,0x3bcb83a3d846c3c0e9b8,0x1001011020011,[.raw 2 0x1f75ff5 10 0x1320201370135012b06]⟩,⟨2,0x226ac3012f456a8ef9c8,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201370135013206]⟩,⟨2,0x7fd90559804ef65dd92e,0x1011211000011,[.raw 2 0x1d75ff5 10 0x1370132013106012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2884.length) := [(0x6a0d13a3c26b71727da6,3,38),(0xc63da8ea4429924a5910,6,39),(0x682568d63c7eedf1de4c4,12,14),(0x36093cd5ddd17175e0f8,13,18),(0x183dc57e4c4d93f7368f8,13,35),(0x326908c1f022979330e6e,13,45),(0x21083f7aa19e6c94d1494,14,18),(0x2161832b58ac391049140,14,36),(0x5766044433b618babfeb0,14,45),(0xbb4ba96bde1cc36e0548a,14,57),(0x4942c14a672f64be76a24,15,44),(0x36573ea61ddf8045b18c,15,57),(0x376efd64a418155d58458,16,57),(0x2c56aaac142dd01955532,17,43),(0x43b57ad81bb9582e92322,18,43),(0x2b1e5d157dd6e1b1ea26,18,45),(0x237992865da041e4b61b4,19,45),(0x33c06faea6667b00ebdd0,20,51),(0x35ed64233ac7d21437080,21,36),(0x250d2187a2b779c04454,21,39),(0x632e74cc6525ec5d6e8a,21,45),(0x14578ca23b8d47d459ea0,21,56),(0xd428dbda47f49c45defe,22,45),(0x330bd3a829b1fb9e37868,22,56),(0x4c9d877f7011682ce3f4,23,24),(0x3fddc05ac215ee4277a4,23,29),(0x9fbdfb0642c120aa6fe4,23,47),(0xf23d36783b4e1def34f6,23,51),(0x8af61046178c68d9d7f6,23,54),(0xcb27b16b5863adb5ae0,24,28),(0xa4c9ae3369b0342894a8,24,30),(0x278840452e6adebdc946,24,39),(0x16860e550ceed753a82d4,24,49),(0x2b48a57e6bf98cb8bd348,24,51),(0x5ff5bb3a8dc30f9c082ee,25,47),(0x30f5cf04047a60ea234b0,25,49),(0x140ba65227e844a71d5ec,25,50),(0x38784f02c798f8f6adc12,25,56),(0x36703a75b105b7af0eb40,26,45),(0x6539ab9a96c7a475645de,27,49),(0x159268ef7747161fa32ac,29,45),(0x151114f27e2748ad258a,30,49),(0x1fc772408ff810661f35e,30,56),(0x1027094d478b2f8ccc2,31,39),(0x3061244d1ee222800a45a,31,49),(0x26752c5bd9f537ea85b64,31,56),(0x6a50683951163f3a8c770,32,36),(0x427dfb602250e20c9a68c,32,49),(0x2c4859e73491157099862,33,45),(0x12d95510bac293a4c178,33,49),(0x322fced33477e61aea640,33,57),(0x4be2bf52cb964222de58,35,39),(0x69ab9d0be0a71ee44bb6,35,40),(0x18d87117e2d28d844e8e,38,43),(0x55dfe5a28fba8dccd586,38,44),(0x20e6fb06fc28de5d417b,38,47),(0x6f4f12937fafd8e0a0a3,38,49),(0x1af18987abd8a2859b6,39,39),(0xa78a39ea26fd82fae9fe,39,44),(0x67ff8e28a9f846e2a371,39,46),(0x950a95fb5704807fee42,40,45),(0x504ff54934d680b1e935,40,47),(0x102f4030e7aab56c80476,40,48),(0x1239ce3bad0b185e452b,40,51),(0x758ea777b47bdb6f8aef,40,57),(0x9736e495380f0f29bdd,42,47),(0x3200da79d20f1b5c7d03,42,50),(0x748016b16697bbb562bac,43,44),(0x52d59cbd85a3a28033148,44,57),(0x4575cc8d02b478f97b0a,48,48)]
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
theorem conclusion : AffineWireTree.Solves t2884 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2884

namespace W113Vega13.C00.N2885
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2885.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,25605,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2dfc8,0x1000100121100,[.raw 2 0x1fdf75f 15 0x12c02013601350133012f0204020b]⟩,⟨2,40051,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b022838233314310f30142d0a2414230e19081606150212140c4619]⟩,⟨2,0x1bf5e,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f0201330131012e022c08]⟩,⟨2,48211,0x1001010111002,[.raw 2 0x1f7757f 14 0x133012f012c060131012e012c06]⟩,⟨2,32866,0x1000120110100,[.raw 2 0x1fdf5df 10 0x1380132012b06013302]⟩,⟨2,14489,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12f0201360133012c06]⟩,⟨2,18709,0x110101000112,[.raw 2 0x35ddfd7 14 0x131012e012c060133012f012c06]⟩,⟨2,54213,0x110101001112,[.raw 2 0x35ddf57 12 0x1330131012e022c08012f02]⟩,⟨2,2601,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,13340,0x111011020011,[.raw 2 0x3575ff5 15 0x13601350133012f0204020b012c02]⟩,⟨2,15202,0x110101021110,[.raw 2 0x35ddf57 12 0x13601350133022c08012f02]⟩,⟨2,61460,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x139020133012e012c06]⟩,⟨2,35517,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1390133012c06012e02]⟩,⟨2,11534,0x1011011200011,[.raw 2 0x1d75ff5 29 0x2838233314310f30142d0a2414230e19081606150212140c4619012b02]⟩,⟨2,88020,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0201390133012c06]⟩,⟨2,86008,0x1020110101100,[.raw 2 0x1fd775f 6 0x13702013502]⟩,⟨2,72808,0x101201010011,[.raw 2 0x377ddf5 10 0x1320131012b06013702]⟩,⟨2,68839,0x121001010011,[.raw 2 0x377ddf5 6 0x13502013702]⟩,⟨2,7643,0x1011011020011,[.raw 2 0x1d75ff5 10 0x1370135013206012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2885.length) := [(3041,0,0),(4103,0,1),(4731,0,2),(4757,0,3),(5850,0,4),(4702,0,5),(3889,0,6),(4799,0,7),(5139,0,8),(4809,0,9),(4564,0,10),(5889,0,11),(3704,0,12),(0x1ee4a,0,45),(3296,1,1),(5278,1,2),(4928,1,3),(4265,1,4),(4825,1,5),(5611,1,6),(3592,1,7),(4595,1,8),(6076,1,9),(4797,1,10),(3986,1,11),(5705,1,12),(2152,2,2),(4990,2,3),(5757,2,4),(4660,2,5),(5867,2,6),(3776,2,7),(4241,2,8),(5173,2,9),(4881,2,10),(4456,2,11),(5551,2,12),(2465,3,3),(4781,3,4),(4933,3,5),(4844,3,6),(4974,3,7),(4825,3,8),(4923,3,9),(4861,3,10),(4862,3,11),(4937,3,12),(2364,4,4),(4663,4,5),(3224,4,6),(5651,4,7),(5090,4,8),(4528,4,9),(4820,4,10),(5733,4,11),(4082,4,12),(2661,5,5),(4820,5,6),(5197,5,7),(5014,5,8),(5167,5,9),(4630,5,10),(4686,5,11),(4767,5,12),(2568,6,6),(5501,6,7),(5038,6,8),(4569,6,9),(5428,6,10),(4354,6,11),(5628,6,12),(3013,7,7),(4418,7,8),(3829,7,9),(5091,7,10),(4920,7,11),(5029,7,12),(0xb9191,7,44),(2868,8,8),(5086,8,9),(4730,8,10),(5061,8,11),(4160,8,12),(3241,9,9),(4185,9,10),(4510,9,11),(4780,9,12),(2682,10,10),(4809,10,11),(5146,10,12),(2761,11,11),(4361,11,12),(0x5d891,11,44),(3040,12,12),(0x1cecc3,12,35),(0x362c4,12,44),(0x23493,12,47),(0x67c4d,13,35),(0x3e07e,13,51),(0x48102,15,44),(0x145285,16,35),(12892,16,48),(78729,16,51),(0x94e4c,17,44),(0x1fb49,18,34),(0x191c6,18,45),(0x56b98,18,51),(0x1a47d,18,53),(20640,19,51),(40202,20,51),(315,22,39),(0x26436,22,51),(0x15b6ae,24,35),(0x36181,24,36),(84919,24,44),(0xc2796,24,49),(99796,24,51),(69763,26,51),(11326,29,48),(0x2c637,29,49),(0x3e58b,29,51),(0x232d5,31,34),(0x32aea,31,43),(0x4b248,32,49),(1390,33,49),(0x13f571,34,48),(0x563e1,34,51),(0x231b31,34,57),(0xa3bd3,35,45),(0x178fe7,35,47),(0x57de0,35,50),(97399,36,48),(0xf44aa,36,52),(13137,38,44),(27694,39,46),(2474,39,55),(2912,39,56),(13904,40,48),(0x840ea,43,45),(0x3c921,43,49),(0x67d5a,43,52),(260,44,54),(0x19165a,45,47),(0x8e14f,45,48),(0xb39b6,45,49),(0x60637,45,52),(0x16fbc9,46,49),(0x2fea3,47,47),(58172,47,48),(20776,47,50),(0x456ad,48,48),(7860,48,56),(0x9f692,49,50),(0x8989b,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(37086,![1,1,1,0,1,-2,-1,-1,-3,-1,-1,4,4]),(413,![13,40,22,0,1,-2,-24,-38,-3,38,-9,-14,-14]),(1650,![16,-3,32,0,-32,-3,-40,31,8,-11,11,0,0]),(447,![22,16,36,0,26,-37,-18,-36,-40,5,-1,25,27]),(332,![6,15,-10,-1,0,8,-4,-36,25,40,-23,7,-18]),(1022,![40,-38,-10,-1,26,-1,-34,15,11,-14,-4,27,-34]),(507,![15,-12,-40,1,33,0,25,-15,-9,0,3,-18,17]),(35,![1,-1,5,-9,-8,-31,24,-31,40,-32,33,11,-10])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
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
theorem conclusion : AffineWireTree.Solves t2885 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2885

namespace W113Vega13.C00.N2886
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2886
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2886.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1aa3bcd93a691c25d4,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b0228350533233105300a2f232e282d01280a190c16460a4117]⟩,⟨2,0x7aabf8c0e596478ac,0x1000200111100,[.raw 2 0x1fff55f 23 0x12c020196357d33192f192e04290127461d281b01fa11]⟩,⟨2,0x3b56adcf0a1334a8e0,0x1000100211100,[.raw 2 0x1fdfd5f 26 0x12c027d33323101af2f192e042a012702ac233c1e321d02ac13]⟩,⟨2,0x7f4101ee2d2328766e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x4a10375536e5221c46,0x1001010100112,[.raw 2 0x1f777d7 12 0x13501340132022308013002]⟩,⟨2,0x1fd5dfedef22529490,0x1001210100110,[.raw 2 0x1f777d7 12 0x1350134012d020708013002]⟩,⟨2,0x82f3687a453d81b4b2,0x110101011002,[.raw 2 0x35ddd7f 12 0x13002013501340132022308]⟩,⟨2,0xf59393b6094cc2076,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12f020535053405310a2d0a230420041f02100a030f13]⟩,⟨2,0x2f516cc2f35c8c0d12,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f020131012e012c020308]⟩,⟨2,0x3114cd3c84a248143e,0x1001010111002,[.raw 2 0x1f7757f 12 0x12f0203040131012e012c06]⟩,⟨2,0x191cf0507903d6dbae,0x110201011001,[.raw 2 0x35fdd7d 12 0x1300201350134012d020708]⟩,⟨2,0x2a1e751955e8f0f5d2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x2e0a272a9d31d9e390,0x1010210101100,[.raw 2 0x1df775f 12 0x135020a0401320131012b06]⟩,⟨2,0x1c6fa44d74d8a2b938,0x111011200011,[.raw 2 0x3575ff5 26 0x7d33323101af2f192e042a012702ac233c1e321d02ac13012c02]⟩,⟨2,0x1100b9734be5ed842e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013502]⟩,⟨2,0x2baa37e0eadf181758,0x101201010011,[.raw 2 0x377ddf5 12 0x1320131012b060135020a04]⟩,⟨2,0x158465859915496d5c,0x1000100110102,[.raw 2 0x1fdf5df 12 0x131012f012e022c08013302]⟩,⟨2,0x2742c117d992f8ab88,0x110012000111,[.raw 2 0x35f7fd5 12 0x12e0201350130012d020908]⟩,⟨2,0x70124b96110982828,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x23e7cbc77e844bc9b0,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013501320131020a08]⟩,⟨2,0x26d902a3ecff4c3c50,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020a04]⟩,⟨2,0x6dca7c9ad8da0b6b6,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2886.length) := [(0x240066c430150a0a58,10,39),(0x63f3b15815d7e7d52,10,40),(0x11601915a843a7ead4,13,13),(0x1dcb46e719701435ec,13,18),(0xe6b18b892b1dc35686,13,43),(0x5187292b11d57d04100,13,44),(0x34670d63b565012cc7c,13,51),(0x1bdff64c078c9faa76e,13,53),(0x72091079be55f08498,14,14),(0x46f3e7ccedb02356d0,14,16),(0xd9f83d0cc33209644,14,22),(0xc3aab8baaac4738010,14,35),(0x70ec540c32ddd804fa,15,44),(0x681da84eb8c73be2a8,15,48),(0x25009da54141729fc6,15,51),(0x34b253f67d8558e080,16,24),(0x23a78ca0b0a1139fd0,17,22),(0x4429e8b79b061ec60c,17,35),(0xe1b75ccaba48d1fc9a,17,43),(0x360d3d00fa2f73948e,17,45),(0xfd1ee15ada47c48c2,17,52),(0x15a51fdf1dd08132c,18,22),(0xb49646328d6e5e2076,19,45),(0x5bfda1a0dff9ec9b3e,20,45),(0x146f1a2f68f164987f2,20,51),(0x8f91500f42f8f9320e,21,45),(0x11d068acf0a11510290,21,47),(0xa5e9fd11eeb6c74ea,21,52),(0x14d1bd2340de52e6f68,22,35),(0x1d1f9e66867f4bab9a4,22,53),(0x51966868a859c97c84,24,30),(0xbe83404674a272aef4,24,34),(0x346727a98b74aa6e2,24,39),(0x2d82c21daebd099d08,24,45),(0x312a6205c5d04a2c440,24,49),(0x4265ab1083eab678e32,24,53),(0xc15d1e13b377e8067c,25,47),(0x94b70495e40d7f1e1c,26,35),(0x17459396cc1039bf102,26,43),(0xc0e4ce6990935e2124,26,45),(0x81e9383b134de0d33e,26,47),(0x5c86afc07897975a88,27,29),(0x30b6081c1137710040,27,52),(0xaa9b9e539052e324d8,28,29),(0x6f3280e06518c0f2b8,29,32),(0x107750c55f32c67c84e,29,45),(0xcd7648ba4ce8065d98,32,44),(0x140458978a93bee8fdc,32,49),(0x570af124c6279146522,32,53),(0x2e939a8afa1788a8a8,33,43),(0x62b7ec97e68951631e,33,45),(0x1bd1218a01575741e90,33,51),(0x4cf76d6e4134631e2a,35,38),(0x121a6e9e1a8547dff,38,43),(0x24741cdd2a560f027b,38,45),(0x14a7f86ffaab9d6a77,38,47),(0xcb78e4eff2f37e577,38,48),(0x17441bcdba241e88a2,39,46),(0x9a63a9536be179936,40,47),(0x1accbac76e9f7888ae,40,51),(0x3cb98d41b623ab1ae,41,47),(0x10cb6ae8c382311022,41,51),(0xfd0e0e7f8ba3a807b,42,45),(0x522f7c388ab90770ab,42,46),(0x1eb18b63cc6b4ae8e,42,47),(0x16934ec4802fac28dd9,43,44),(0x15ac9a539b485ba5ebc,43,48),(0x51a39dd0d95fe96974,47,47),(0x15edd0bfceb3ff6acf5,48,48)]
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
theorem conclusion : AffineWireTree.Solves t2886 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2886

namespace W113Vega13.C00.N2890
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2890
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2890.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x84c48b52f88c8,0x1001010111200,[.raw 2 0x1f7757f 12 0x1350203040131012e012c06]⟩,⟨2,0x6cf6c4974eff6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xcf5d13321756c,0x1000100121100,[.raw 2 0x1fdf75f 14 0x12c020135013301310130012e0a]⟩,⟨2,0x1e0fd35e80598a,0x1000200110100,[.raw 2 0x1fff5df 10 0x1340201310207020306]⟩,⟨2,0xf7fbe082a986,0x110101000112,[.raw 2 0x35ddfd7 12 0x131012e012c06012f020304]⟩,⟨2,0x21574000c2724e,0x110101001112,[.raw 2 0x35ddf57 12 0x131012e012c020308012f02]⟩,⟨2,0x79d61e7273d62,0x1001100111002,[.raw 2 0x1f5f57f 12 0x131012f012c020308012e02]⟩,⟨2,0x140ccdd9528c2c,0x1001010111002,[.raw 2 0x1f7757f 12 0x12f0203040131012e012c06]⟩,⟨2,0x2da6e06991500,0x1001010121100,[.raw 2 0x1f7775f 16 0x1350203040134013301310130012e0a]⟩,⟨2,0x9156cd3477da0,0x1001010120110,[.raw 2 0x1f777d7 27 0xa350a340f330a2e052d052b021d021b021a0214020e1917013002]⟩,⟨2,0xa358b8426b502,0x110100201100,[.raw 2 0x35dff5f 22 0x13202012a01290128012701261421141a461901af11]⟩,⟨2,0x70647703e25c8,0x110101201110,[.raw 2 0x35ddf57 24 0x5532552d012a01271e210e1f1e1e0a160a1201a013012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2890.length) := [(0x25ca22921103c4,3,13),(0xfc355846740204,3,15),(0x890f1458fc814,3,16),(0x2f46c419a68c74,3,52),(0x7ee769db7bf858,12,33),(0xe50acd27917ad2,12,45),(0x13102c5960f5952,12,46),(0x43c15657f3476c,12,53),(0x1ca11108d61b0,13,14),(0x388523e332d3f8,13,45),(0x27647d2d1b421c,13,48),(0x45bf7b411d9266,13,50),(0x3ee28e682d380,13,51),(0x3ba90eba08e6f4,14,14),(0x1fbd67d7f2481c,14,44),(0x9293207319f00,14,47),(0x53e054395a2334,14,50),(0x9e666733c86398,14,51),(0x9a1644cdecfeb0,14,52),(0x62678e777218,15,48),(0x334bb5c28e2f78,15,50),(0x3ffc2dcca66e,16,45),(0xb4155f6f542b6,16,48),(0x32cbbd66f4e29c,17,50),(0x35cf620f865e4,17,51),(0x32cbbd66f4e29c,20,50),(0x35cf620f865e4,22,51),(0x115485cf15fe4,24,24),(0x54c9c522dd896,24,39),(0x53bac3dd5e24a,24,49),(0x7ff85b994cdc,24,50),(0x30c556d9d2ca4,25,39),(0x28f766d0cb9be6,25,47),(0x463740eca6827c,26,50),(0x3441333f51d438,26,51),(0x52bd8f11b16b50,27,49),(0x1e124e03baa0d2,28,51),(0x6de791c1e57e2,29,48),(0x17cf3a3216b00e,29,51),(0xfa435bf869f4,30,39),(0x3d10b6d90126a,30,49),(0xb6e0cacfd4da0,31,31),(0x15c9158db73ce,31,39),(0x66f8843282526,31,49),(0x3d90b87a76c9dc,32,36),(0x1a9ddb80be0e6,32,39),(0x6addbe7c2279c2,32,49),(0x1fa3dc17dc171e,32,51),(0xc50a64059c66,33,50),(0x187af0b75c0482,33,52),(0x273e67df468938,35,47),(0x21398f8709bbe8e,36,53),(0x6517bd394ef20,38,47),(0x38d412e22f3e9,38,49),(0x570d8d2beac28,38,50),(0x5ab38c388bccc,39,46),(0x2294a63ec5e40,39,47),(0x3f8f134bc09fe,39,48),(0x66bf8e57fa251,40,45),(0x37527466fde03,40,47),(0x69cf14b8ff5db,40,48),(0xa8ebec7108d2f5,44,44),(0x845fd390dc5355,44,48),(0xa04e294a303d30,44,50),(0xaa56f3e468ec21,45,51),(0xad6612aa4b5660,45,52),(0x2d2e678ce2fa2d,46,49),(0x86b9c5039d206b,47,47),(0x6b7f45bc50349d,51,53)]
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
theorem conclusion : AffineWireTree.Solves t2890 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2890

namespace W113Vega13.C00.N2891
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2891
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2891.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xee21e4eef44012c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x3964cd1c179467a6,0x1000200110100,[.raw 2 0x1fff5df 10 0x1340201310207020306]⟩,⟨2,0x2f5198e45b46808,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013102]⟩,⟨2,0x11365630f9508558,0x110011000112,[.raw 2 0x35f5fd7 12 0x12e020131012f012c020308]⟩,⟨2,0x24f110ba8f686fda,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x16cd1fe9231277fc,0x1001010110102,[.raw 2 0x1f775df 8 0x12f020204013502]⟩,⟨2,0x1c7ee651f647da64,0x1001210110100,[.raw 2 0x1f775df 26 0x3c23401af3301af2f04290b2601b41b281a6e1805d511013502]⟩,⟨2,0x15ea326a7b337bac,0x110101001112,[.raw 2 0x35ddf57 8 0x135020204012f02]⟩,⟨2,0xa53562d89765484,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12f0219353732232d052b01271221161e041a0a15041304117317]⟩,⟨2,0x1d46a208af43626,0x1001100111002,[.raw 2 0x1f5f57f 12 0x131012f012c020308012e02]⟩,⟨2,0x16b5418ace0f02ba,0x1001010111002,[.raw 2 0x1f7757f 17 0x12f020304013501340131012e0202020b]⟩,⟨2,0x9580aaf2ed2e5e4,0x110101021001,[.raw 2 0x35ddf7d 12 0x1300201340133012e020908]⟩,⟨2,0xab92cf5033795d6,0x110101200110,[.raw 2 0x35ddfd7 25 0x23343c320a31232e3c2d022a0a21181e0a1d7813012f020304]⟩,⟨2,0x15b2f9f836519ab4,0x110101201110,[.raw 2 0x35ddf57 27 0x19353732232d052b01271221161e041a0a15041304117317012f02]⟩,⟨2,0x60a160e83b84694,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013202]⟩,⟨2,0xc01cca2287c18b2,0x110100201100,[.raw 2 0x35dff5f 22 0x13202012a01290128012701261421141a461901af11]⟩,⟨2,0x2103b53a43b1f92,0x1000010111102,[.raw 2 0x1ff755f 12 0x12f012e012c020308013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2891.length) := [(0x143de95e4a5f612e0,3,13),(0x9f9566c576a4b910,3,16),(0x1da0a540b6a18218,9,39),(0xbc8414a1b1cc792,10,39),(0x240feb53fbf38e0,10,40),(0x5a1753420d2f4cfc,13,14),(0xd71385d2bfcb6d0,13,22),(0x8f7624e919298510,13,35),(0xdabd103c05d94ace,13,44),(0x5908c4f05b6f915a,13,45),(0x70a9decead7f81c0,13,48),(0x4806e441daae4170,13,50),(0x1118e61bf948704a,13,51),(0x13a6313f6b806fac,14,14),(0x4ca2e4635d411664,14,43),(0xd9bf6f84dda6f8ea,14,44),(0x66fb157bb6925816,14,46),(0x35f4f029e9333d48,14,50),(0x859ae31ee424148e,14,52),(0xc7b778fd3b816b0,15,45),(0x3e52a3e272692ed4,15,50),(0x41c7c033fcc3a362,16,45),(0x33434ffc5349d4ee,16,50),(0x4c93945be6f461fc,17,45),(0x5f886f2a73028588,17,50),(0x2135a5a154d5aa42,17,51),(0x35eda5e436312f84,18,51),(0x218bbce177ab14a0,20,45),(0x194e398999981cd2,20,46),(0x348097b003b9382c,20,50),(0xfe16ef81846987e,21,47),(0x33b00fa3dfa478b2,22,51),(0x1d82ef8bd6a980c,22,53),(0x1d222b5b1ac0669e,23,47),(0x2b4c9abcd65023b4,24,30),(0xd2a5ca09176fbe0,24,32),(0x8de867925c68dda,24,39),(0x8c9a53897bd9da0,24,40),(0x10de7bf499873432,24,50),(0xe8d87dd3f8db4d2,25,47),(0x236709a17ad94694,26,45),(0x7779144158d712ae,26,47),(0xca544de166c066d8,26,50),(0x4a1a64c74f7aca08,26,52),(0x5204dd2629de8cc,27,50),(0x3a6be601c2a0cba2,28,47),(0x3a824efe44839854,29,29),(0xaa0a119e2e8c76,29,38),(0x3edda74fbe9b4c6,29,39),(0x4632346d2dfe82a,29,40),(0x11b99df0d5b1308a,29,43),(0x187bee8c3775750,32,39),(0x1feea1094a0a4fee,32,47),(0xaa316421c74accc4,32,52),(0x1e6d4a708b32c168e,32,53),(0x571c32eac0be1756,33,50),(0x72c637dc5995f4ce,33,51),(0x119e6a01447941c7,38,45),(0x126ecd747be94b37,38,47),(0x38b85fcf789d682,38,48),(0x1d9d5bd2a8e9d3c9,38,50),(0x2960e56c2410a941,39,46),(0x4090f3f99aa553d,40,46),(0xa84105e77254fd,40,50),(0x873d94dcece4d6d,41,45),(0x10fadca63941060f,42,46),(0x55f0bd76d2ac934,42,47),(0x2c500ada163af959,43,52),(0x121e710a562afc630,44,44),(0x62ce44f6ff27e5c2,44,52),(0x8945bb5d03846eb3,45,45),(0x40b21b0e3ce8bda1,45,51),(0x16dd0a8eac45f5f4f,46,53)]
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
theorem conclusion : AffineWireTree.Solves t2891 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2891

namespace W113Vega13.C00.N2892
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2892
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2892.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x399f932826d38cc,0x1001010111002,[.raw 2 0x1f7757f 12 0x12f0203040131012e012c06]⟩,⟨2,0x83ce2749c7f2d0,0x1001100111002,[.raw 2 0x1f5f57f 12 0x131012f012c020308012e02]⟩,⟨2,0x18a6f22b8aabb48,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c0205340533052f0a2e0220041d0218020d0f11]⟩,⟨2,0x4f6b744f0bb1224,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x4d06bdc67cb84c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1444f91e62fede0,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020131020704]⟩,⟨2,0x556bd79352b410,0x1001010210001,[.raw 2 0x1f77dfd 24 0x12f025532552d012a01271e210e1f1e1e0a160a1201a013]⟩,⟨2,0x26c60333819f82e,0x110101001112,[.raw 2 0x35ddf57 12 0x131012e012c020308012f02]⟩,⟨2,0xf42624a7da339a,0x110101201110,[.raw 2 0x35ddf57 24 0x5532552d012a01271e210e1f1e1e0a160a1201a013012f02]⟩,⟨2,0xc210f12c0f265c,0x110100201100,[.raw 2 0x35dff5f 22 0x13202012a01290128012701261421141a461901af11]⟩,⟨2,0x99378344ebbce0,0x110101200110,[.raw 2 0x35ddfd7 25 0x23321e2e232d192c012a0a240a1e0a1d021b3c13012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2892.length) := [(0xb7b14157943468,3,38),(0x65051f6bdfa8d98,12,14),(0x32d332f4f5e8760,12,26),(0x4fe1f1a3c1c7c58,12,32),(0xe77288c585cc2a8,12,33),(0x47e4ebb89b0a30,13,13),(0x9c62a3e12f8d0f0,13,35),(0x1bc6e43f7d789578,13,44),(0x56fab18b2afb488,13,45),(0x6ccf77f64300bd4,13,48),(0x778edaec8d74210,13,50),(0x2dd3fb725aabcec,13,51),(0x46612074e5a0360,14,14),(0x12125543456aac,14,46),(0x647670571bf7554,14,51),(0xc34727bfd48568,15,48),(0x209429616278d88,15,50),(0xcba37c65ab1e94,15,52),(0x81ed433e0283ed0,16,52),(0xa09bdabb2effb8,17,44),(0x8536e5e9994f4b4,17,50),(0x1643ed7541b6d0c,17,51),(0x28022745d175a40,18,45),(0x4aa5e6ab3df106c,18,50),(0x5fc5dbba98d288,19,45),(0x2dfe85017b02cc8,20,45),(0x77944d95fa62a54,20,50),(0xa09bdabb2effb8,22,44),(0x58487efedcddacc,22,50),(0x1643ed7541b6d0c,22,51),(0x3bae01d8de38d38,23,24),(0x24eb7769c57e994,23,52),(0xd5ac2b993b1ce08,24,36),(0x6de0f15710bcec,24,39),(0x157e629e90200efc,24,49),(0x99481da7e1a250c,24,50),(0x5b63762b7ad1a44,25,47),(0xd5691c69bca41b0,26,44),(0x2e80f161abecab0,26,50),(0x7573810ab3a472c,26,51),(0x2014f1859f5238,29,39),(0x4927da39353e648,29,45),(0xf400589c4c302c4,29,49),(0x4a0e2d493380,29,51),(0x113f78ee5ec469c,31,52),(0x1b6353b7c4d36028,32,36),(0x110d4292d255fb84,32,44),(0xaadbf308b6f4068,32,49),(0x6a38f1d1ac0455c,32,51),(0x3b5cb8dd4325028,33,50),(0x44b27240c71d7c4,33,52),(0x1bf2e0f9960fa,38,44),(0x421a64ff80f49d,38,47),(0x1dee6406dcd286,38,48),(0xcfa3b125a9fd36,38,50),(0x2fe5af954f6c4e,38,51),(0x10587f0b881b0e8,39,45),(0x220ff73b6983272,39,46),(0x2eb2dcd158aa5,39,47),(0x2110aa079b773a,39,48),(0xf189633f403da8,40,45),(0x14636d408d6752,40,46),(0x77b92b24ad127f,40,47),(0x16d9f1e14e1b2ca,40,52),(0x19b9f3e3c14f3d,41,47),(0x98eed71aaaf0c0,41,52),(0x5f3302db2b7bdd,42,47),(0x462ad4f6f5a7daa,45,45),(0x7bbf3931077ea02,45,51),(0x395de5c4d5b53486,46,49),(0x636e3e47e1b1dd,47,47)]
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
theorem conclusion : AffineWireTree.Solves t2892 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2892

namespace W113Vega13.C00.N2895
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2895
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2895.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3d674,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201350134013106]⟩,⟨2,0x398b1,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350131012e06]⟩,⟨2,69881,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f020131012e012c020308]⟩,⟨2,82599,0x110101000112,[.raw 2 0x35ddfd7 12 0x131012e012c06012f020304]⟩,⟨2,0x2c8df,0x110101001112,[.raw 2 0x35ddf57 12 0x131012e012c020308012f02]⟩,⟨2,78157,0x110101020011,[.raw 2 0x35ddff5 10 0x1340131012c06013502]⟩,⟨2,9605,0x111011020011,[.raw 2 0x3575ff5 10 0x1350134013106012c02]⟩,⟨2,62461,0x111011000211,[.raw 2 0x3575ff5 10 0x1350131012e06012c02]⟩,⟨2,15573,0x110110201100,[.raw 2 0x35d7f5f 10 0x132020704012d020004]⟩,⟨2,12025,0x110110201110,[.raw 2 0x35d7f57 16 0x13202070201060133012f012d020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2895.length) := [(11439,0,0),(22988,0,1),(22654,0,2),(23155,0,3),(23003,0,4),(23430,0,5),(23310,0,6),(23387,0,7),(23166,0,8),(23185,0,9),(23405,0,10),(23025,0,11),(22977,0,12),(11525,1,1),(22920,1,2),(23077,1,3),(23386,1,4),(23116,1,5),(23329,1,6),(23355,1,7),(23339,1,8),(22871,1,9),(23189,1,10),(22936,1,11),(22925,1,12),(0x267d73,1,50),(11390,2,2),(23160,2,3),(23686,2,4),(23012,2,5),(23533,2,6),(23593,2,7),(23853,2,8),(22463,2,9),(23133,2,10),(22604,2,11),(22699,2,12),(11597,3,3),(23084,3,4),(23084,3,5),(23117,3,6),(23128,3,7),(23173,3,8),(23091,3,9),(23141,3,10),(23177,3,11),(23068,3,12),(0x189576,3,13),(0x4396f,3,14),(0x10c805,3,15),(46966,3,16),(0x3aee6,3,17),(0x3a17e,3,26),(0xecd19,3,33),(0x1a3fbe,3,52),(0x3eb82a,3,53),(10967,4,4),(23445,4,5),(23288,4,6),(23413,4,7),(23248,4,8),(23782,4,9),(22593,4,10),(22668,4,11),(22983,4,12),(11490,5,5),(22888,5,6),(22781,5,7),(22786,5,8),(23073,5,9),(23329,5,10),(23535,5,11),(23357,5,12),(11383,6,6),(22666,6,7),(22796,6,8),(23147,6,9),(23116,6,10),(23546,6,11),(23590,6,12),(11286,7,7),(22656,7,8),(23082,7,9),(23102,7,10),(23579,7,11),(23636,7,12),(11467,8,8),(23057,8,9),(22884,8,10),(23384,8,11),(23580,8,12),(11419,9,9),(23590,9,10),(23402,9,11),(23114,9,12),(11589,10,10),(23293,10,11),(23046,10,12),(0x2e64c,10,16),(11446,11,11),(22613,11,12),(39856,11,20),(11299,12,12),(0x1acb0,12,14),(0x7d962,12,45),(0x391064,12,46),(0x11e444,12,53),(0x53307,13,45),(36723,13,50),(26809,14,22),(0x9a20d,14,50),(0x20c5f,15,45),(30845,16,22),(0x6e7c0,16,45),(0xb43e1,16,46),(58813,16,50),(0x2f82d,16,51),(0x2ee52,17,50),(0x472db,19,45),(194,20,39),(0x23d2c,20,43),(0x34e76,20,49),(5753,22,39),(13669,22,45),(15474,24,39),(19871,24,47),(0x89095,24,49),(0x13312f,24,50),(5656,28,39),(89686,28,45),(0x8faba,29,36),(5458,29,39),(75964,29,44),(0x408ab,29,45),(0x4c600,29,47),(0x29163,29,49),(4553,31,39),(0x164e8f,31,49),(0x50df7,32,49),(0x19373,33,45),(0xa929a,33,50),(0x106ce2,36,46),(0x29d029,36,48),(0x4cb1dc,36,50),(0x20e6b,36,51),(0x363a79,36,52),(0x749388,36,53),(15956,38,47),(13096,38,49),(24756,39,47),(17430,39,48),(7648,39,50),(11332,39,52),(16225,41,45),(10204,42,45),(0x2f8eb,43,47),(0x381da,43,48),(0x731c2,43,50),(0x60b8b,44,48),(0x397a0,44,50),(0x25ec3,45,51),(0x6a877,47,47),(0x1a4ca2,47,52),(0x4d728,47,53),(0x9d0fe,48,49),(0xa6db0,49,51),(0x15bc9d,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(53284,![2,1,3,0,2,-2,-3,-4,-3,0,0,3,4]),(90,![19,15,34,0,15,-21,-34,-40,-33,0,-2,34,38]),(23299,![3,3,0,0,-1,2,-1,-1,-1,-4,2,-4,0]),(1578,![7,9,23,0,-40,9,0,2,-5,27,-18,-7,-2]),(2560,![24,-12,-40,0,-14,20,-3,-4,-26,25,30,26,-6])]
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
theorem conclusion : AffineWireTree.Solves t2895 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2895

namespace W113Vega13.C00.N2896
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2896.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x106df5ea51c038b704,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020131020704]⟩,⟨2,0x157eda57982f0b83c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x3918896bdca7e87fe,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013102]⟩,⟨2,0xd32c5072f2c8f009a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x8a16a1c6982cb3402,0x111011020011,[.raw 2 0x3575ff5 8 0x134020904012c02]⟩,⟨2,0xc80626592a76d6986,0x110101000112,[.raw 2 0x35ddfd7 27 0xf3505330532052e052d0a2c0221041b021a020e1915012f020304]⟩,⟨2,0xf9616855646f8a9fc,0x110101001112,[.raw 2 0x35ddf57 27 0x535053305320531052d052c0221041f021a020e14031417012f02]⟩,⟨2,0xaf4d400a61ba5a646,0x1001010110102,[.raw 2 0x1f775df 29 0xa330532192f0a2e052d052c0220021d061a0618040e1e170135020304]⟩,⟨2,0x157cf3ca2ac9a5e4c2,0x1001210110100,[.raw 2 0x1f775df 21 0x533052f052e052d021d061802100a0f0135020304]⟩,⟨2,0x1e08082aa8b76c828,0x1001010111102,[.raw 2 0x1f7755f 19 0x5330a2f0220041a0218020e14030f0f013502]⟩,⟨2,0xf26d0f9fca2d09c52,0x110100201100,[.raw 2 0x35dff5f 22 0x13202012a01290128012701261421141a461901af11]⟩,⟨2,0x549431d27cdf878ea,0x110011020011,[.raw 2 0x35f5ff5 8 0x13402012c020904]⟩,⟨2,0x466ad0dee229d8204,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x3183ba2ba3f62d656,0x1001100110002,[.raw 2 0x1f5f5ff 12 0x131012f012c06012e020304]⟩,⟨2,0xf3d2262e375eb008,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013202]⟩,⟨2,0xbb85a5a68ff61ec44,0x110101200110,[.raw 2 0x35ddfd7 25 0x1e3505321e2e1e2d192b012a0a2002180a143713012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2896.length) := [(0x9e9a1166a4e69d0670,3,15),(0x29d195bbd62343b70,3,16),(0x5615ecbcd0c7870480,3,33),(0x26b41717e62c44086,9,39),(0x1fb24d777b5a1ec83e,9,53),(0x18659c546ff1960a8,10,38),(0x4158c1f60302c7fa4,10,39),(0x22bef5bbf87861fb30,13,13),(0x45ce8e4e48f4ae3b10,13,35),(0x5c379dc4c7331b3ff0,13,44),(0x30566ccf31c939176,13,48),(0x2a19328266cc37e5ee,13,50),(0xdd2e85a84df45e5e8,14,14),(0x51a119ad9a98dafb0,14,16),(0x5f4ae1c257d3fa7c,14,26),(0x2c6c318eae1494af46,14,43),(0x82a5cd490ceb401348,14,44),(0x1efbad86a03acbfba0,14,46),(0x2ad677aaa10c97a7cc,15,45),(0x6268d90b738195ad2c,15,50),(0x30cb38a8dfe32c150,16,22),(0x1bb6e11830e323e80,16,35),(0x3b582351e609f35528,16,46),(0x23c54c91eb97740df2,16,51),(0x8eea6dda2747e7f06,17,45),(0x4a6e46b8cbd5eb0ce0,17,50),(0x3a05f4a004dab11d0,18,51),(0x1bddc9d6a8a4974cf8,19,45),(0x425a6da9b3ae492f8,20,24),(0x25b83d2ceec5ce329e,20,46),(0x1e02152a1dc1565d9a,20,50),(0x24cc70b44b1915cbfe,21,47),(0x1ad521b2c3d202030,22,39),(0xa5453abbf9c718e78,22,46),(0x198c508fe7cfebd6e6,22,52),(0xd63f59fee5847e8a0,24,30),(0x49f4664ee0931f3a8,24,38),(0x46242c5666f7ee85e,24,39),(0x610d3d35fd564a9766,24,47),(0x18f2ce4003cdee7862,24,50),(0xb9adf5f3c7054351c,24,52),(0x712b12da1d520a9512,24,53),(0x8d110a9fbe8f496d8,26,35),(0x3a05f4a004dab11d0,26,43),(0x772e206bfe591765e,26,44),(0x32522ff452846f3a90,26,45),(0x63c056c405ae4c6e2,26,47),(0x39dafbacefe6f7fc86,26,50),(0x2678f50372076511e6,27,47),(0xccdf6d187fb7f3bec,29,29),(0x25b2f40d09d329506,29,39),(0x2c29b9e41dda962e,29,40),(0xe6c44f101017c6458,29,50),(0x32f2275603522ac6da,29,53),(0x1178a327abc21534e4,31,51),(0x152406fcb23d20d718,32,47),(0xd1e4e3b1edb5553378,32,53),(0x183853a0a061c3d7dc,33,45),(0x1a719b6475087053c4,33,50),(0x1f2cbe214e1491d47,38,45),(0x1381bd925ad3a45c,38,47),(0x1a4a6b5d560f5dcfe,38,50),(0x7570e03750607624c,39,45),(0xb59b2b0c9cc58351e,39,46),(0x23ebe892603c387f8,39,51),(0x4f13f2abf8da8b3a1,40,45),(0x22cc37438ea585726,40,48),(0x46f43054b7157823,40,51),(0x3a3bd38ed5ebeb1a1,42,46),(0x7ef110851e57a9424d,43,44),(0xe0f5d9ddd112c83648,44,44),(0x3e5f03a00982d42cf5,45,45),(0x114797d5ff9b23ac93e,46,53),(0x636030270c070a4d16,47,47)]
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
theorem conclusion : AffineWireTree.Solves t2896 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2896

namespace W113Vega13.C00.N2898
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2898
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2898.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x300baa2bc7a5f3cf4b2bd5a,0x1001010111002,[.raw 2 0x1f7757f 12 0x12f0203040131012e012c06]⟩,⟨2,0x24e233a741e0102bc5713e0,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020131020704]⟩,⟨2,0x8b7fb79651beada90f32ca6,0x110100201100,[.raw 2 0x35dff5f 22 0x13202012a01290128012701261421141a461901af11]⟩,⟨2,0x72c133deda6be91ff067446,0x110101010002,[.raw 2 0x35dddff 14 0x135020134012f012e020302010a]⟩,⟨2,0xc8e68889b3e3906e0282c0,0x1001010101112,[.raw 2 0x1f77757 14 0x134012f012e020302010a013502]⟩,⟨2,0x6a3a723faf679fc777362c4,0x1001210101110,[.raw 2 0x1f77757 10 0x1340207020106013502]⟩,⟨2,0x5e995a87fcd2e8842f98062,0x1001100111200,[.raw 2 0x1f5f57f 19 0xa34052c0220021d021a0218020d0f0f012e02]⟩,⟨2,0x19ecc44b7b07344242b48ca,0x110101000112,[.raw 2 0x35ddfd7 12 0x131012e012c06012f020304]⟩,⟨2,0x6b80699464f806137a3251a,0x110101001112,[.raw 2 0x35ddf57 12 0x131012e012c020308012f02]⟩,⟨2,0x4a869c6de032845584ae336,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x1350134012d020708012e020304]⟩,⟨2,0xe28b158ee77eef8ea879c2,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340130012d020708012e02]⟩,⟨2,0xb2573f48fd842a3aa592b8,0x110101201110,[.raw 2 0x35ddf57 24 0x5532552d012a01271e210e1f1e1e0a160a1201a013012f02]⟩,⟨2,0x593e513df82a478d663b036,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013102]⟩,⟨2,0x79072a239d63d7de4dfb576,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013202]⟩,⟨2,0x7d4c634f43d8d467878238,0x110101200110,[.raw 2 0x35ddfd7 25 0x23321e2e232d192c012a0a240a1e0a1d021b3c13012f020304]⟩,⟨2,0x196a55922df95c64fe19826,0x110011000211,[.raw 2 0x35f5ff5 19 0x12e020a34052c0220021d021a0218020d0f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2898.length) := [(0x45bfa52ef2fd94ae3c30fe96,1,51),(0x144a2643e890fc8e274e3088,3,13),(0x514d2f0795c391fd6d8889f4,3,15),(0x131f2a964b1d70135667d970,3,18),(0x139194983cfe2d039b1503f0,3,19),(0x908c5e6a8879e8fab6121b0,3,26),(0x60664534506b4f9783143f00,4,52),(0x4b83613e64ace702d47304cc,10,11),(0xe22268233e498db6c6573b36,10,52),(0xc82ed548994524f4528a20,11,22),(0x351b1bbba3e771b7ee96eb44,11,24),(0x1ddd58ee27f0056a6e18b6f8,11,29),(0xafe4a1530255448ebcbbe4c,13,22),(0x27717a8a37ad1c5dab254f20,13,35),(0x149126161c01c8eaf961f600,13,45),(0x857861f218ec23034ef4c2e,13,46),(0x1b8ae53854a5da7c4b74d168,13,50),(0x874eaa46fa8e457c1b46aa0,13,52),(0x81482386b28f1436726eb50,14,43),(0xdd011cfd773771597ab40e,14,44),(0xde8167052d80408300d500,14,45),(0xb492566f73622384b3ab49c,16,24),(0x1c636acaf36210ece0520a42,16,46),(0x13c420c2a49a0ad61d0f8ab4,19,45),(0xb4b3d3c79511e247539844,22,52),(0x3f018c6449419841b79f432,23,45),(0x35412ee573a514564a5a2834,24,36),(0x1e3d7cd67a9147adf740de,24,39),(0x17e99d1d380c328727e765cc,24,45),(0x1cb810b51ee1e7a7d4888fac,24,49),(0x4f0d08ffeb2f20005b9c19e,24,50),(0xf915a5df0dcf3d20bee90ce,25,45),(0x2a5c01ee8c5e892637e3632,26,45),(0x37b150b2ceeeea31092bce,29,39),(0x16ee412f0ca81cde34469ff2,29,45),(0x194eab096443aa6c4d4f786,29,48),(0x1adb85cc74b9f737fffe8daa,29,53),(0xbfc4ced5bbd0dfa2a12912e,31,45),(0xf31146cf3040bbaff445cb8,32,36),(0x2b3d6233e8903570c3e1a2f4,34,52),(0x1016eb0c5193377d1b481e30,35,43),(0x34a1f439d5298a881e87ccc2,35,44),(0x170786ec04ebcd22cbf3f54c,36,45),(0x70a03d968594a471eed37abc,36,46),(0x359b3a8a088064bb34d5ee28,36,48),(0xd52d17db35ee6f93b531b,38,47),(0x10e96e68636fd03700a56e0,38,50),(0x14b440f3d8cecff49db3688,39,47),(0x1b36d100d329fc517a4b67e,39,50),(0x12624c4808d8f973cb4cb69,40,47),(0x28e2d5312857422fd93d2bec,43,47),(0x183d71709aca7e7403c44f22,43,48),(0x7419fe305c9cd9562ef1b8f,43,50),(0x2040a3ddba3ab1c82a20f0fa,43,51),(0x29dce72f431d5ac7ae4e4992,43,52),(0x23dc9115ace539807c6ee73,44,45),(0x33b19735e8342cea5d68d51,44,48),(0x385a1cb5a8de4f5da6be273,44,50),(0x280fb298b217ed3f7c8ff2a,44,51),(0x13011a613585c13189d9ef6,44,52),(0xd8f6fbedc71d38747c84eeb,45,47),(0x2576ff3a4ae073034ef61349,45,52),(0x863dd953f0a931fd3d8c3adc,46,49),(0xf1da72dc27324e5a0f8ddab,46,52),(0x31f9b1dad6922b9c080e787e,47,47),(0x1a80b699f5150d4573a4e7e9,48,48),(0x105efd05f711076f094fe9e,48,53),(0x22209e8e36b1847d00dfc89e,50,50),(0x2ed39bdafd3b246d566b783c,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8647f9538ee45cd6c969fb0,![1,-1,-2,0,-2,1,2,0,1,2,0,-2,-4]),(0x26bb1ce9f85daaf9b54cc,![8,-33,-2,0,15,14,7,3,4,-40,1,-36,15]),(0xf404c174cb624d109c4b8,![36,24,23,0,-10,-19,13,40,-36,-1,-21,-18,15]),(0x5ea08b6fc03e3abbcbae0,![17,-20,-13,0,2,7,33,-4,17,-17,-10,-40,-34]),(0xad4da6d231cbec42e6690,![6,40,-9,0,6,-30,26,-16,3,18,-8,8,-10]),(0x15470ddb576482d616cf88,![20,14,4,0,2,5,8,35,-40,11,-25,-28,21])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 117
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
theorem conclusion : AffineWireTree.Solves t2898 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2898

namespace W113Vega13.C00.N2900
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2900
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2900.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xdcf1114025fa420,0x110100201100,[.raw 2 0x35dff5f 22 0x13202012a01290128012701261421141a461901af11]⟩,⟨2,0x9eca7b29945a098,0x1000200110100,[.raw 2 0x1fff5df 12 0x13602013501310130020708]⟩,⟨2,0xda2f4b4756cff82,0x110101001112,[.raw 2 0x35ddf57 14 0x13501310130012e012c0a012f02]⟩,⟨2,0x19afe6e96f7b4238,0x1001010102110,[.raw 2 0x1f777d7 6 0x13502013002]⟩,⟨2,0x29958ede0ccb140,0x110101012001,[.raw 2 0x35dddfd 6 0x13002013502]⟩,⟨2,0x423433616c02a76,0x110101201110,[.raw 2 0x35ddf57 24 0x5532552d012a01271e210e1f1e1e0a160a1201a013012f02]⟩,⟨2,0x94e8476d3f98e16,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340130012d020708012e02]⟩,⟨2,0x969f0ecd25d96da,0x1001100111200,[.raw 2 0x1f5f57f 19 0xa34052c0220021d021a0218020d0f0f012e02]⟩,⟨2,0x43e46a0586ed598,0x1000210110100,[.raw 2 0x1ff75df 12 0x13602070401350131013006]⟩,⟨2,0xb1be76d0ff54668,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013202]⟩,⟨2,0x12dc0f96b334200,0x110011000211,[.raw 2 0x35f5ff5 19 0x12e020a34052c0220021d021a0218020d0f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2900.length) := [(0x292a1f4377742070,1,51),(0x8f3442030457fb86,1,52),(0x3fb60d75dfc74540,3,15),(0x287fb119b2023bc0,3,16),(0x7f080a8109d32f4,4,52),(0x505f1f0f19ad5b50,9,36),(0xd4fb811d85fe70,10,39),(0x1e63d95fff509924,10,52),(0x1cdbfb0cdb8a6c0,11,22),(0xc7c24575641ae60,11,29),(0x59acb97d35dec2f0,12,24),(0x14d4e53fe5915890,12,29),(0x834148fa47f5384,13,22),(0x479509a74c6d72c,13,26),(0x19a8e2958890bdbc,13,35),(0x14b3f07d3619a156,13,43),(0x1d3fb8441a8a38ba,13,44),(0x4a86b925f42b4d1a,13,45),(0x28bb2d5391b481a6,13,46),(0x19d4edb80aabc0c2,13,53),(0xb6aa7f92756f21e,13,54),(0x759a7be4830c334,14,43),(0xdd776598403af28,14,44),(0x6edd1fe1d2d53b6,14,53),(0x342fdb0f46fb7144,16,46),(0x26d613c347b12770,16,52),(0x920d47cdd6d46d0,16,53),(0x6ec60a0eb645980,18,45),(0x6f922b98e40391c,18,46),(0xa878751e78772b80,24,36),(0x1b00d1b5e731f10,24,39),(0x29f67c1aa68a0338,24,45),(0x9dfb6a2173e7b4c,24,47),(0x3327ad165dd53bf0,24,49),(0xb9d581ff4ddc6c8,24,50),(0x44cd90389fd53430,24,53),(0x1a65cc4c294188d8,25,45),(0x601848c3d54b6e0,25,47),(0x403544645fa8cf0,27,47),(0x1b50ffb8edba1c0,29,39),(0x1f836dc7b3ecac8,29,45),(0x84b7e03db985ab6,30,47),(0x171f0b4c4b675204,31,46),(0x33306ca95f26b2d0,32,36),(0x51f1d67f3e9ada8a,34,52),(0xde5468ef710dcec2,35,52),(0x225f032d4cabd828,35,54),(0x540108afd62b3548,36,45),(0xf7a59a77c2ae0462,36,46),(0x3b2aee82fb1f88d0,36,51),(0x4260c194304b781,38,47),(0x779c3908862b0c,38,48),(0x879c542851312a8,38,50),(0x3b7eb64b55feedc,39,45),(0x4079d803db91ee1,39,46),(0x2af57f8a90b8f51,39,47),(0x1b810f6f4af2595,39,48),(0x12ec87551e67128,40,46),(0xacec1326350014b,40,48),(0xc8e5a04269c168,41,47),(0x37b9d06e144479f8,43,44),(0xa0944f8b6475908,43,47),(0x195d3a506f7160b8,43,48),(0x1222f5703fb4a788,43,53),(0x69dd46f5a5d025b3,44,48),(0x3d0822bfee2282e0,44,50),(0x21900683f7f80ab0,44,53),(0x39aefc39e7020840,45,49),(0x4e1e61d104cf2a53,45,52),(0x920c8ccdb5c11d6d,46,49),(0xe31c3dbb1e9300,46,52),(0x8b30f422a646e3d4,47,47),(0xbf4b1e65ae0cde,48,48),(0x15396b253eb16a8f,48,51),(0x63b7903b569621b5,48,54),(0x65759dd9f811094,50,50),(0x383264d17c73484,50,54),(0xf480e3f94688e34,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2b2f77abfe0970,![4,1,18,1,14,-6,-11,-10,-7,-32,8,2,40]),(0x2f2119fd4e1ee0,![25,1,-3,-8,18,7,31,-6,-10,-15,-36,-40,-5])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t2900 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2900

namespace W113Vega13.C00.N2901
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2901
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2901.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x16da909574936af1c,0x1000102110100,[.raw 2 0x1fdf5df 12 0x133012d012c020708013602]⟩,⟨2,0x4e5062fcaceadc6,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020131020704]⟩,⟨2,0x4f73756e5d160d966,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12c027d3632327d2f192e042a012701c823281e321d141901fa15]⟩,⟨2,0x8c7740b053429f53a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x16e8a0cb97dedd144,0x1001010110002,[.raw 2 0x1f775ff 14 0x12f02013501310130012e012c0a]⟩,⟨2,0x5b6460536557a7802,0x1001010210001,[.raw 2 0x1f77dfd 24 0x12f025532552d012a01271e210e1f1e1e0a160a1201a013]⟩,⟨2,0x1c0cb5510ecb63d9a,0x110100201100,[.raw 2 0x35dff5f 22 0x13202012a01290128012701261421141a461901af11]⟩,⟨2,0x70233c138d44edca6,0x110101001112,[.raw 2 0x35ddf57 14 0x13501310130012e012c0a012f02]⟩,⟨2,0x369ac726b3e93b5ea,0x1001010102110,[.raw 2 0x1f777d7 6 0x13502013002]⟩,⟨2,0x1e19050d18e11601a,0x1000210101110,[.raw 2 0x1ff7757 25 0x13502240405360a3305320530052f052d041d0418020d0f13]⟩,⟨2,0x257f27d46bbc46500,0x112101010001,[.raw 2 0x35dddfd 23 0x5360a3305320530052f052d041d0418020d0f13013502]⟩,⟨2,0x11d97184a99160470,0x1001010101210,[.raw 2 0x1f77777 23 0x135020a33052f052e052c02210220021d0218020d0f13]⟩,⟨2,0x1e0a3b7ea5eedb9e,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013102]⟩,⟨2,0x4800522632b5d2c0a,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013202]⟩,⟨2,0x2f9b25600bf82bc92,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340130012d020708012e02]⟩,⟨2,0x1549554bdd19c3870,0x111011200011,[.raw 2 0x3575ff5 27 0x7d3632327d2f192e042a012701c823281e321d141901fa15012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2901.length) := [(0x6586374221510ed80,11,22),(0x9a6722c44ebfb7538,13,13),(0x6025712e5412f4bd8,13,18),(0x31567fc906b6b88e8,13,22),(0x48e1a9b33f06e12e0,13,33),(0x2cdff23125c0b67f68,13,35),(0xc56a33200569d7e0,13,43),(0x406bee3365f02c9baa,13,44),(0x1aacf321ef79a53c6,13,48),(0x77799519d97e77db0,13,50),(0xa7b9ff1a0c2ba980,14,14),(0x10343c32411c2520c8,14,53),(0x42d14226cef4a51dc,15,44),(0x457adeb8c960e6d08,15,48),(0xff12205cc597d20c8,15,50),(0xa2705869cee817c0,16,22),(0x39055c8453c5e938,16,24),(0x55cf5cb60ea9782b8,16,53),(0x19618dd0885443b60,17,45),(0x4e87339302fc2cb0,22,36),(0x274399c9817e1658,22,52),(0x457adeb8c960e6d08,23,54),(0xa343fc156f9fd2228,24,25),(0x415c56f75ac0e83a30,24,36),(0xca31fc02ccd23dec,24,39),(0x24844ef839835728,24,41),(0x110801e7ffea3180de,24,49),(0xab045650803ac7bda,24,50),(0x5770c3a060ee906b6,24,54),(0x12e4e506b9e1c4ecc,25,29),(0xc26be9567145b78ac,25,45),(0x274399c9817e1658,26,43),(0x1337a06355c8677282,26,44),(0x19346233cbc40289f6,26,52),(0xfc0daf8f1104e45e4,28,47),(0x538af904fc9ed76dc,29,29),(0x5692cdb2396ce23ec,29,30),(0x12945ce049cd94d52,29,39),(0x122f9eeac23ec250,29,40),(0x37ab8eda40d84a370,29,43),(0xfd59b6bafad9241a6,29,51),(0x8e1251b99feee9fe0,31,46),(0x6e5c0a672b544794e,31,51),(0xba60403049d75a404,31,54),(0x4b4101d1bd66912aac,32,36),(0x1bd5c76d206c251b8,32,43),(0xc8d611541db9d5e2c,32,44),(0xfc9de6c02d7ff0a70,32,45),(0xd6a06e5d9ddb641e2,32,48),(0x2dc9f9ddf9553616a4,32,52),(0x19618dd0885443b60,33,43),(0x6ef305f97433273b8,33,48),(0xd976c35b176c9c4ee,33,54),(0xd82a9db7605a8eae,38,45),(0x58b0106955deb56b,38,48),(0x42c48bfd937786fce,38,50),(0x5292c12c7307380c,38,52),(0x27de8da4156433ddb,38,54),(0xf06f947e44d289a,39,45),(0x15761512f12c2abf9,39,46),(0x1970b1873e6b45684,39,53),(0x143559792e11ce080,40,47),(0x439f5c94bbe53bfe,40,48),(0x1cabd5729024fd574,41,45),(0x2581d37ef7bd08535,41,46),(0x10982ed575682773d,41,47),(0xc9947e48c45523a2,41,51),(0x266cb0c258e7b37c7,41,54),(0x16d601b871ee03992,42,46),(0xdb8bc37fbb2047a,42,51),(0x24240262ca8d8647,42,54),(0x7ee7c512a9a5528e0,43,43),(0xd0c357b2732b164e4,43,44),(0x562a94b9d0ef1c789,47,47)]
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
theorem conclusion : AffineWireTree.Solves t2901 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2901

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve2901 : AffineWireTree.Solves t2901 goal := N2901.conclusion
theorem solve2900 : AffineWireTree.Solves t2900 goal := N2900.conclusion
theorem solve2899 : AffineWireTree.Solves t2899 goal := AffineWireTree.combine t2899 l2899 goal solve2900 solve2901
theorem solve2898 : AffineWireTree.Solves t2898 goal := N2898.conclusion
theorem solve2897 : AffineWireTree.Solves t2897 goal := AffineWireTree.combine t2897 l2897 goal solve2898 solve2899
theorem solve2896 : AffineWireTree.Solves t2896 goal := N2896.conclusion
theorem solve2895 : AffineWireTree.Solves t2895 goal := N2895.conclusion
theorem solve2894 : AffineWireTree.Solves t2894 goal := AffineWireTree.combine t2894 l2894 goal solve2895 solve2896
theorem solve2893 : AffineWireTree.Solves t2893 goal := AffineWireTree.combine t2893 l2893 goal solve2894 solve2897
theorem solve2892 : AffineWireTree.Solves t2892 goal := N2892.conclusion
theorem solve2891 : AffineWireTree.Solves t2891 goal := N2891.conclusion
theorem solve2890 : AffineWireTree.Solves t2890 goal := N2890.conclusion
theorem solve2889 : AffineWireTree.Solves t2889 goal := AffineWireTree.combine t2889 l2889 goal solve2890 solve2891
theorem solve2888 : AffineWireTree.Solves t2888 goal := AffineWireTree.combine t2888 l2888 goal solve2889 solve2892
theorem solve2887 : AffineWireTree.Solves t2887 goal := AffineWireTree.combine t2887 l2887 goal solve2888 solve2893
theorem solve2886 : AffineWireTree.Solves t2886 goal := N2886.conclusion
theorem solve2885 : AffineWireTree.Solves t2885 goal := N2885.conclusion
theorem solve2884 : AffineWireTree.Solves t2884 goal := N2884.conclusion
theorem solve2883 : AffineWireTree.Solves t2883 goal := AffineWireTree.combine t2883 l2883 goal solve2884 solve2885
theorem solve2882 : AffineWireTree.Solves t2882 goal := N2882.conclusion
theorem solve2881 : AffineWireTree.Solves t2881 goal := N2881.conclusion
theorem solve2880 : AffineWireTree.Solves t2880 goal := AffineWireTree.combine t2880 l2880 goal solve2881 solve2882
theorem solve2879 : AffineWireTree.Solves t2879 goal := AffineWireTree.combine t2879 l2879 goal solve2880 solve2883
theorem solve2878 : AffineWireTree.Solves t2878 goal := N2878.conclusion
theorem solve2877 : AffineWireTree.Solves t2877 goal := N2877.conclusion
theorem solve2876 : AffineWireTree.Solves t2876 goal := AffineWireTree.combine t2876 l2876 goal solve2877 solve2878
theorem solve2875 : AffineWireTree.Solves t2875 goal := AffineWireTree.combine t2875 l2875 goal solve2876 solve2879
theorem solve2874 : AffineWireTree.Solves t2874 goal := N2874.conclusion
theorem solve2873 : AffineWireTree.Solves t2873 goal := AffineWireTree.combine t2873 l2873 goal solve2874 solve2875
theorem solve2872 : AffineWireTree.Solves t2872 goal := AffineWireTree.combine t2872 l2872 goal solve2873 solve2886
theorem solve2871 : AffineWireTree.Solves t2871 goal := N2871.conclusion
theorem solve2870 : AffineWireTree.Solves t2870 goal := N2870.conclusion
theorem solve2869 : AffineWireTree.Solves t2869 goal := AffineWireTree.combine t2869 l2869 goal solve2870 solve2871
theorem solve2868 : AffineWireTree.Solves t2868 goal := AffineWireTree.combine t2868 l2868 goal solve2869 solve2872
theorem solve2867 : AffineWireTree.Solves t2867 goal := N2867.conclusion
theorem solve2866 : AffineWireTree.Solves t2866 goal := N2866.conclusion
theorem solve2865 : AffineWireTree.Solves t2865 goal := N2865.conclusion
theorem solve2864 : AffineWireTree.Solves t2864 goal := AffineWireTree.combine t2864 l2864 goal solve2865 solve2866
theorem solve2863 : AffineWireTree.Solves t2863 goal := AffineWireTree.combine t2863 l2863 goal solve2864 solve2867
theorem solve2862 : AffineWireTree.Solves t2862 goal := N2862.conclusion
theorem solve2861 : AffineWireTree.Solves t2861 goal := N2861.conclusion
theorem solve2860 : AffineWireTree.Solves t2860 goal := AffineWireTree.combine t2860 l2860 goal solve2861 solve2862
theorem solve2859 : AffineWireTree.Solves t2859 goal := N2859.conclusion
theorem solve2858 : AffineWireTree.Solves t2858 goal := AffineWireTree.combine t2858 l2858 goal solve2859 solve2860
theorem solve2857 : AffineWireTree.Solves t2857 goal := AffineWireTree.combine t2857 l2857 goal solve2858 solve2863
theorem solve2856 : AffineWireTree.Solves t2856 goal := N2856.conclusion
theorem solve2855 : AffineWireTree.Solves t2855 goal := AffineWireTree.combine t2855 l2855 goal solve2856 solve2857
theorem solve2854 : AffineWireTree.Solves t2854 goal := N2854.conclusion
theorem solve2853 : AffineWireTree.Solves t2853 goal := N2853.conclusion
theorem solve2852 : AffineWireTree.Solves t2852 goal := N2852.conclusion
theorem solve2851 : AffineWireTree.Solves t2851 goal := AffineWireTree.combine t2851 l2851 goal solve2852 solve2853
theorem solve2850 : AffineWireTree.Solves t2850 goal := N2850.conclusion
theorem solve2849 : AffineWireTree.Solves t2849 goal := N2849.conclusion
theorem solve2848 : AffineWireTree.Solves t2848 goal := N2848.conclusion
theorem solve2847 : AffineWireTree.Solves t2847 goal := AffineWireTree.combine t2847 l2847 goal solve2848 solve2849
theorem solve2846 : AffineWireTree.Solves t2846 goal := N2846.conclusion
theorem solve2845 : AffineWireTree.Solves t2845 goal := AffineWireTree.combine t2845 l2845 goal solve2846 solve2847
theorem solve2844 : AffineWireTree.Solves t2844 goal := AffineWireTree.combine t2844 l2844 goal solve2845 solve2850
theorem solve2843 : AffineWireTree.Solves t2843 goal := AffineWireTree.combine t2843 l2843 goal solve2844 solve2851
theorem solve2842 : AffineWireTree.Solves t2842 goal := AffineWireTree.combine t2842 l2842 goal solve2843 solve2854
theorem solve2841 : AffineWireTree.Solves t2841 goal := AffineWireTree.combine t2841 l2841 goal solve2842 solve2855
theorem solve2840 : AffineWireTree.Solves t2840 goal := AffineWireTree.combine t2840 l2840 goal solve2841 solve2868
theorem solve2839 : AffineWireTree.Solves t2839 goal := AffineWireTree.combine t2839 l2839 goal solve2840 solve2887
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 2364 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4412 := eval_mask w 4412 l1 (by decide +kernel)
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 4412 (by decide)
    have e2 : evalLinear l2 x = signedMass w 3469 := eval_mask w 3469 l2 (by decide +kernel)
    have v1746 : Valid t1746 x := by
      refine push_valid 38 t2 ⟨negLinear l2, true⟩ x v2 ?_
      change 0 < evalLinear (negLinear l2) x
      rw [evalLinear_neg, e2]
      exact neg_pos.mpr (hneg 3469 (by decide))
    have e1746 : evalLinear l1746 x = signedMass w 4920 := eval_mask w 4920 l1746 (by decide +kernel)
    have v2172 : Valid t2172 x := by
      refine push_valid 38 t1746 ⟨negLinear l1746, true⟩ x v1746 ?_
      change 0 < evalLinear (negLinear l1746) x
      rw [evalLinear_neg, e1746]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e2172 : evalLinear l2172 x = signedMass w 3406 := eval_mask w 3406 l2172 (by decide +kernel)
    have v2770 : Valid t2770 x := by
      refine push_valid 38 t2172 ⟨negLinear l2172, true⟩ x v2172 ?_
      change 0 < evalLinear (negLinear l2172) x
      rw [evalLinear_neg, e2172]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e2770 : evalLinear l2770 x = signedMass w 3417 := eval_mask w 3417 l2770 (by decide +kernel)
    have v2771 : Valid t2771 x := by
      refine push_valid 38 t2770 ⟨l2770, false⟩ x v2770 ?_
      change 0 ≤ evalLinear l2770 x
      rw [e2770]
      exact hpos 3417 (by decide)
    have e2771 : evalLinear l2771 x = signedMass w 4284 := eval_mask w 4284 l2771 (by decide +kernel)
    have v2839 : Valid t2839 x := by
      refine push_valid 38 t2771 ⟨negLinear l2771, true⟩ x v2771 ?_
      change 0 < evalLinear (negLinear l2771) x
      rw [evalLinear_neg, e2771]
      exact neg_pos.mpr (hneg 4284 (by decide))
    exact solve2839 x (fun j => hw.nonneg _) (weights_mass w hw) v2839
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
