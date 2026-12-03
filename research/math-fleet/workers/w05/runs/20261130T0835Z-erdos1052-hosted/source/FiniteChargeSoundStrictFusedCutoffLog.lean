import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1

open Finset

namespace Erdos1052ChargeCertificate

private abbrev blocked : Finset ℕ := {23,137,547}

private def value (k j : ℕ) (U : Finset ℕ) : ℕ :=
  2^k * 3^j * (∏ f ∈ U, f) - 1

private def scale (X : Finset ℕ) : ℕ := 3^(0+1) * (∏ f ∈ X, f)

private abbrev floorRate (H : ℕ) : ℚ := 2 / ((H:ℚ)-1)

private structure Row where
  z : ℕ
  H : ℕ
  e : ℕ
  cost : ℕ → ℚ

/-- A cut may supply any proper factor; certification uses only its remainder. -/
private abbrev Composite (q d : ℕ) : Prop :=
  q < 2 ∨ 2 ≤ d ∧ d < q ∧ q % d = 0

private theorem composite_sound {q d : ℕ} (h : Composite q d) : ¬q.Prime := by
  rcases h with h | ⟨hd, hlt, hm⟩
  · intro hp
    exact (Nat.not_le_of_lt h) hp.two_le
  · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hm) hd hlt

/-- The cost and modulus checks at c=0. Primality is absent from evaluation. -/
private def LocalGuards (b D : ℕ) (X : Finset ℕ) (r : Row) (factor : ℕ → ℕ) : Prop :=
  2 ≤ r.e ∧ 2 ≤ r.H ∧ ((D:ℚ)/(scale X))/2 ≤ 1 ∧
  (∀ f ∈ X, floorRate r.H ≤ r.cost f) ∧
  (∀ U ∈ X.powerset, let q := value 1 1 U
    min (b+1) r.z ≤ q → q ≤ max (r.z-1) r.H → q%2097152=1 → Composite q (factor q)) ∧
  (∀ k : Fin ((r.H+1).log2+1), ∀ U ∈ X.powerset, let q := value k.val 0 U
    1 ≤ k.val → r.z ≤ q → q ≤ r.H → U.Nonempty →
    2/((q:ℚ)-1) ≤ (∑ f ∈ U, r.cost f) ∨ Composite q (factor q)) ∧
  (1:ℚ)/(max 2097153 (min r.H (6*r.z-1)):ℕ)+8/(3*((2:ℚ)^r.e-2))+
    (∑ f ∈ X, r.cost f) < 1-((D:ℚ)/(scale X))/2-1/(2:ℚ)^100

private def scanCursor {α : Type} (step : α → ℕ → Option ℕ) : List α → ℕ → Option ℕ
  | [], cursor => some cursor
  | x :: xs, cursor => (step x cursor).bind (scanCursor step xs)

private theorem scanCursor_sound {α : Type} (step : α → ℕ → Option ℕ) (P : α → Prop)
    (valid : ∀ x i j, step x i = some j → P x)
    (xs : List α) {i j : ℕ} (run : scanCursor step xs i = some j) :
    ∀ x ∈ xs, P x := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
    intro x hx
    cases ha : step a i with
    | none => simp [scanCursor, ha] at run
    | some k =>
      have tail : scanCursor step xs k = some j := by simpa [scanCursor, ha] using run
      rcases List.mem_cons.mp hx with e | h
      · subst x
        exact valid a i k ha
      · exact ih tail x h

private abbrev product (U : Finset ℕ) : ℕ := ∏ f ∈ U, f

/-- Pass the factors in descending order to enumerate ascending subset masks. -/
private def smallSubsets (H : ℕ) : List ℕ → List (Finset ℕ)
  | [] => [∅]
  | f :: fs =>
    let rest := smallSubsets H fs
    rest ++ ((rest.map fun U => insert f U).filter fun V => decide (2*product V-1 ≤ H))

private theorem smallSubsets_complete (H : ℕ) (fs : List ℕ)
    (hpos : ∀ f ∈ fs, 0 < f) (U : Finset ℕ) (hin : ∀ p ∈ U, p ∈ fs)
    (small : 2*product U-1 ≤ H) : U ∈ smallSubsets H fs := by
  induction fs generalizing U with
  | nil =>
    have eu : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => by
      simpa using hin p hp)
    simp [eu, smallSubsets]
  | cons f fs ih =>
    have pos : ∀ p ∈ fs, 0 < p := fun p hp => hpos p (List.mem_cons_of_mem _ hp)
    by_cases hf : f ∈ U
    · have inc : ∀ p ∈ U.erase f, p ∈ fs := fun p hp =>
        (List.mem_cons.mp (hin p (Finset.mem_of_mem_erase hp))).resolve_left (Finset.ne_of_mem_erase hp)
      have eq : product (U.erase f) * f = product U := Finset.prod_erase_mul U (fun x => x) hf
      have less : product (U.erase f) ≤ product U :=
        eq ▸ Nat.le_mul_of_pos_right _ (hpos f List.mem_cons_self)
      have mem := ih pos (U.erase f) inc (by omega)
      exact List.mem_append_right _ (List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨U.erase f, mem, Finset.insert_erase hf⟩, decide_eq_true small⟩)
    · have inc : ∀ p ∈ U, p ∈ fs := fun p hp =>
        (List.mem_cons.mp (hin p hp)).resolve_left (fun eq => hf (eq ▸ hp))
      exact List.mem_append_left _ (ih pos U inc small)

private theorem smallSubsets_of_mem_powerset (H : ℕ) (fs : List ℕ)
    (hpos : ∀ f ∈ fs, 0 < f) {U : Finset ℕ} (hu : U ∈ fs.toFinset.powerset)
    (small : 2*product U-1 ≤ H) : U ∈ smallSubsets H fs :=
  smallSubsets_complete H fs hpos U (fun _ hp => List.mem_toFinset.mp (Finset.mem_powerset.mp hu hp)) small

private def unitCost (B denominator a : ℕ) : ℚ :=
  (B : ℚ) * (a : ℚ) / (denominator : ℚ)

private theorem unitCost_cross {q B denominator amount : ℕ}
    (hq : 2 ≤ q) (hd : 0 < denominator) (cross : 2*denominator ≤ (q-1)*B*amount) :
    2/((q:ℚ)-1) ≤ unitCost B denominator amount := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hd' : (0 : ℚ) < denominator := by exact_mod_cast hd
  apply (div_le_div_iff₀ (by linarith : (0:ℚ) < (q:ℚ)-1) hd').mpr
  have h : ((2*denominator : ℕ):ℚ) ≤ (((q-1)*B*amount : ℕ):ℚ) := by exact_mod_cast cross
  simpa [Nat.cast_sub (by omega : 1 ≤ q), mul_assoc, mul_left_comm, mul_comm] using h

private theorem sum_unitCost (B denominator : ℕ) (units : ℕ → ℕ) (U : Finset ℕ) :
    (∑ f ∈ U, unitCost B denominator (units f)) =
      unitCost B denominator (∑ f ∈ U, units f) := by
  simp [unitCost, Finset.sum_div, Finset.mul_sum]

/-- Once `stop` succeeds, all higher indices are covered. -/
private def scanUp (stop pass : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, i => if stop i then true else pass i && scanUp stop pass n (i+1)

private theorem scanUp_sound (stop pass : ℕ → Bool) (P : ℕ → Prop)
    (stop_ok : ∀ i, stop i = true → ∀ j, i ≤ j → P j)
    (pass_ok : ∀ i, pass i = true → P i)
    (n i : ℕ) (run : scanUp stop pass n i = true) :
    ∀ j, i ≤ j → j < i+n → P j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    intro j hlo hhi
    cases h : stop i with
    | true => exact stop_ok i h j hlo
    | false =>
      have hp : pass i = true ∧ scanUp stop pass n (i+1) = true := by
        simpa [scanUp,h] using run
      rcases Nat.eq_or_lt_of_le hlo with e | hlt
      · subst j
        exact pass_ok i hp.1
      · exact ih (i+1) hp.2 j hlt (by omega)

private theorem value_mono {i j : ℕ} (hij : i ≤ j) (U : Finset ℕ) :
    value i 0 U ≤ value j 0 U := by
  simp only [value, pow_zero, Nat.mul_one]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hij)) 1

/-- Binary search within an exponent interval of width 2^bits. The kernel
handles the comparison and the two natural powers at each step directly. -/
private def chargeLogSearch (n : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | bits+1, lo =>
    let mid := lo + 2^bits
    if 2^mid ≤ n then chargeLogSearch n bits mid else chargeLogSearch n bits lo

private theorem chargeLogSearch_eq (n : ℕ) (hn : n ≠ 0) (bits : ℕ) :
    ∀ lo, lo ≤ n.log2 → n.log2 < lo + 2^bits → chargeLogSearch n bits lo = n.log2 := by
  induction bits with
  | zero =>
    intro lo lower upper
    change lo = n.log2
    simp only [pow_zero] at upper
    omega
  | succ bits ih =>
    intro lo lower upper
    by_cases part : 2^(lo+2^bits) ≤ n
    · rw [chargeLogSearch, if_pos part]
      apply ih (lo+2^bits) ((Nat.le_log2 hn).mpr part)
      rw [pow_succ] at upper
      omega
    · rw [chargeLogSearch, if_neg part]
      exact ih lo lower ((Nat.log2_lt hn).mpr (Nat.lt_of_not_ge part))

/-- All recorded exponent searches fit in a 64-bit interval. The general
definition retains the ordinary natural logarithm for larger arguments. -/
private def chargeFastLog2 (n : ℕ) : ℕ :=
  if n = 0 then 0 else
  if n < 18446744073709551616 then chargeLogSearch n 6 0 else n.log2

private theorem chargeFastLog2_eq (n : ℕ) : chargeFastLog2 n = n.log2 := by
  by_cases zero : n = 0
  · subst n
    rfl
  by_cases small : n < 18446744073709551616
  · rw [chargeFastLog2, if_neg zero, if_pos small]
    apply chargeLogSearch_eq n zero 6 0 (Nat.zero_le _)
    change n.log2 < 64
    exact (Nat.log2_lt zero).mpr small
  · rw [chargeFastLog2, if_neg zero, if_neg small]

/-- The least positive exponent for which the scaled power exceeds a cutoff,
    provided that the product is positive. Division by zero gives the safe
    fallback starting index 1. -/
private def chargeFirstExponent (cutoff product : ℕ) : ℕ :=
  chargeFastLog2 (cutoff / product) + 1

private theorem chargeFirstExponent_le_iff {cutoff product k : ℕ}
    (hproduct : 0 < product) (hk : 1 ≤ k) :
    chargeFirstExponent cutoff product ≤ k ↔ cutoff < 2^k * product := by
  by_cases hzero : cutoff / product = 0
  · have hdiv : cutoff / product < 2^k := by
      rw [hzero]
      exact pow_pos (by decide) _
    constructor
    · exact fun _ => (Nat.div_lt_iff_lt_mul hproduct).mp hdiv
    · intro _
      simpa only [chargeFirstExponent, chargeFastLog2_eq, hzero, Nat.log2_zero, Nat.zero_add] using hk
  · constructor
    · intro h
      have hlog : (cutoff / product).log2 < k := by
        rw [chargeFirstExponent, chargeFastLog2_eq] at h
        omega
      exact (Nat.div_lt_iff_lt_mul hproduct).mp ((Nat.log2_lt hzero).mp hlog)
    · intro h
      have hlog := (Nat.log2_lt hzero).mpr ((Nat.div_lt_iff_lt_mul hproduct).mpr h)
      rw [chargeFirstExponent, chargeFastLog2_eq]
      omega

/-- Any live charge inequality lies at or above this starting exponent. -/
private theorem chargeFirstExponent_pay {z product k : ℕ} (hk : 1 ≤ k)
    (hz : z ≤ 2^k * product - 1) : chargeFirstExponent z product ≤ k := by
  by_cases hzero : product = 0
  · simpa only [chargeFirstExponent, chargeFastLog2_eq, hzero, Nat.div_zero, Nat.log2_zero, Nat.zero_add] using hk
  · have hp : 0 < product := Nat.pos_of_ne_zero hzero
    have hscaled : 0 < 2^k * product := Nat.mul_pos (pow_pos (by decide) _) hp
    exact (chargeFirstExponent_le_iff hp hk).mpr (by omega)

/-- A legal successor lies strictly above b, so its cutoff is b+1. -/
private theorem chargeFirstExponent_child {b product k : ℕ} (hk : 1 ≤ k)
    (hb : b < 2^k * product - 1) : chargeFirstExponent (b+1) product ≤ k := by
  by_cases hzero : product = 0
  · simpa only [chargeFirstExponent, chargeFastLog2_eq, hzero, Nat.div_zero, Nat.log2_zero, Nat.zero_add] using hk
  · exact (chargeFirstExponent_le_iff (Nat.pos_of_ne_zero hzero) hk).mpr (by omega)

private theorem chargeFirstExponent_range {start k last : ℕ} (hstart : start ≤ k) (hlast : k ≤ last) :
    k < start + (last + 1 - start) := by omega

/-- Pass a rebuilt natural to a continuation so a concrete subset product or
charge amount is reduced before the exponent scan uses it repeatedly. -/
private def scanForceNat {α : Type} (n : ℕ) (next : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) n (next 0) (fun p => next (Nat.succ p))

private theorem scanForceNat_eq {α : Type} (n : ℕ) (next : ℕ → α) :
    scanForceNat n next = next n := by
  cases n <;> rfl

private def valueAtProduct (k p : ℕ) : ℕ := 2^k*p-1

private theorem valueAtProduct_eq (k : ℕ) (U : Finset ℕ) :
    valueAtProduct k (product U) = value k 0 U := by
  simp only [valueAtProduct, value, product, pow_zero, Nat.mul_one]

/-- Descending factors give increasing binary-mask order when the omitted-factor
branch precedes the included-factor branch. Each included factor contributes one
multiplication and one addition to the accumulated product and amount. -/
private def foldChargeSubsets (H : ℕ) (units : ℕ → ℕ)
    (visit : Finset ℕ → ℕ → ℕ → ℕ → Option ℕ) :
    List ℕ → Finset ℕ → ℕ → ℕ → ℕ → Option ℕ
  | [], U, p, a, i => visit U p a i
  | f :: fs, U, p, a, i =>
    (foldChargeSubsets H units visit fs U p a i).bind fun j =>
    scanForceNat (f*p) fun fp =>
    if 2*fp-1 ≤ H then
      scanForceNat (units f+a) fun fa =>
      foldChargeSubsets H units visit fs (insert f U) fp fa j
    else some j

private def foldedSubsets (H : ℕ) (fs : List ℕ) (units : ℕ → ℕ)
    (visit : Finset ℕ → ℕ → ℕ → ℕ → Option ℕ) (i : ℕ) : Option ℕ :=
  foldChargeSubsets H units visit fs ∅ 1 0 i

/-- A successful scan visits every required extension with its actual product
and sum. For a repeated factor, the witnessing path includes it only once. -/
private theorem foldChargeSubsets_sound (H : ℕ) (units : ℕ → ℕ)
    (visit : Finset ℕ → ℕ → ℕ → ℕ → Option ℕ) (P : Finset ℕ → Prop)
    (valid : ∀ U i j, visit U (product U) (∑ f ∈ U, units f) i = some j → P U)
    (fs : List ℕ) :
    ∀ (U V : Finset ℕ) (i j : ℕ), U ⊆ V → (∀ f ∈ V, f ∈ U ∨ f ∈ fs) →
      (∀ f ∈ V, 0 < f) → 2*product V-1 ≤ H →
      foldChargeSubsets H units visit fs U (product U) (∑ f ∈ U, units f) i = some j → P V := by
  induction fs with
  | nil =>
    intro U V i j inc cover _ _ run
    have vu : V ⊆ U := fun f hf => by simpa using cover f hf
    have same : V = U := le_antisymm vu inc
    subst V
    exact valid U i j run
  | cons f fs ih =>
    intro U V i j inc cover pos bound run
    cases skipped : foldChargeSubsets H units visit fs U (product U) (∑ x ∈ U, units x) i with
    | none =>
      simp only [foldChargeSubsets, skipped, Option.bind] at run
      cases run
    | some mid =>
      by_cases take : f ∈ V ∧ f ∉ U
      · have inc' : insert f U ⊆ V := by
          intro x hx
          rcases Finset.mem_insert.mp hx with e | hx
          · simpa only [e] using take.1
          · exact inc hx
        have small : product (insert f U) ≤ product V :=
          Nat.le_of_dvd (Finset.prod_pos pos)
            (Finset.prod_dvd_prod_of_subset (insert f U) V (fun x => x) inc')
        have prodEq : product (insert f U) = f*product U := Finset.prod_insert take.2
        have sumEq : (∑ x ∈ insert f U, units x) = units f + ∑ x ∈ U, units x :=
          Finset.sum_insert take.2
        have allowed : 2*(f*product U)-1 ≤ H := by
          rw [← prodEq]
          exact (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 small) 1).trans bound
        have child : foldChargeSubsets H units visit fs (insert f U) (product (insert f U))
            (∑ x ∈ insert f U, units x) mid = some j := by
          rw [prodEq, sumEq]
          simpa only [foldChargeSubsets, skipped, Option.bind, scanForceNat_eq, if_pos allowed] using run
        apply ih (insert f U) V mid j inc' ?_ pos bound child
        intro x hx
        rcases cover x hx with hu | hfs
        · exact Or.inl (Finset.mem_insert_of_mem hu)
        · rcases List.mem_cons.mp hfs with e | ht
          · subst x
            exact Or.inl (Finset.mem_insert_self _ _)
          · exact Or.inr ht
      · apply ih U V i mid inc ?_ pos bound skipped
        intro x hx
        rcases cover x hx with hu | hfs
        · exact Or.inl hu
        · rcases List.mem_cons.mp hfs with e | ht
          · subst x
            exact Or.inl (by
              by_contra hu
              exact take ⟨hx,hu⟩)
          · exact Or.inr ht

private theorem foldedSubsets_sound (H : ℕ) (fs : List ℕ) (units : ℕ → ℕ)
    (visit : Finset ℕ → ℕ → ℕ → ℕ → Option ℕ) (P : Finset ℕ → Prop)
    (valid : ∀ U i j, visit U (product U) (∑ f ∈ U, units f) i = some j → P U)
    (pos : ∀ f ∈ fs, 0 < f) {i j : ℕ} (run : foldedSubsets H fs units visit i = some j)
    {V : Finset ℕ} (mem : V ∈ fs.toFinset.powerset) (bound : 2*product V-1 ≤ H) : P V := by
  have covered : ∀ f ∈ V, f ∈ fs := fun _ hf => List.mem_toFinset.mp (Finset.mem_powerset.mp mem hf)
  apply foldChargeSubsets_sound H units visit P valid fs ∅ V i j (Finset.empty_subset _)
    (fun f hf => Or.inr (covered f hf)) (fun f hf => pos f (covered f hf)) bound
  simpa only [foldedSubsets, product, Finset.prod_empty, Finset.sum_empty] using run

/-- Every member of the original pruned list satisfies the two preconditions
of the fused cover. The empty subset is always emitted and requires H ≥ 1. -/
private theorem smallSubsets_spec (H : ℕ) (hH : 1 ≤ H) (fs : List ℕ) {U : Finset ℕ}
    (hU : U ∈ smallSubsets H fs) : U ⊆ fs.toFinset ∧ 2*product U-1 ≤ H := by
  induction fs generalizing U with
  | nil =>
    have e : U = ∅ := by simpa only [smallSubsets, List.mem_singleton] using hU
    subst U
    exact ⟨Finset.empty_subset _, by simpa [product] using hH⟩
  | cons f fs ih =>
    change U ∈ smallSubsets H fs ++
      ((smallSubsets H fs).map fun V => insert f V).filter (fun V => decide (2*product V-1 ≤ H)) at hU
    rcases List.mem_append.mp hU with old | added
    · obtain ⟨sub, bound⟩ := ih old
      refine ⟨?_,bound⟩
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (sub hx)))
    · obtain ⟨mapped,small⟩ := List.mem_filter.mp added
      obtain ⟨V,hV,rfl⟩ := List.mem_map.mp mapped
      refine ⟨?_,of_decide_eq_true small⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with e | hu
      · subst x
        exact List.mem_toFinset.mpr List.mem_cons_self
      · exact List.mem_toFinset.mpr
          (List.mem_cons_of_mem _ (List.mem_toFinset.mp ((ih hV).1 hu)))

private def payStop (H B denominator amount : ℕ) (U : Finset ℕ) (k : ℕ) : Bool :=
  let q := value k 0 U
  decide (H<q ∨ 2≤q ∧ 2*denominator ≤ (q-1)*B*amount)

private def payPass (z : ℕ) (factor : ℕ → ℕ) (U : Finset ℕ) (k : ℕ) : Bool :=
  let q := value k 0 U
  decide (q<z ∨ Composite q (factor q))

private def payScanPure (z H B denominator amount p first : ℕ) (factor : ℕ → ℕ) : Bool :=
  scanUp
    (fun k =>
      let q := valueAtProduct k p
      decide (H<q ∨ 2≤q ∧ 2*denominator ≤ (q-1)*B*amount))
    (fun k =>
      let q := valueAtProduct k p
      decide (q<z ∨ Composite q (factor q)))
    (chargeFastLog2 (H+1)+1-first) first

private def payScan (z H B denominator amount : ℕ) (factor : ℕ → ℕ) (U : Finset ℕ) : Bool :=
  scanForceNat (product U) fun p =>
  scanForceNat amount fun a =>
  scanForceNat (chargeFirstExponent z p) fun first =>
  payScanPure z H B denominator a p first factor

private theorem payScan_eq_scanUp (z H B denominator amount : ℕ) (factor : ℕ → ℕ) (U : Finset ℕ) :
    payScan z H B denominator amount factor U =
      let first := chargeFirstExponent z (product U)
      scanUp (payStop H B denominator amount U) (payPass z factor U) ((H+1).log2+1-first) first := by
  simp only [payScan, scanForceNat_eq, payScanPure, chargeFastLog2_eq, valueAtProduct_eq, payStop, payPass] <;> rfl

private def chargeCeil (n d : ℕ) : ℕ :=
  if n = 0 then 0 else (n - 1) / d + 1

private theorem chargeCeil_le_iff {n d : ℕ} (hd : 0 < d) (k : ℕ) :
    chargeCeil n d ≤ k ↔ n ≤ k * d := by
  by_cases hn : n = 0
  · simp [chargeCeil, hn]
  · rw [chargeCeil, if_neg hn]
    rw [show (n - 1) / d + 1 ≤ k ↔ (n - 1) / d < k by omega,
      Nat.div_lt_iff_lt_mul hd]
    omega

private theorem chargeCeil_pos {n d : ℕ} (hn : 0 < n) : 0 < chargeCeil n d := by
  simp [chargeCeil, Nat.ne_of_gt hn]

/-- One scaled threshold is shared by every subset of this charge row. -/
private def chargePayThreshold (B N : ℕ) : ℕ := chargeCeil (2 * N) B

/-- First q where the old payment scan would stop, including its H bound. -/
private def chargePayBoundary (H B N threshold amount : ℕ) : ℕ :=
  if N = 0 then min (H + 1) 2
  else if B = 0 ∨ amount = 0 then H + 1
  else min (H + 1) (chargeCeil threshold amount + 1)

private theorem chargePayBoundary_le_iff (H B N amount q : ℕ) :
    chargePayBoundary H B N (chargePayThreshold B N) amount ≤ q ↔
      H < q ∨ 2 ≤ q ∧ 2 * N ≤ (q - 1) * B * amount := by
  unfold chargePayBoundary
  by_cases hn : N = 0
  · subst N
    change min (H + 1) 2 ≤ q ↔ H < q ∨ 2 ≤ q ∧ 0 ≤ (q - 1) * B * amount
    simp only [Nat.zero_le, and_true, min_le_iff]
    omega
  rw [if_neg hn]
  have hN : 0 < 2 * N := by omega
  by_cases hz : B = 0 ∨ amount = 0
  · rw [if_pos hz]
    have hzero : (q - 1) * B * amount = 0 := by
      rcases hz with hb | ha
      · simp [hb]
      · simp [ha]
    rw [hzero]
    omega
  rw [if_neg hz, min_le_iff]
  have hB : 0 < B := by omega
  have ha : 0 < amount := by omega
  have ht : 0 < chargePayThreshold B N := chargeCeil_pos hN
  have hc : 0 < chargeCeil (chargePayThreshold B N) amount := chargeCeil_pos ht
  have hq : chargeCeil (chargePayThreshold B N) amount + 1 ≤ q ↔
      2 ≤ q ∧ chargeCeil (chargePayThreshold B N) amount ≤ q - 1 := by omega
  have hunit : chargePayThreshold B N ≤ (q - 1) * amount ↔
      2 * N ≤ (q - 1) * B * amount := by
    unfold chargePayThreshold
    rw [chargeCeil_le_iff hB, Nat.mul_right_comm (q - 1) amount B]
  rw [hq, chargeCeil_le_iff ha, hunit]
  omega

private theorem chargePayBoundary_decide (H B N amount q : ℕ) :
    decide (chargePayBoundary H B N (chargePayThreshold B N) amount ≤ q) =
      decide (H < q ∨ 2 ≤ q ∧ 2 * N ≤ (q - 1) * B * amount) :=
  Bool.decide_congr (chargePayBoundary_le_iff H B N amount q)

/-- The row threshold is supplied once by the caller. Each nonempty subset
reduces its stopping boundary before its increasing-exponent scan begins. -/
private def payFromProduct (z H B denominator amount p threshold last : ℕ) (factor : ℕ → ℕ) : Bool :=
  scanForceNat (chargeFirstExponent z p) fun first =>
  scanForceNat (chargePayBoundary H B denominator threshold amount) fun stop =>
  scanUp
    (fun k => decide (stop ≤ valueAtProduct k p))
    (fun k =>
      let q := valueAtProduct k p
      decide (q<z ∨ Composite q (factor q)))
    (last-first) first

private theorem payFromProduct_eq (z H B denominator amount : ℕ) (factor : ℕ → ℕ) (U : Finset ℕ) :
    payFromProduct z H B denominator amount (product U) (chargePayThreshold B denominator)
      (chargeFastLog2 (H+1)+1) factor =
      payScan z H B denominator amount factor U := by
  simp only [payFromProduct, payScan, scanForceNat_eq, payScanPure, chargePayBoundary_decide]

private def modValueAtProduct (p : ℕ) : ℕ := 6*p-1

private theorem modValueAtProduct_eq (U : Finset ℕ) :
    modValueAtProduct (product U) = value 1 1 U := by
  simp only [modValueAtProduct, value, product, pow_one] <;> rfl

private def FoldedGroupOK (b z H B denominator threshold last : ℕ) (factor : ℕ → ℕ)
    (U : Finset ℕ) (p a : ℕ) : Prop :=
  (let q := modValueAtProduct p
   min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → Composite q (factor q)) ∧
    (U.Nonempty → payFromProduct z H B denominator a p threshold last factor = true)

private instance foldedGroupDec (b z H B denominator threshold last : ℕ) (factor : ℕ → ℕ)
    (U : Finset ℕ) (p a : ℕ) : Decidable (FoldedGroupOK b z H B denominator threshold last factor U p a) := by
  unfold FoldedGroupOK
  infer_instance

private def foldedGroupVisit (b z H B denominator threshold last : ℕ) (factor : ℕ → ℕ)
    (U : Finset ℕ) (p a i : ℕ) : Option ℕ :=
  if FoldedGroupOK b z H B denominator threshold last factor U p a then some i else none

private def checkFoldedGroups (b z H B denominator : ℕ) (fs : List ℕ)
    (factor units : ℕ → ℕ) : Bool :=
  scanForceNat (chargePayThreshold B denominator) fun threshold =>
  scanForceNat (chargeFastLog2 (H+1)+1) fun last =>
  decide (foldedSubsets H fs units (foldedGroupVisit b z H B denominator threshold last factor) 0 = some 0)

private theorem checkFoldedGroups_sound (b z H B denominator : ℕ) (fs : List ℕ)
    (factor units : ℕ → ℕ) (hH : 1 ≤ H) (pos : ∀ f ∈ fs, 0 < f)
    (checked : checkFoldedGroups b z H B denominator fs factor units = true) :
    ∀ U ∈ smallSubsets H fs,
      (let q := value 1 1 U
       min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → Composite q (factor q)) ∧
      (U.Nonempty → payScan z H B denominator (∑ f ∈ U, units f) factor U = true) := by
  let threshold := chargePayThreshold B denominator
  let last := chargeFastLog2 (H+1)+1
  let visit := foldedGroupVisit b z H B denominator threshold last factor
  let P (U : Finset ℕ) := FoldedGroupOK b z H B denominator threshold last factor U (product U) (∑ f ∈ U, units f)
  have valid : ∀ U i j, visit U (product U) (∑ f ∈ U, units f) i = some j → P U := by
    intro U i j h
    by_cases ok : P U
    · exact ok
    · change ¬FoldedGroupOK b z H B denominator threshold last factor U (product U) (∑ f ∈ U, units f) at ok
      have impossible : (none : Option ℕ) = some j := by
        simpa only [visit, foldedGroupVisit, if_neg ok] using h
      cases impossible
  have accepted : decide (foldedSubsets H fs units visit 0 = some 0) = true := by
    simpa only [checkFoldedGroups, scanForceNat_eq, visit, threshold, last] using checked
  have run : foldedSubsets H fs units visit 0 = some 0 := of_decide_eq_true accepted
  intro U hU
  obtain ⟨sub, bound⟩ := smallSubsets_spec H hH fs hU
  have ok := foldedSubsets_sound H fs units visit P valid pos run (Finset.mem_powerset.mpr sub) bound
  simpa only [P, FoldedGroupOK, threshold, last, modValueAtProduct_eq, payFromProduct_eq] using ok

private theorem payScan_sound (z H B denominator amount : ℕ) (factor : ℕ → ℕ) (U : Finset ℕ)
    (run : payScan z H B denominator amount factor U = true)
    (k : Fin ((H+1).log2+1)) (hk : 1 ≤ k.val)
    (lo : z ≤ value k.val 0 U) (hi : value k.val 0 U ≤ H) :
    (2 ≤ value k.val 0 U ∧ 2*denominator ≤ (value k.val 0 U-1)*B*amount) ∨
      Composite (value k.val 0 U) (factor (value k.val 0 U)) := by
  rw [payScan_eq_scanUp] at run
  let P (i : ℕ) := z ≤ value i 0 U → value i 0 U ≤ H →
    (2 ≤ value i 0 U ∧ 2*denominator ≤ (value i 0 U-1)*B*amount) ∨
      Composite (value i 0 U) (factor (value i 0 U))
  have stop_ok : ∀ i, payStop H B denominator amount U i = true → ∀ j, i ≤ j → P j := by
    intro i h j hij _ hhi
    have hm := value_mono hij U
    rcases (of_decide_eq_true h : H < value i 0 U ∨ 2 ≤ value i 0 U ∧
      2*denominator ≤ (value i 0 U-1)*B*amount) with high | ⟨hq,cross⟩
    · omega
    · exact Or.inl ⟨hq.trans hm, cross.trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hm 1)))⟩
  have pass_ok : ∀ i, payPass z factor U i = true → P i := by
    intro i h hlo _
    exact Or.inr ((of_decide_eq_true h : value i 0 U < z ∨ Composite _ _).resolve_left
      (Nat.not_lt_of_ge hlo))
  let first := chargeFirstExponent z (product U)
  have lower : first ≤ k.val :=
    chargeFirstExponent_pay hk (by simpa only [value, product, pow_zero, Nat.mul_one] using lo)
  have upper : k.val ≤ (H+1).log2 := Nat.le_of_lt_succ k.isLt
  exact scanUp_sound _ _ P stop_ok pass_ok ((H+1).log2+1-first) first run k.val lower
    (chargeFirstExponent_range lower upper) lo hi

/-- Integer cross-products handle the floor and every subset payment. The two aggregate
rational comparisons are performed once per charge row. -/
private def PrunedGuards (b D : ℕ) (fs : List ℕ) (r : Row) (factor : ℕ → ℕ)
    (B denominator : ℕ) (units : ℕ → ℕ) : Prop :=
  0 < denominator ∧ 2 ≤ r.e ∧ 2 ≤ r.H ∧ r.z ≤ r.H ∧
  ((D:ℚ)/(scale fs.toFinset))/2 ≤ 1 ∧
  (∀ f ∈ fs, 0 < f ∧ 2*denominator ≤ (r.H-1)*B*units f) ∧
  (1:ℚ)/(max 2097153 (min r.H (6*r.z-1)):ℕ)+8/(3*((2:ℚ)^r.e-2))+
    unitCost B denominator (∑ f ∈ fs.toFinset, units f) <
        1-((D:ℚ)/(scale fs.toFinset))/2-1/(2:ℚ)^100 ∧
  ∀ U ∈ smallSubsets r.H fs,
    (let q := value 1 1 U
     min (b+1) r.z ≤ q → q ≤ max (r.z-1) r.H → q%2097152=1 → Composite q (factor q)) ∧
    (U.Nonempty → payScan r.z r.H B denominator (∑ f ∈ U, units f) factor U = true)

private instance prunedGuardsDec (b D : ℕ) (fs : List ℕ) (r : Row) (factor : ℕ → ℕ)
    (B denominator : ℕ) (units : ℕ → ℕ) :
    Decidable (PrunedGuards b D fs r factor B denominator units) := by
  unfold PrunedGuards
  infer_instance

private def checkLocalPruned (b D : ℕ) (fs : List ℕ) (r : Row) (factor : ℕ → ℕ)
    (B denominator : ℕ) (units : ℕ → ℕ) : Bool :=
  decide (PrunedGuards b D fs r factor B denominator units)

private theorem checkLocalPruned_sound {b D : ℕ} {fs : List ℕ} {r : Row} {factor : ℕ → ℕ}
    {B denominator : ℕ} {units : ℕ → ℕ}
    (costs : r.cost = fun f => unitCost B denominator (units f))
    (run : checkLocalPruned b D fs r factor B denominator units = true) :
    LocalGuards b D fs.toFinset r factor := by
  obtain ⟨den,he,hH,hz,ratio,floors,total,groups⟩ :=
    (of_decide_eq_true run : PrunedGuards b D fs r factor B denominator units)
  have pos : ∀ f ∈ fs, 0 < f := fun f hf => (floors f hf).1
  refine ⟨he,hH,ratio,?_,?_,?_,?_⟩
  · intro f hf
    rw [costs]
    exact unitCost_cross hH den (floors f (List.mem_toFinset.mp hf)).2
  · intro U hU
    dsimp only
    intro lo hi rem
    have hmax : max (r.z-1) r.H = r.H := max_eq_right (by omega)
    rw [hmax] at hi
    have small : 2*product U-1 ≤ r.H := by
      simp only [value, pow_one] at hi
      dsimp [product]
      omega
    exact (groups U (smallSubsets_of_mem_powerset _ fs pos hU small)).1 lo
      (by simpa only [hmax] using hi) rem
  · intro k U hU
    dsimp only
    intro hk lo hi hn
    have small : 2*product U-1 ≤ r.H := by
      have h := value_mono hk U
      simpa [value,product] using h.trans hi
    have test := (groups U (smallSubsets_of_mem_powerset _ fs pos hU small)).2 hn
    rcases payScan_sound _ _ _ _ _ _ U test k hk lo hi with ⟨hq,hcross⟩ | hc
    · left
      rw [costs,sum_unitCost]
      exact unitCost_cross hq den hcross
    · exact Or.inr hc
  · simpa only [costs,sum_unitCost] using total


private abbrev MersenneOK (r : Row) : Prop :=
  ∀ k : Fin r.e, let q := 2^k.val-1
    q<r.z ∨ ¬q.Prime ∨ q∈blocked

/-- A proof of support stores the recursive proofs only at strictly smaller depth. -/
private inductive Supported : ℕ → ℕ → ℕ → Finset ℕ → Prop
  | direct {l b D : ℕ} {X : Finset ℕ} (enough : 2*scale X ≤ D) :
      Supported (l+1) b D X
  | charge {l b D : ℕ} {X : Finset ℕ} (r : Row) (factor : ℕ → ℕ)
      (guards : LocalGuards b D X r factor) (mers : MersenneOK r)
      (children : ∀ k : Fin ((r.z+1).log2+1), ∀ U ∈ X.powerset,
        let y := value k.val 0 U
        1 ≤ k.val → b<y → y<r.z → y.Prime → y∉blocked →
          Supported l y (D*2^k.val) (insert y (X \ U))) :
      Supported (l+1) b D X

/-- The depth-first traversal can discharge a successor either with a factor or its child proof. -/
private theorem chargeOfGuards {l b D : ℕ} {X : Finset ℕ} (r : Row) (factor : ℕ → ℕ)
    (guards : LocalGuards b D X r factor) (mers : MersenneOK r)
    (children : ∀ k : Fin ((r.z+1).log2+1), ∀ U ∈ X.powerset,
      let y := value k.val 0 U
      1 ≤ k.val → b<y → y<r.z → y∉blocked →
      Composite y (factor y) ∨ Supported l y (D*2^k.val) (insert y (X \ U))) :
    Supported (l+1) b D X := by
  refine Supported.charge r factor guards mers ?_
  intro k U hU
  dsimp only
  intro hk hlo hhi hp hn
  exact (children k U hU hk hlo hhi hn).resolve_left (fun h => composite_sound h hp)

/-- Enumerate potential children in increasing exponent order. The branch callback
receives only in-range, nonexcluded values. Its return cursor threads through siblings. -/
private def scanChildGroup (b z : ℕ) (U : Finset ℕ)
    (visit : ℕ → Finset ℕ → ℕ → Option ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, cursor => some cursor
  | n+1, first, cursor =>
    let y := value first 0 U
    if z ≤ y then some cursor else
    if y ≤ b ∨ y ∈ blocked then scanChildGroup b z U visit n (first+1) cursor
    else (visit first U cursor).bind (scanChildGroup b z U visit n (first+1))

/-- The subset is still passed to the child callback. The numerical range
tests use the already materialized product throughout the recursion. -/
private def scanChildGroupAtProduct (b z p : ℕ) (U : Finset ℕ)
    (visit : ℕ → Finset ℕ → ℕ → Option ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, cursor => some cursor
  | n+1, first, cursor =>
    let y := valueAtProduct first p
    if z ≤ y then some cursor else
    if y ≤ b ∨ y ∈ blocked then scanChildGroupAtProduct b z p U visit n (first+1) cursor
    else (visit first U cursor).bind (scanChildGroupAtProduct b z p U visit n (first+1))

private theorem scanChildGroupAtProduct_eq (b z : ℕ) (U : Finset ℕ)
    (visit : ℕ → Finset ℕ → ℕ → Option ℕ) (n : ℕ) :
    scanChildGroupAtProduct b z (product U) U visit n = scanChildGroup b z U visit n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext first cursor
    simp only [scanChildGroupAtProduct, scanChildGroup, valueAtProduct_eq, ih]

private theorem scanChildGroup_sound (b z : ℕ) (U : Finset ℕ)
    (visit : ℕ → Finset ℕ → ℕ → Option ℕ) (P : ℕ → Finset ℕ → Prop)
    (valid : ∀ k V i j, visit k V i = some j → P k V)
    (n first : ℕ) {i j : ℕ} (run : scanChildGroup b z U visit n first i = some j) :
    ∀ k, first ≤ k → k < first+n → b < value k 0 U → value k 0 U < z →
      value k 0 U ∉ blocked → P k U := by
  induction n generalizing first i with
  | zero => omega
  | succ n ih =>
    intro k hfirst hend hlo hhi hn
    by_cases stop : z ≤ value first 0 U
    · have hm := value_mono hfirst U
      omega
    · by_cases skip : value first 0 U ≤ b ∨ value first 0 U ∈ blocked
      · have tail : scanChildGroup b z U visit n (first+1) i = some j := by
          simpa only [scanChildGroup,if_neg stop,if_pos skip] using run
        have hne : first ≠ k := by
          intro e
          subst k
          exact skip.elim (Nat.not_le_of_lt hlo) hn
        exact ih (first+1) tail k (by omega) (by omega) hlo hhi hn
      · cases hstep : visit first U i with
        | none =>
          have bad : (none : Option ℕ) = some j := by
            simpa only [scanChildGroup, if_neg stop, if_neg skip, hstep, Option.bind] using run
          cases bad
        | some next =>
          have tail : scanChildGroup b z U visit n (first+1) next = some j := by
            simpa only [scanChildGroup, if_neg stop, if_neg skip, hstep, Option.bind] using run
          by_cases e : first = k
          · subst k
            exact valid first U i next hstep
          · exact ih (first+1) tail k (by omega) (by omega) hlo hhi hn

private def foldedChildVisit (b z last : ℕ) (visit : ℕ → Finset ℕ → ℕ → Option ℕ)
    (U : Finset ℕ) (p _amount i : ℕ) : Option ℕ :=
  scanForceNat (chargeFirstExponent (b+1) p) fun first =>
  scanChildGroupAtProduct b z p U visit (last-first) first i

private def scanChildren (b z H : ℕ) (fs : List ℕ)
    (visit : ℕ → Finset ℕ → ℕ → Option ℕ) (cursor : ℕ) : Option ℕ :=
  if z ≤ b+1 then some cursor else
    scanForceNat (chargeFastLog2 (z+1)+1) fun last =>
    foldedSubsets H fs (fun _ => 0) (foldedChildVisit b z last visit) cursor

private theorem scanChildren_sound {b z H : ℕ} {fs : List ℕ}
    (visit : ℕ → Finset ℕ → ℕ → Option ℕ) (P : ℕ → Finset ℕ → Prop)
    (valid : ∀ k V i j, visit k V i = some j → P k V)
    (hz : z ≤ H) (pos : ∀ f ∈ fs, 0 < f) {i j : ℕ}
    (run : scanChildren b z H fs visit i = some j) :
    ∀ k : Fin ((z+1).log2+1), ∀ U ∈ fs.toFinset.powerset,
      1 ≤ k.val → b < value k.val 0 U → value k.val 0 U < z → value k.val 0 U ∉ blocked →
      P k.val U := by
  let Q (U : Finset ℕ) := ∀ k : Fin ((z+1).log2+1), 1 ≤ k.val →
    b < value k.val 0 U → value k.val 0 U < z → value k.val 0 U ∉ blocked → P k.val U
  let first (U : Finset ℕ) := chargeFirstExponent (b+1) (product U)
  let last := chargeFastLog2 (z+1)+1
  have local_sound : ∀ U i j,
      foldedChildVisit b z last visit U (product U) (∑ _f ∈ U, (0 : ℕ)) i = some j → Q U := by
    intro U i j h k hk hlo hhi hn
    have checked : scanChildGroup b z U visit ((z+1).log2+1-first U) (first U) i = some j := by
      simpa only [foldedChildVisit, scanForceNat_eq, scanChildGroupAtProduct_eq, first, last,
        chargeFastLog2_eq] using h
    have lower : first U ≤ k.val :=
      chargeFirstExponent_child hk (by simpa only [value, product, pow_zero, Nat.mul_one] using hlo)
    have upper : k.val ≤ (z+1).log2 := Nat.le_of_lt_succ k.isLt
    exact scanChildGroup_sound b z U visit P valid ((z+1).log2+1-first U) (first U) checked k.val
      lower (chargeFirstExponent_range lower upper) hlo hhi hn
  intro k U hU hk hlo hhi hn
  have bound : value k.val 0 U ≤ H := by omega
  have small : 2*product U-1 ≤ H := by
    simpa [value,product] using (value_mono hk U).trans bound
  have live : ¬ z ≤ b+1 := by omega
  have active : foldedSubsets H fs (fun _ => 0) (foldedChildVisit b z last visit) i = some j := by
    simpa only [scanChildren, if_neg live, scanForceNat_eq, last] using run
  exact foldedSubsets_sound H fs (fun _ => 0) (foldedChildVisit b z last visit) Q local_sound
    pos active hU small k hk hlo hhi hn

private theorem chargeOfPrunedTree {l b D : ℕ} {fs : List ℕ} (r : Row) (factor : ℕ → ℕ)
    {B denominator : ℕ} {units : ℕ → ℕ} (costs : r.cost = fun f => unitCost B denominator (units f))
    (localOK : checkLocalPruned b D fs r factor B denominator units = true) (mers : MersenneOK r)
    (visit : ℕ → Finset ℕ → ℕ → Option ℕ)
    (childOK : ∀ k U i j, visit k U i = some j →
      let y := value k 0 U
      Composite y (factor y) ∨ Supported l y (D*2^k) (insert y (fs.toFinset \ U)))
    {i j : ℕ} (run : scanChildren b r.z r.z fs visit i = some j) :
    Supported (l+1) b D fs.toFinset := by
  apply chargeOfGuards r factor (checkLocalPruned_sound costs localOK) mers
  obtain ⟨_,_,_,_,_,floors,_,_⟩ :=
    (of_decide_eq_true localOK : PrunedGuards b D fs r factor B denominator units)
  exact scanChildren_sound visit _ childOK le_rfl (fun f hf => (floors f hf).1) run


private theorem targetOfSupported
    (initial : Supported 46 43 8388608 {5,13,17,31,43}) :
    _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨fun l b c D X => c=0 ∧ Supported l b D X, ⟨rfl, initial⟩, ?_, ?_⟩
  · intro b c D X h
    cases h.2
  · intro l b c D X h
    obtain ⟨rfl, support⟩ := h
    cases support with
    | direct hd => exact Or.inl hd
    | charge r factor guards mers child =>
      obtain ⟨he, hH, hratio, hcost, hmod, hpays, htotal⟩ := guards
      refine Or.inr ⟨r.z, r.H, r.e, r.cost, floorRate r.H,
        he, hH, hratio, le_rfl, hcost, mers, ?_, ?_, ?_, ?_⟩
      · intro j U hU
        dsimp only
        intro hj lo hi hrem
        have hj1 : j.val = 1 := by omega
        simpa only [hj1, value] using composite_sound (hmod U hU (by simpa only [hj1, value] using lo)
          (by simpa only [hj1, value] using hi) (by simpa only [hj1, value] using hrem))
      · intro k j U hU
        dsimp only
        intro hk lo hi hp hn
        have hj0 : j.val = 0 := by omega
        have hu : U.Nonempty := hn.resolve_left (by omega)
        have hprime : (value k.val 0 U).Prime := by simpa only [hj0, value] using hp
        have hv := (hpays k U hU hk (by simpa only [hj0, value] using lo)
          (by simpa only [hj0, value] using hi) hu).resolve_right (fun h => composite_sound h hprime)
        simpa only [hj0, value, Nat.cast_zero, zero_mul, zero_add] using hv
      · simpa only [scale, Nat.zero_add, Nat.cast_zero, zero_mul, zero_add] using htotal
      · intro k j U hU
        dsimp only
        intro hk lo hi hp hn
        have hj0 : j.val = 0 := by omega
        refine ⟨Nat.zero_sub _, ?_⟩
        have hv := child k U hU hk (by simpa only [hj0, value] using lo)
          (by simpa only [hj0, value] using hi) (by simpa only [hj0, value] using hp)
          (by simpa only [hj0, value] using hn)
        simpa only [hj0, value] using hv

#print axioms composite_sound
#print axioms scanCursor_sound
#print axioms smallSubsets_of_mem_powerset
#print axioms unitCost_cross
#print axioms sum_unitCost
#print axioms chargeLogSearch_eq
#print axioms chargeFastLog2_eq
#print axioms scanForceNat_eq
#print axioms payScan_eq_scanUp
#print axioms scanChildGroupAtProduct_eq
#print axioms foldedSubsets_sound
#print axioms smallSubsets_spec
#print axioms chargePayBoundary_decide
#print axioms payFromProduct_eq
#print axioms checkFoldedGroups_sound
#print axioms payScan_sound
#print axioms checkLocalPruned_sound
#print axioms scanChildren_sound
#print axioms chargeOfPrunedTree
#print axioms chargeOfGuards
#print axioms targetOfSupported

end Erdos1052ChargeCertificate

