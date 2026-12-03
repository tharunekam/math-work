import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1
def H2 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 46 43 0 8388608 {5,13,17,31,43} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1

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

private def chargeTapePart0 : Nat := 0x49235e41b8421088a6f8350842111400408888890df089a8889000092188890d12088a08890002608208a088f18000888888a1165042188421215008888908890de844a08541094000a088a0890de9541304a1094b51a088f823820988c85c9088210947e120930822820980009308888907e081e93010401013ea06311410842928ba4111132086101c4104104c0005c444481c2f0820821cc15c4445c48150a1085613940004213848c283f1b8a1c0202394000721131203c02048c744040813969205c41042128fc131111120fc6c708104205304c0008444450482c810410412ac306f6c1018306e8e2183601c0701c071bc9ba894000444449881bce013c040bd0a7000090082884f182388890939019020880cc79810830822828026000c8220279809813888b18901084290860500031d81620409c0030a888901e0829085c3280009c2158cc506a1086a1094000821a04212800116111207016112120572a040da020c39c22020b8082c8260882822a6082f180008a08b0901a865023147246056382094f18604205e011004c1d38006010c41c930c09c44498c8084412bcc1281d08d240b0a0702c0944a280a342132009204a251ca00044850c8030a24918099112120032512300449646000520160450c00084545080296209c262807704c1290a01448c49880106f08d2500617046811400308a0900192891802
private def chargeTapePart1 : Nat := 0xc4a0009249180011111132490041041d413000084219844584e226222240000428102300e73c551161112000249248eaa0888908b9000020a00835026a3a242228224a3a2222223048aa492491800249248e8e820820ce08269a1384236042a1160f8209c0827b467e01084a1784a0004485848ef8104107604c00092c8e13888c0990000431084e12800171131123c7504240b0aef8210902c408a00044855048ef844c604800092891800084816090573e109021a940002202096ba4099b514492300049248dcb888889890001249246e7f30410420413207084210dca00092491800111118122ca04104604126531eb0204081180751c0004211042e514e2810205301054ce00092491800249246e7e83084212b22111311722e6026a281020cb1c0008888b900008888c116512494359404d2fe04041e83b42aa222400068222243b490b8210940008c888922192892373e08ba8208260002c222243b462c222442de81008208223c61f21898210940030810842a2912121111620f91111111420f9111116220b20c02248425000b088c10902510a1114a108da50de13238208a12860d68e26040418b27280c480842371419080820e6098002c59c082096600051248c5d12492372c49248c0012492372c0823e80826000243222437a040ce0298083380013612112119145b010c104c2e858444482e8844444c800092
private def chargeTapePart2 : Nat := 0x91940008b88900008c8892709249239c249248c0008b888900008c8889270924924738444460c8fc09248c003249180011111192000084330882583e0820820dc61800088888990000421094322c9011111132517249248c00042108461816778889888912480102a80cc0604efc09248c00124923ac449248c001249247588924a1c90084210cca50004924600092491d6228923bfe49248eb104210e825ba62222a24ba649248eaa1249180024924600092491e27249247850924923ac4222234480849248c002908889000044108421894000421984220960f8102040810370b9c000102a4081980c09df804210a9a32bc5084210cc250002222e2477c182083a02673e0820820b698a60002222c82477c108421c16b112491d622492460009248c0088888b100012492373e108721084a000106204105433c70b0210bcaef8164104105d300051111623be03030303845914439f08421a84a0004446048e7c21085e1514000421b84250002222c28473e0502b040a059425b5050109828115b701040460103a8e0002110421728a714230d4250004a248c0009088c122a9b036c08102700022c22249c249248c00124924766c2108421b96778a09089927088b888921388888c90000421a04c584e49250c0004210c02528000848b0a02583e49248c00124923a3a51248c00124923a3a2222a224a3a223022484e108521
private def chargeTapePart3 : Nat := 0x104430001233111209f1cca1084a1ac10a10415cc0004584508218270a02141400188988990ad38890891094816e0610102700064282243595088a10948908c908907e0a88888907e0e09a1020cc6000040dc1c040811c71f810a621084a000135a04f04104c5bca1484c1098a56993010c704120c4a45848c4480001041e410413000086610842537c16042e084a6b0c3604e1094b78a0890890b788a188c2128fc2151111120fc131111720b205224204105b3000384810842b28b214bcc0603540c4069000c08501184a448444d84483f1a0412510c130e10b4870842128ca481309240602026b40b20f711d050202025440a460c210842928a418529084e513e288226410c822226400082222e4000308421a1400088889310bd2a20140280500a7d253162c846044c8000544449087141881601300068521088a448924a18002492467ac9248d7b128918002492344c2322244252041e9e04053281f222822c41f3012082084818650c210860628b2122116200014111322d004121f0414cc000544c4488b2a708a041048322617111120002004081020b31c8d8888888c107c88b0889900008b088990000a08889190b78421784262800085210848829c502080920232d9c0009088b10000a08899168020860c00a660002a226244594508461140a8d046444480005444448768854444885bc240842113ca3e421484e
private def chargeTapePart4 : Nat := 0x40a50205c1cebaa802082082818001088908910eb842170421094a3f16601478015dd014050ad43f045848448800021084210d0a0004444445c875c2c084210a4a6f8c30b021094a5bc4504444885bc2228621088a3f04485844483f1e1013c104104630ca104c10882e09459048168429094518298a0a608271800204140426104a28c413842511ca27012c10480e1306f58104b58104c000449444827c213bc21288612441120860204f39020409e380008c2b0a82500020a4280848525224c222240002822222437c4020be08209c62522e2222240008222222437c223022242520301aac06150180e5e9202308561584a000454450484a427084e10b0a40412850530414cc000820a0810a0a3e4412a821094a32c24334211944f84613282131400088920891065b4243042121452091a889104fd0212842129be084770842526005501034008138fc3842d304251f82c22224240006222222246a02222c22244a34084250842537c19842508425000c224222242de10a1c1084a32c10414e304104c000210a1c1084a32d4209541084a32812013dd04104c000213902d084a0002518525084a3f02508433084a00084445c4484c2e108421084a6f8081039c08d0204e4a4215844a084a4a40808094c0a80080903f021385a6084a3f0120404f70104c32c844d4444832df0483c104104c290118a556041309f3c41cf3c
private def chargeTapePart5 : Nat := 0x86000262c2224000422822242de179422084a44988444444844831815c109604c3e409702040c40a58e00022086a12800104300850573c10a421385256dc0409802064012e7646128421684856462822262245ce2222222c400022222284856228222245ce60c024084a5bc250c421084a3f041404610a0251f2242c422241642222232400089248c0012492373e222222c43d6622c224000222a224402224222c42f41084211062500022222c2240002222422a488a1084410dcaef84444688000924a1d67111911124b110561584250000820837880846000222222a400022222264ace10843110425962242422a488a49248c00124923c00040810207b9eb3124923acc49250c00124923acc108439116588220208808371800088888c11df1208209420309941010101010108817120f5988888890001249246e7c4444445887ac14410640413000211141122010234081c20449d008888a889100b02118421594b788a088a107c820960c050208260004a0421084a001c44444484484445c4483f04454444483f022098210c4a2c82120584084251641184214342513805d813c040813c7000a104a1084a519500902108485148242c2244146700814a040b839d75a021085050004924919d7085c10842528fca842108425000492491a01116111120fc01013d01011101a60540b201008056f01008040240a47e1c040
private def chargeTapePart6 : Nat := 0x1194520851e402b82611e4642a2410c208641384a0004584c481ac31184e1285735111312054212351202b09821884a00045c4448000a249184a311161202b06304138124c00026090ea2800111812000116111204e1311162035211234202b684442848504e0882ae0b8603c40864728003604581423519c00090a12100f05a4094c1280050c432142504e224a4240421160d808460004230224088d0ac210941e050108de1283208421158250000ce082086698002889089102b88888c09023822a40830046064196082ca80981590218182504212d82128002181120446ac210941e0421086c5000322224400089248c2b88888c102381b6a060301864910af02082588798428421086c500028222e41f20c80820a661962e2222400089248cf506c10842500089248d2c05a2085455ec49248d7b05a10842c296f0a1e1084a000288042128002d404104168c46d84444c832dc108421484a000444450482c892492300049249196f249246006a1084210940012492300222222e2410c223222400022a2262410c1098210c4a000509e0810533000161111422261819020413cc00058448448000c4504448b402198421095130b8888991130b02fc181020549c00058108421415132480e036100c063c2ea500a71d81010101189e20df0a0898910ed1089089110eb84219042139400020b809008298661f833e58208220
private def chargeTapePart7 : Nat := 0x44880422904a1094b788b090890b78a0898890b79422684210948c82610c0209c618c0825b6b02600026222a2400042222624402188421284a5a844448508d4c380842109400388888890df0b0889090b518c060301df4060308247e010205b81020e01c78043c27020826000369821204a479450842a0948c90216a0210947e042930421594780c08a0a8082c1800088a088a907809908b1000088c18900008b09091cf042970c256d210842f0a4a00044544c8f6b6041041041300011111172494084210870581804081032569ded00c060301cc406b9480011161423da1116114200011411323da11711420000842168505000222a2647b410c021515cf8a888991cf84218854500022c228473e1405c1295cf04e10b4a5000622a24473c0b26a620266a0424228245e47702a400ae602a400098a0891cf0c24305e12af21111128222821115142000111251221a231161112000191111200024924600492492300049248e7e888888990001249239fa49248c0012492373ea22242245fe0408110040ef3a28084210b1254021084216a4a000444450c8804450444485bc2165c056011072d4440501288a5a8c13044e0948c84816a02128fc0c04c0f600409c38c6091270848517404e0e4674081227000608ce6084851740280ac600a6333202a86302a0250ea82618c7c084209d00138ba02c86a0026809c5228660942
private def chargeTapePart8 : Nat := 0x18111111512266be04081020c98439be2042908961280011311141226612115121220112115121200011113121220142111122000249248da985a122022094b789a12242128000ac23384252de280421210a0009249230002222228492822222e481810b821085250002a2222647b4d08421404ae7c2108481995a9924108465000c22222467302222246040b208212a519710908a88892e70888890890000888888892e704410c4210962984083a82082678c1086210842500022c2222478c10843108425000222c222478c2302222473e2222e2224000222c222478c22e2222473e222e222400028222424000492491d0e041041cc10c13453111411124530900fb00301820069000222222624000222222424a8c222222224a8c622222424a1c2222e22248a61984c1084af68284dc040810470000408a02072810c78a6624222224a1c22222c2248a6190426084af68164105e04104c001210ac21095e3088b888900008a088891cf84380844500051248e7310b08892298421b8421280011811123c62492875184684448e7c210a981084a00045144448f182958421095cf85215842128003141111239f6a44081020591da80641084842a3c5111111223c288210a925000492491aa8041c010440cc6f82198422114000b8888890df08a089110001249246a18a04444486f8e016e051820472de13902b108a00084450
private def chargeTapePart9 : Nat := 0x11a1120002c923a461484219167292491ce524b2373e49288c0008888a924a0888b920608888c09000124a2381822222e400049287030280d068a72e0d4b9f24a246e7c4464488000464c480002c18c292b39484620b4ac04210e02128000d421084b48d12491d23211111524ab08421a0425000222a22448a6109621095ec9249230002222a248a622342478c10842e584a0004455448f18216ac212b9f084260c8a00044445c480004445848f18445c448e7c0a05069dc0b694b53111317235305286010290ebfd8444548bfc4c54488a7134fd2100c22104a010483c07c30186d280445c444880413c498104c688140a0d23cccccc844d48c0414c194130002842f20485000226c22248a611d421095e312892300049248c00124923bc610dc21096918a88a8928f1249246000924923002492491801249248c00810205d817c04e00021605810968f04210b5a128000842a58425a3c22628824a24123824204b28494491c5308a81084250002e2222478c1385860940018a90891c412892353813062109400128923402123d21094b4887c808208a623212a02c094478c215042c2800114111520f01111722000249446804210e82128fc1361112000241131216a311171211911741120fc1e740c70404281380006504a081181316f02f40904c0430138000842108e212a660842108e042a66131113420002111123323
private def chargeTapePart10 : Nat := 0xde982161821114b7a021085e42800111141122b41112811220104110146104c6f410411118813000111136121bd41412111216a311531120001131211216f091e20842428fc13111412120c7204e12890128c2121412420890416417c1300015116120570864109ca000584448815d004a2016013000122151208f098a1704a218445c4800044d44846454544448000c04104a90d3ac4445cc9250104206e24d030220843828003856109825000242222c49282222304818108430504a0004459048f644446c8000444550800092891b9f111116120002494470300609018742203dca400088888c12a30429084ac2d0f11111a240c08421086a500022222a4818222322473e22232440002622c44538a22622447849288c0012492353849250da992492300049248da98888d090d10103280af047000262262400010856d0940008a28891c409098a11a994492350c49248d4305e10a4252de828622242d21144214145d088c09000020825020da6000108ce10b4a3c045049080004460c800092c8e7e889889927e88908b92428418278349914020b60b6298000909a8908c880890820a0617422a226417416044e094002888b0905d05c148425148a046a8082318518424084312800121111721de161111421be30c8f01020491cb48888a8900012511c0c111711239f24a24600092891c9424b2300049248c0012491ce5
private def chargeTapePart11 : Nat := 0x181111121be05d04105d04c000924923000492491b53087210842537c10d421084a000604444486f9610842b094de842750ca1296f32312111216a04105c29304c0002158487094c920210842f280011111152304249248d8210888899000088888c10002888888912a88421084219161e088888a121e1249246c10924923608822222c400022222284000740819c04181107a3c2222222a48fa492491c7d11111142304249248d8201de04081021ce0028108421114df020a4b8c60262de043a4f3428040e81f808e54a2820980011308888907e04212904d28001121214221804119914244230001147112000091010bc256a6108423620250001084410bce57d2222c64247b049448c000888b092c0924923b022222c224b02492491d812492472f44444c5480004c444449704e10c0210969181010118815f03a00001023c0b8040591e5e888908b121cb0082382d8260002222622a48fa08408e0820d667f408223e082c19ec00c06145880c06a044a4000429085072bd81111161200011115123d8111811239f0242302536950090d54e78213b083095cf0466085472b21116112122b4084460b105000222242c400049250e1004250d42573e108481884a0002110521695cf84212c4232b9e111128200004104546004cd4c444c54c8c8444584848ad0212d02209500844908826494fe842a12821214000a08a08910
private def chargeTapePart12 : Nat := 0x918002492875e89488c001249239c42222226400022222284af42288224000492491ce2af50b601701701740c63e5111111520002492871184484648e7c108107124ce7844458448800044504488f6845c444c8e7c28085e1195cf0501085e328003111511239e04104d0584ccd4c69094215940000dc6523a00d91d02830000a0908a919b8660232660a0980004e1205e50000820ae094d180001c0e0703f680e9000222342473cf0842c095c30421704212940008a888911ed0338208209a673e492491800249248ec108d08891ed043408421280016111123da24924600092491801249246000924923b0449248c00924924600092492300223222247b42232222400022c22247b41d0421095cfa40820c608c673c108521228adaca118c25410abcc44444cc880004444898488f82108442904a7ac2b21c21204a60c79f30787811404e5a8ccc4844485a8a1428a10940008888c090000888b089100888888a11c28102040f40214e8042108434114000888b089100842109dc129bd1111181200011116112201084213b82537a0404fe044e9c068306266242242de323441084251f8040bb02181144a70001604220910537c9820a6102398637a2846222443244394e4084450000828ac3160980012492460009249236a6083982082118df12492460009249236a6a22222a46a0492491b53249248da98436084212800
private def chargeTapePart13 : Nat := 0x25705039843a6249246000924918016111112475084210852b2d0408421084532c46041042ac138cf60a1086a12800249248c001249246005844444491d4081020ea810270ef60445c44c8f60060301ab8060902cc520002148421795d30208608c4d2652a2222228452a108421a94a7ac3042081a8930000250083143e51d4a888888a114a8421086a429eb111117221eb249248c000888888890001249247478444444448000924923a30208901684b3f492492373e222428245e4262442a4000492491af20842a7842500023222224000222302224000222c22247b410dc21084ae7c58444448e7c15010419813000384216842573c2228c2246d2222244a4000492491af20842108e853d6d00820210d200e737cb02098c04637a0823160aa3946284098602c18600052842a294b78d3604d0d022131ca114024c28a0a19e1c80046c104614147e0a02292855e3809c000447085240946a89088999100008889130911f0888aa100008890a91000088908b124b9449230004222226492e49249180024924747892491b9f048241209080277c900049249180024924747892491b9f1111118239f04f04174134c0002808430094000421a042128001171111239f085810842a2800084380842500022e2222473e2a222228473e602082b82594673c0408136040b35076a622226626455010842a0bca00044504588dac924
private def chargeTapePart14 : Nat := 0xd11114131200011112121224601193101115c01104749106161be7010410426ccd40444445c8d4c9249236a6492491b53249248da9988888910001249246d4c1d0104104231be6010446010c131bd02027b0229520340000b021220253269501b1c06323200d25bd4270228a011410e5a890038e89006032408d23f0c60b0211146304504a820b060005086230940008b089107e1440328a0980010b088907e04c15842928c60943118441280001928071b1200c066948fc18015c0c010301086d40f0220212042b28000135f24013404d01f5f260135c6f5610842b094de8a8891890b508d8208e68e600015842330ca5a823b042228001711111223c08421684e50002c2242245c4170421390a000c5444848b885c4444488f12108421714fe8821084332800249248c001249246e1c444445887f416c10416c131bd38174104e04c5a8504448485a8c444844c8508210c8610940000a02b06188c20280ae8a8780144140816024b0538c7108e10a8441140001820810502a041c0008a9189000098910911a8108888c112b842110c32280011111520002492873f49249180011111422581249248ec08421084e63967e888888a922304210852b2d040842108a6588c2c2224400089248e3a84211046191400088888a90000888889927e8888888a92230430084262bd8161111220003111111247508421804262bd802020
private def chargeTapePart15 : Nat := 0x3020d4586198000c108890df30616042537a28462243240300c8f35a8f012a324138567094c9142b414252d4c9a508382625650e0ca28261f83630410947d02082e38082600010858c084a6f52148521094da842d0b421280002020202db0f0d4000084340884537c0820b6d84118de88a8a8890de82736702082098b785680a0212800531131121932814ca0414c131676112ff0c018001f0112ff17f612b111113423242842108c6b28005042109505000492491b243a0100140801405022e654c9010101010101013db8444611111121624460842108a262be1111112342305111111142277111113223532842108c6c280061111312000249248da98421084722800084210847228005113111258c020420102077813ce80842108508416438888888a92230888899891828888888a113b820820f01026000040814f3818302737a0408103b4205380002040a6980c18439bd51111132000249248c001249246e7c9249236a62222222849d0082082083a19f4888888991a98888888a92560421084372be9249248c00088888b11cf9249246d4c2108438114000888b889100842133027094dc04210842e294000a088a1900009888999000088889210001249246e7c1041041d0333531e0408102387c93a7711111412000020408102387d73a760180c060301856ae7f49fd1111512120001111311122461111115221f
private def chargeTapePart16 : Nat := 0xf49248c0012491801111172000f50202020202450c24924600492491d98111111424d62492871449248ede124918012492460049248c008a082083a9a289249180024924600444445c8000444445091444445cc8fa44444458800092491d19249248c00124923a3249248c00088888a922888888d11e192491dbc2492476f09248c009249230024924600492491800249230021084210d0a00044445c8f0c92492300049248e82124924600092491d04249248c00124923a0849248dcf924924735944444480004444448493589249239aca222224000108521238a000444445c491442108438095e192491800249247467401025009e48924923a33a004044e04048922492491d19249287145444444480002108421c04af0c2108430395d3020820828ae59800042109d252ba624928600008112064912a7538041004801f063e847c102482150298f5827a4912098b492492465a42113421494000421084352800111111721eb0842f0852537a222a228437a1321240940009a210900012492465a4215acc128001332111216910408140574130c20782006032e219fa912278f8120040ad3800412115209111111a200011111620c60bc2140445148180429084a0003008501094002c2130481094520104480b408bce238c811a092041a84e000381481648338c6131511220c60a541ac02c809c0001a304c801010ca06
private def chargeTapePart17 : Nat := 0x28aed388e02a82a0005584280940018898890b5089388907e08a888a107e04424060500021182d094a31820f027cb240238e2fc5308c2acb10a116401ab11e642c24410449246000924a1900111171200009472094000218980c60004b24691c260d42537a422e2437a5042241f40832240820980004211d825000222302437a108437094000421486256a649248da9820820ea118de8888c090debc21128253261704e1084a5bc2180561280016114121934c1642341316f0a945084252d2609c610a4a50b407080408938a0249230004a246000444454835406032007e725a01a46a823060ba216218638102828401e09320f581c0e0a01b05e02f49eb1135112000251246da422084382800111181239e1113422369111161229c04208a06f31eb0844e0a44537a244222e42002262a24000082382683118000888c900012591b9e084a389580924918012492460009248e5096491b9f141114200024a2460009248e509249230004924728492491b9f1142152372121141522b8284210cca0001e8104104c001444444491d42108452084afa444458448fa4a1084219940008888b0891f48421484312ba628421086450000820820aef846786108429618ae989258c00124923a08492460049248c00124923abc108421d166b0888d1000020820820e869ac22222a48a222234400022222a49ac222222a49ac108458095
private def chargeTapePart18 : Nat := 0x1094000889b091008b10a090ed1289232de4384e1284a000c4c448485a8498444883f02471c212800261311212b46211121125102d084a3f0225ac6128001111612000249446804210cca1296f085ac184a5a82108421c940008888b12018888d091cf82082083b1a758421086a500049288dcf84210e44544c0301d8d0c0305a4df01035d08106737c2e6222437c04a04a2c204a04bc14c00022223446a649248da9b422085856a049248da986c10842537c22e26240002a2422437c808c2f094b788a20890b50130c57810272d442882242d501658218262243599a146409c95a9898890959090c0907e092a88907d0738700b90a04e318840a02b28b23111332000249246c1684444486f984484885a821a042528fc11411420000a822138a00050445487ec924919fb0ac2709ca000504c4c8768506f0410cc3f0d8170040a6396a141113216a28641184251f823022440002c2222441f810851009400089b08890630233e0a8098000b0a08890708c0c00ac098000b0a089070a609a0820b2618e082602c029980004a1504c221463050232c250006c2924a040a438c620e180603028a5244a444444844844d4448da4210845528001111812201084275a4a00044490c8da478810492cc5a8cd2842428004492465a844604483f070416410573000115112420fc15bd4062952035238584504483842230581314630dc0
private def chargeTapePart19 : Nat := 0x988999000128923550302244444c04b8c02bd51c0012089991540b889111131249234024222884550222266400049248d5430a88890df5081184252560c4082b8460002a228243b42820e608261f810a821704a0005044584865ca158427094b534e1104a2292b28106504704c3f0161804110630fa0c426104a001844c448780446044800092891a47111182000045d10282773c51446e784446c891c44ca080009258dcf138a091a81088d1123924b1a470d426084a6f9c48444486f84484514859c5045108000c44ccc8aa045c488891c4c54448804087409c009ad00008544548d4013de0413ccbdc92491ce724924748c92492300049248e738209208369800124923a4649249180024924739c92491d82249248c00124923a4649248dcf9249180024923ad022232240004964700c0810a040f50270002222322480610bc2b095ed08b0a0890000a098891ed08b08a090000a089891ed288a0891cf88908c91a9980de0826000234222400059246f96444448e7c210dc256a022e2246a050c8812800259236a11488212b0210e0dc04d300031611322f708641294a00025684832a47218211216f321611200008521884a000210842c594001249239ca49250c0012492373e0ca0821246000e2222224b28222224a49d62222c248862222226400049248e21924a2373ef084213957f8421b046548e2262c2440210853
private def chargeTapePart20 : Nat := 0x500888b8891008889b890d10889b8900012492300049248da9d0888890df01360c0d50c740209a105406600049288d00924a2334404d21afe040404823216054309400288a0890ac0c8820c4098000a0de082298000a8888911e18310842537c223022400022c222437c2822e242de460405208c04825222c62242520a24c20820987e079207b1e2540692328390280948c986a3842128fc041097062300011411621d942040c10260e5bc45484885bcc4485880002168421414000a888991e338888a11cf92494352a10843229400088a8911008243c9821987e0732f80810670e2e8751dd4080885027ca288c478c10891000310888910521088b8904792591886141522057a604382321ce1104c46048002444c48898211cca500049446a70464448000b248ced1259196918212120fa111b1200024b2348e4a248d2384820cc2532e1086c6280014172229c14162200032151229c2096b094b49249232d20ba71e09800309989095b1098908912c918fa2892463ea10c205730a025123000266a40004b235a036222444c8242c43f64b2465a41201142b4c355504404184c000220a1a12945f888b990001259196924a232d222422a42022226e2416403128b8061dc3246108888c1061044808caa28b2088cc384a2382c084c928001611312000484a5088651482242c6411c242828400004a035205c9c00088b0890000
private def chargeTapePart21 : Nat := 0x8fa4924923a780821020ec67d20408f06040e93be911111723e924924748c49c444928c4944444800092491ca31111117200011111523e988c21090aa74104179d04c6d8148a241057315204d49104124c000924918001111114229e249248c00124923a4649248dcf82082082e3a664249250c000888892914f088888c90fd01031c08106bce0002d08421494ed0421084542800111211821fa08581085853f0051b3020412239da2e43025902032c41bd284e70848536c09ce8e082518001208890910950c215846728b2084210d02500022222e241642a0421088a001a04120120c0cc29021285c3094470888c889000088b089035842c085850ae096082205598228821684892830020409aa044e0844446848000445c48188485c4815c44445480009250c43124a18573483414c73000137112000121a200025a18fc1416120003143120fc1371120ba2d421084a001c444448478460444483f0150d04109630f009c30084a000854444880444444508000924a1c3b249239ca22224c487689248c000888893121d88888b91fd04211072573e109e21094d105417842500082c222431e26822242de310ea408261f8282a2224000125021084a000544444486f8c4504448689044488480009249236422822c24000622822440208208b7126818222222c400049250e0608888d11cf82055c19c0a773c090180c1fc20da
private def chargeTapePart22 : Nat := 0xf8210842e0a4a00044458508ef8210842199400088888b11cf8140a05cd0140a4b4b9e11111111200011111111255408421084342be10180c060301c9d90977c49249180024924600492492300049248c0080a0280a0280a02c9ac7a9df0421085c92bbe52111325e9020202020902eb45000c04081020789e340c8888900005e1084c32800511112125e90180c06030304407d64d00041041041d4cfe98c44444800044444460930421084210d4b03808102040e722777c89248c00124923ac649248c00924924600092491801084210843828001111111723fa084210c52577c1084210849028000842108427615f08421085a3495df042108421a9400088888b91f08888888b9000088888a91f08888888a100012492471a044444458800044444508fe80820204081667119c00042108546395df020820b009a899cf84220d4250001084220dca0004444608ef8444446080004444588ef84446048e7c92492360a086082142806644849249180008421092a12a240842108ac5000492460009248c008421a04650001086e119400124b1dd324923ba62e2224a345820d408a694822e222249481087222b9e114117234b251246e784445c448a782108421240a7f42660c24094000430404212800111191200011116121bd06480c34404e5bc8169c21094b792494300049248da984210e82537a1084210e0a00044445c
private def chargeTapePart23 : Nat := 0x4af1815010413d833be0a42109d412800384213242577c222224846a6083a820842190084210a82c28001111415239f7042609c256be082402092c1e664208230208e8ba663022222246463010d0210884540210c82108845000f06082182c18001249246c6084444588c602108421620a000444450c8f702108421c940008888b120604210874573e2222264473e2222226463010d82108ca80458444444880504c444483f04c4454823c233042179400089888b104309088a0904308889b903388888b1000088893102b8421104b1284502180e0020489c00083108463286b0ac21138a188cc8448854c42c04251460b208223e60aee8c082130600010876129bd113117215241511221bd2492860002308461a94751251230004a247108a248dcf924918002892353b2222243f022cc2436c240dc2e04e4a89648c9509888b9075144923000108c222c4a000080402011fe041fab520009249180024924755044444548000924923bba492491d071a111123db249246000d84444948c92491d23249248c0012492475503408421095edb202040c902777c04040404052204c4800010842d0a4aef892492300049248c0092492373e492491800249248e91908a08889291888908889000088888889291888888c91f0924923a462262222400049248e91888888889000088888889291842108421915f08202040818abcee
private def chargeTapePart24 : Nat := 0x8b2d0120421614000888889916584a1884a128fc104e11082f28bf04874204144c28c15c65c2045300046251830404a1538a31411251208f3111522082484218941808888c10000888aa102b92492300022222a40ae882582082d1800043608c250002c2222441f82c282240001258210940014888890df20214a0253441106840948ca888889910000888989900008890a1124a12492460000c030187407190ca6d303060417010573000084210aa05000108421434b644107304204135c8151111125c82c04081020701ec88421084320940008888b8892d1820820820af1180004210852d096ca82082a9608689ac5124943c2622230224b9e0406040405e204800022232224b4610e421084a00054444449720b04104106e35910180c060301af4072e48000410410415a03000084210a5a12d9504114a05828835591111311320001211141420000c10421c104598d0ec4444854880001181041793300011361122000124112325540842a085e500049249180104107604104d5bc45044589564213ac21084a000490444c495502208421908a00044c4444897880890204081d80cf6284444458496286508422784b43c0812604083037831c00088b8889000089888892aa048108441884b3ac401020558136a019e728421184c1134b0ec21105610acaf70444444448c842108421148a00021094210b4af9021704215
private def chargeTapePart25 : Nat := 0x22010842708a4532e1084210c82500022222e2477c422a224240002222222e488a084082083a19df02102082083a9800088888c91df0421087012b9f2492473a021084210c4a000444445c8ef82108421b95cf820c0082c02673c22222624596040811ef80aa39680a821085c5000822222a432e222282642d0150c210b8a0002580205001380081113121e0118211121be05418104174c65d0444458865c2808921314b40cb02b0c08861f54094410945000a0280a8a89002d16a0001085230b4a0002138841514a31c6010204c01a670001084450c0a404230a4614147e05024c28302ad61c5f8481095e3288f0b82710445000a226222419430422224148c03230c00e04088146a4a222414064081660510c3968104270c8a65c44504c485a0081317438138000843309425000040ab022c0877a71a86085610a0a000450444c85bc240c081184a3f0844848c8d4d601022c0892a90ebfc444444888c5c92491b980204801d40409e02888b889202888b888900012892380a082eb208260002a8222473e4242a2473cd0608e082a997f888888c9130a9089090001249237305084410bca0004444454898410415c11425cc7ecc8102059814430e5a041084e1914cb8888a09890b404240bc232800086a1084250002e22222437c9020c8082098b7842908d212968084a1894251f8242c422241f88110210b0a000444444c
private def chargeTapePart26 : Nat := 0xc311111520be24928621841084239940008888b103388888b110000888a09902b84c1086a5000242230408a10c821118a00029084234942b8438084250001404210c4a00048444548218a10c821084a3f044c444483f312030198c06030180d20009249231f8128681084a218450444c821860444881ac20166040857e70002a222c40c4422242a408a1086c12941085210c425000083902282600024a22240862622c240604232240422e22240006223240561c842228001911120006492310d040a0634981a810ac9230002223242a2492460009258c0008908b9080870108825000f084210a4a290444460823d50410810603000111116208f0a8210bca218454854800014410551042cc0004b0842251400020a2083298000988b091cf08890a19190924943000492491b21311111322583842148845297a084a10d4a0004846048804114105770c7ac4846048000445045487ac444a044800092491b9e08433090454022228622442d03094240bca0004844858840512491800249246e7d12491800249246e7e84444486f8216046c29680490642810cc3f0464444480005c44448ede8444448e7d84444c48da5010c02128002512465bc12418c904130fc04906124118c0006158c410a0a3f0128308159630bf05518105d3000411116219711151321680ad63088a3ea62084a12800249246e7821084372a011111611
private def chargeTapePart27 : Nat := 0x4211228673111121f811165121b611343121a208431284a00045c88484a827488214148c889b10900008928890950918889908e884141020c8617c2a222a4174b38421388a0002d50421280015411121a2111111820001111115222c0cc21084c537c622262400049248da987010842537c188421098a000444c548000924918002492477644484cc8e7cd84448000c4449c941045c4509250210dc258182230224400022a222481808208508299800088a8992061249236e4e222226437c232242400051248d4309488890de8b889900022491aff2592350c040958814f1c00093089910082323102098de88a908429296b249236a6492460009248da98421d04a0004464486f444468800092c8d0084290c4a6f405a42252da1140808cd696b12541120000412010b130001121172353249246d4c90c444c85acc444c482e8681028068102f4e0002108423894000888888910001249247288444444c8e7c44444588e7c0810208081e404f288104104123233e928421086459440280a0280a0280a416bca000222222e47d249248c0008888a092510888888b1000088888a11f48888888a900012492472884444444880009249239442222230473e082a02083319a9a8888891170a08908a11a81249246d4fba0180f018060181d51be0411c184d04c54c22098610aca474126204b1413000127121120fc1a4231042628f
private def chargeTapePart28 : Nat := 0x210d821281d04106804f3000116121201d1112912000112511201d043381166301909161504a05c412848f280e121425200e0c17c338b300605a0560ca300058523114a01c5144888018cc58880104c544880009448c02144923000492460208554880005108c8044a130da50182a4284014108503814000889939006100cc782600010a4217940008988a90193c810890504e422e64042a408102c8a0b380011152120213810511c154c0004508548080a24918002492310c4924615f21084250781086c121418925123000224222842a42e282240002a262242de51248cb7908888b907508888b90591249230ae0470103a411c18870205a0182705610a03228210c028084a0018130501282713161202105d04f04c3000604c2194a09c4c4988084c4dc480749248c0012491857649230862e2224000608433282b2592300049246e7892491b5311811321191607281021ce2e8b248c5d0940889000093088905d144918ba171123200053111220fc6492310d516088082118001249231f84924621844446480009258c338208211d6182282086083a98000421a04212800111711121bd0c821090250006222222450c49248da992492300049248da9842d5042129a2094210cca2f8210c8a12800249286d4c444c58800092491b531172111212a04206064130002842b484a6882189027280011621322e1116312200013
private def chargeTapePart29 : Nat := 0x84a000850444885bc2610641114861249246000924923000492491b9f411111122ffd8104104104c86c5c4444800112491ccc11113112200008421b04222800084210a421394000888890891272842188c21208b09c10510c106108cf802190421104a804a2491800041d84041300011a111230641411122ffc88041041321b02040a502140ca3800113111623e00741d0c31207463539f1131115239f18432084454024924918000d82208425000822222245ff908421084a86c210c421104a805c444444800092492373e10a4210bc253704085a4084a5218626222841cc22262a41220820a80821c260002282222a4370294082f1208260004222c4224218262622241f82282822240002262622241f84924918fc28120394104c218220dc21286b0214282a004f1c0004217842629435842a0848d286111611520000a024185250ae408c813a0a1242950427282e0428c25413000117141202869508130130274513120254492303a0b188043ce0488444dc80012a033d274064701a40009a0909012a28988900e9822185e503222224a4032d610121262908024092d02c0260002228e4000226a2403a121831281909046894001098b900c9251230002784272142b9249230ae22362404819842141400388889901392c918246810466c1300024b2304824e26403a05e404040404068001508421084a09c4445c48090
private def chargeTapePart30 : Nat := 0xa1212210944a82b8c384b826000a18c21504a28c4945048254a288c43022ae1020b460000808434e104c8000224e24410c1124210aca21833412953033073205a7204a1ac444684800092c8c35888b190900008a9909035842a085a5000492460009248ce90147950101202086088a08a900008a08a900009888a10bc8908a91086088988a1073042308685122198424114003889089105208888b90489e08609e0ac600010b82b09400056148c2428fc0a027105451cc2302224000492491d7503e40810204eef092491b9f11191122011151112201119111200024924600092491b9f11a11121be17111121be305210aca5e445085480004c445085e44b0a46128fc11111192000289246000445844800092891b9e08665084ac190504448bff20f08040843a1b111112112000111111172423111111823e10846108685984041010207b9df081040408103dcef844444608f8421084210c4a00044444588f840c0c0e840d45000092492300049248e72924923000492474889249180024923a4449248dcf8430084282b9e18641084454020b20bc082600090ac21084a804445444800092492373c0d6096082098002088888917f924924600092491ce5249246e7c92491b9ec042108425436030183b6e03018ad28042188421104a805c484444800092492373a148421085a53bc121c2608545000462262264284140de1
private def chargeTapePart31 : Nat := 0xa91328212ae0238662de642256204086396f1341111216f19021784451f81a047666d6040424818a1291010a4a2f406570192d3a0301acd2000211b42b0940008a8a08907b04470998128c5094244042928bd18466085e51223b608e7820980005a121c2111400282328421388a290448445c4822861784282800161131120ca488212858516ae084810a4a290449450828c069f2e80ca0a701a462a0250910128c569024384251484246a241461584660a0a00112031192514580505d228c44904c4825d11c5251041300024a24628c21226050002223424000222c2241f81094330940038899090001249234022224c6400049288d09b0898910df08928910b78421286651f82242c241f81104ef09462810152018129200006010a025194a860825ac618b00209088261482246c41461484aa084a001044904483142c19c210945224232a42128a368887084a23014c614a4c1300040510840104930a3112411520913441cd0410540cc00048c44544822865088274943b04a1784262800216112206b117113205711615120001431122205704718804194c000484845c8218444c454821845c44c81ac191c0ce00dd10146205560140d02142153061280011142142000113111321b804a06604904c00085c448483f04d044483b445144448000e108c2d0940008888a090bc8421984a128fc08c2958c251da226822241d
private def chargeTapePart32 : Nat := 0x48a8112441120a841111412000249248cdc020826036180008890b1185982c104c228001411121229788c21084250004924919b80843208c251f8109431084a000484584483f0616a421094718a1a8890628290263208260002384a9084a314c48c4483141814f4808138c5584210a8250004924919b80942198425000422c22241f8226a22418ae64224000492468049288d008908a89000124a2340210851128c50842778425000224262643700860dc08a0987e0890c089000090a888907e0889a889062d5810c9a01012046082733025000041010358181407000108430084c51f9222222240004924919b808421c84251f8029d00280b7d00a02a87e088889a10dc08230856b2800111113321b813c41084a5000a222224437c2c2224442ae608431084a3f0105854108120c3d821094340940008908c0907e011c300b55a04e3d9409029d0810271dc6c2222400089248d5e04210c0272a0108421506053980283d852002947e02820ec1f81304210cca0004604444800050444448d40c44445c8b042108421c9400088888c91fc090a899000124923a3c108721095ea81b4049011e7000c224224aa249448c00124923a3c108435090a000446048495442148422616a304250b02131400090a0890928f188988910000888888a923d12492474789249230002222222848f4108421086857f00820ba082b99ea889888
private def chargeTapePart33 : Nat := 0x4c3f010690452cc0001042051a4c0004444948804106a0452cc5bc36912081023800449246d40444458899046044885bc081da0082c6999000051c5041a8c00022124216940008a08a89132128923000082682083518001c182f9809800088988890001249238f251248dcf924924600092491c791231111239f086c108ca0005c444492704d044491e430480c0c0c0f450e1045048508dd821984e1095bb090888b916e8424084cf29e608124104d84c00044844d88799a208423394df042b0886a295534904190108c3f0610ac220a4a3f0081269d785187150592460009248dbb5821094a6fa44448852444604883f07940a061133a641c205705a04c954464444800092491b9e0852708d05450188441294000a888890001249236ec222228c4acc51248e3c924924600092491c7951111123501111612264b0421284a6f858444885bc81086011947e08898c105aa8888890001249234021084360947e02f02d020987b0c098890002249236524924918002492471e494491b9f04506e04110ce78210a821795b2b824084252aff119111122642460c19c1300010205904168c970445045888a092492340288085861c08c396f1151121216f04b04206b08c3f066eb0300d940304247b1889b090628821086c500022222e41f910842a0946914a1085c500034081028e48238c5084277042528b80980c064a4d2ec2830
private def chargeTapePart34 : Nat := 0x108621094a000924923a3c50842f3954b82082502283318f322888910000908b889000108a889914084212843229e624a24600092491a978c0450102140a439be020659170a4b1717416f09c6109825295504104706734c0000813e280bc024ce70d41105a12800084260bc253e2108461884a70c104b10154b1cc6e09c44444483f0c7584411945c10ec0846510c2e684000a4622410c4a248ce1bc2128861296f11811120c50e021094004888890650b088a90002249232de4b24631405790057f4070140550005882b0842518b00a421084a2904d8444828d001108008102c0e00045044548244104948104160630000854158425000282822241f85104cc084a31410c13de0411cc000220956108ca2e021220210a86515008a5820831066114e22222240004924919b83804081b80409c7e1a010844128005111111214902040b204040c638e520a041a0204c3f040102740810344e2d4104804106f3091095f806033000c069148f80812004081567148224223041220b4082302d18df1888899090cd89010ac812a640702060245a74000184a10a185000242262a4472308489105453cc040830e04687b8720e5920831023187e0c2508424794000908889310838a010a025000492491800249247518584444800112491b1011417122641511312214271121216f1191111200016111123d510621114a5bc12c10ac0
private def chargeTapePart35 : Nat := 0x111711200024a2463b49448c7688c88890001449232de262262451428222e44842c222242de50370208261ec139da128c50205d817c04e0002b0ac2128ed11c27684a3149488c62b8253842228002512462e140c1855401380024a231468222c240004222684000492460009248e849249235aa2242e442f049288cbc042c784250002ac22241da153422084a0000813d70081380013811120fc2056d084a3b4210d0211140008c0888907e042a6042128ed145111120ed03e01810204e00092491800084210dcb08892491b442492466e00603f200c060f48fc0858e09400025485821990089898a900012494348423622452e1486412800141712297315111229714111722422492466e068444483f092891800084610c42538610a061414a0000950e040a92a78e68c12a604514108c000210d8812800117113121be05304306404c5e014810c18413000384220b4252f04924600021086e12a010842a0896537010842b59400088a08a10dc0888aa9000088988990dc088b889000125123a3c49248e8f022031820a0689c22302224bc22223424bc0108561584b55c444544800092511d7c041a4704704d47854444450946c20540418823418084250c0a52f0a40821388a540a835410799022ce00010427416c130000a9e109400029ba08209060008a2222446a004881031009f0a700030856128465502222a2244a3c
private def chargeTapePart36 : Nat := 0x4800015811160c731bd1113182000062041055300041111323501111720001111162000249246e0092891a8a1111512000249446a2844485487f510420d105231a42492300049246e7c4446048000210ac2b29fd08421a1ca000210856b280004104f78428c6f42109da728002492373ec92460009248dcf924923000492460041041041074300011111723e1084210d8ae0092491b8008436084a804444454800044446487f444464486f444451080002109966214dc242409427295514411220ed02d1f870204e3b421a0461094002088a08900012492466e0210d0610947e08c0888907e0892098408261da64622241da3c0ad6e180813800114511120ed6c32cd08104c2e5e20a04104128c290884445c825884446481fe0445085bc92466f684444480009248cde92891800611111120fc24924621844c44c80011448c000461085e4288605053e0805a9408608c210864510c11842a0b0a0012180c21280017111208c82111120861010410414dd30760474162030cc1b4683042c280013311520510bc210aca0004445c80009250c43098a890001251188606124b08330852831120000d0c10940006010a4a0018444c8290460c823121784a5000592311902622410c22e83e0606aa8000c18421504a21448c498800019cb40c19c0001029e1810240e000413ac211945c128923170302222400089248cb7928918ed
private def chargeTapePart37 : Nat := 0x4544844485bc50414d005230fc11321320fc6c00c76313e8e1229c104130a04c58c00021294212a4a34044c45848000484504485bc61098310948604213045128001121171210c018a806a54380d3891f8198421084a000b408421094df188888890df04210c0262a0112111512000249248d00842116021290c1011c158164c000224042f094000988a0890be8c08258330262181084c114ca00044845c4843023085215947f84430a4e82800111431420fc084844048728c4122312320c40a0241a0850000301a4c923c4d919231028090682146218891211062250a18a2219560289aa14880821280220e612e2110e1130a22c48c45881e858444c815c28085a119400188a88903584410c461294000888b0891035be08288608a60b408288e0be0982b8126062811e40e10861584623142109a0a89017824a00a85066000109d8139400089a09901b0918a109015118b091011899a110001489181d2311612019188414b8a0544684480002190429280017111420362491801085410c4a00045045882c89250c590208e0e6600022622a410c4a246000924a188611111920001211314207f0ac22518a18444460880004014e0e51cb984216b8a6c048c450c850ae13022808138ee531221200004104107a30000410417db32c1211161220e5020c10180dce244a248c00144918000b481390a000105b15b04c00045c48
private def chargeTapePart38 : Nat := 0x2083898001088c8908602082134f187f820aa882a187e044149d0500022862841f82008164040ba067000093102082096637c238421085a52d840081038c0810c72182222a244403408421090a6f844445448000c44454488049249234022222242c40002222222842aa108451084c5218108456084a000458444480004c4444486f849c444486f849c444480004c4444486f881086c1094860890898900012492468042108456094860888c08908602084a820b03987f8461286012800111315120001121411216f08c212860521822242e2421809b811e042313800604810a82520c08a0a678290261f816942a0484049a80008184280a4a3fc46044488000584444486f8858444c80004446480009258e8f12494300049248ed588888c92a3125123a3c1084e123ca00021204486965c8898888915bd3406a20180c06034a5443c21084452fa059370238081396f08e6128425000492491800249248dcf8888b09090000889888923b888b0889000089888891cf8504085e12a011711211217d4411111216f104e6084e128fc09088090e51882286284000c42222437c49448c0012512340249248d00842a405251f82822222400028242244000492491b5015111112254151111121be311111121be0880c060311efc069218108453084a43018cc0410473000621111121be047a412c104c00048c504480008844c4488
private def chargeTapePart39 : Nat := 0x9427000226a26400049448c4340412846510a2e462240fc82e2240d608b08212260007a6088782298002089889049820820a3202600022226c24188f8281024520138a7604233902228a408465185c5116222282a40000404140405da8000108433098a3f0230852159476088898a10760621204851260c608248259800388890910523089091049a2806031192450036a2400088908b10458221280a0b2610c1220250804128a80d622c22640d61118239140006a4090a001c4848821844845c82189248dcf8438084a430160b0415cc00044604800092c8c860627084a338210ec2500022322421822c222421810a4219146804280864500049246e7c9448c0012491801111a11210c041041ecc0004446884304458548430104107830001111a210c111611210c04105106530d011411720d024923000492460044e44480001041e813000259232fa263224218083c82098001649197d2592321849250d36842108455296c249246d180c0c0cb00f0d0d1892491b46118111216f09a610842521849248c001249235f410d821090a5bc08092808080aad000092491b9f11a111216f09c21085e524a49250d3692494300049248d3686a108444296f11811120002892465bc260cc21290c2058108505218a284215146704214a0292800111431420fc50445204a5194179081090a2917011829701167146c1892119449844
private def chargeTapePart40 : Nat := 0x2d2a1224924600092492300249248eff8888898929212492460004444c44974c444444c4949044444549164924923000222222848b21084210e0b164924923000040810604088da78b2222222848b249248e92042108421c162c8888888890000888888a122c8421084362bbe128419d02041ab380004184124134c00054484488bfcc010c1a6811274c8168581088a9502148461224a0004c44448c8b7821084280b0a00044444c508d98454484488bfc454488488000504444488bfc90430dd04424c990105c0990410cc0002b0a82108ca950e1304210a4a8e40861c04d8130d4e5544c544c4800084c484885bc25088618147f8130c02813058e000410b1610940008988888900012492471e4c4444448e7c54444448d4054444c48000c4448448d40210ac2a0952a08a0988912a020953824026000123c24084a6f8460b041314b790a089110b788b0909900008a088910b7c850418228a620c34133021c0b00471f8262226a41a014942c11400210a888907e04814042b28e9184c10842b28d0024c0836a48083307164680918604481380008d211242128fc13111311200021112211217724924600092491b9e08421a04250001085810b0a7f42110473088a3fcd04888114130fc08d411242128fc0c434108c68130af081d0104551f3b012440af160413e165408d388b1161212208604128170b20c15c09002f418
private def chargeTapePart41 : Nat := 0x8a0ac9066187e088a189107e3cc063d190200620372452046308454288b0334095240c09c003c212102128a70ac630948128a444114404d053308b6c40c12813cc220118504f1415cc000444c44548218211842f294370421088332800111118205902ed020209024000a1111120a77042110ca51482224304116108423b14000b0a88900012492300049248dcf9449236a051248c001249236a02c22a244a882262244a882228642ee49250c001249232ee30b0225947e04ab0602099a819908891a802409802099320230740208a318000c4e0844221532042a0842c280014111523be11181120002592379034222473ec08421715cf82082083d19b308a08b091b3088c888913222888889000088888b19239888888b900000c06030180c07a721a4000208208208312468e62224266248b249248c0008888a9922f924918002492460049249180024924600092492300249250e2c84210842599400228888889000042108421598b17c4444445c8000444444cc491642109421234af4c2108421096650001084210948d2bd304104105d15233be249248c00088888a992398421084b12bd308421084b22800111112623d3249248c00088888a122c8421086e577c1084210dca0004444608ef8104104105d1533000084210ac472bbe1711412000449246d6c2108b012a6408422a046128000844e088252a64084e1084
private def chargeTapePart42 : Nat := 0x9601546f40603019a006d05ca4bb822b030261662de6408105780813800111711122540850f084254020900a0083018de825820d208260004085c6084a95044460448000924923000492491b9f04104107904ce7c44445448e7ec810204a890275fe2222a2245a010a9e1084a898104c5016813000094e14842540221b48109ca5bc504448885bc252282529400020823bab026000108d89084a6f82349c21494de88a450425296f2231122216f112521320001231112216f1144178c45218289e04801404940681f85090212b8a2c8924a1886111651200011143120fc0180c3e070ede07490002222304400022222a443ea10bc28104a6f84c4844c86f44c4484c800092492337a10882288ca430210b562084a3f0080a58093c480900002f0a041094df060206f960204e0000fb40c0c0c0c0d0e5204444448e5084445c48abc104106d2c131f5111721121f508424790250002224c4243ea180902084a6f950c12c305531bd084261198500010842c1b0a000445454487d42111846614de888989a90dea298a10a09462de20209e6040b661a0224422841a008c0ac9066180008c08890000102e40810ee8e0000c44204091027000c62242245e2508423804aabc31084212940030888909178888889411579888898914d02c02086c0c637a1604220b0a000544445486f4c4444d48600081020c595ac7000222224e4250
private def chargeTapePart43 : Nat := 0x64db1a49288888941092844b085e50002822a243ea50209a0b2418d208989209000090889210b6080860b62a662180840a01820c661a00610b0690302380064508138328c3845c444c8000c10884179589124923000222222c455c108428804a0004444d8486f4105e049401317d0514850491cc5bc924305d141310c0c15ca08105630ce09c61394251640a24048162826000044be3614092380008421286a5000222244e42501085a20a0a430111f38304930ce116311220ce117311200011521120ce09c613944128b22882708965116223042400049448c861249190c02940814a0508c397704668104105530001ac210842929be31113132217708c250a82528001121131221b8021c0d11a04607390c0b061098c50004084210cca000444446089c4444445089c492491800249246e7c081c404081267000190421090a6f8148704149030000b421085a5000822222846a0082083882199680421a04222a262492474c092492300049248e981821884255a0223422444c2020d808239800088b088911301a6800810214e6f82398421094000b98888912a0421086c128001111811124030842a085657ee228222440002622222473e492491800249248eac04210c42109400088a888920186014042128005131111235008661084250002e2622244a882c2222444c71842139ca5dc0810207d013800014050154b016
private def chargeTapePart44 : Nat := 0x269800090890990590808e08225860e622222c40e61084610cca000444445c8218220902161ca204220982b384a1cc44c50c481cc0a1902815f8d74800041e413000041dc108c0009248dcf92491b9f041e0104c76864444876821c84250003022243b42a22e437a6228c43001688214948619010b8a6f4a250c00124919bd116111210c1111152000084218052500007181180449c000b8888914d0b88889000010218081031d51c000441085c82bac249248c0012492394051248dcf84410842e4140008888b211d604210860a280008421b04a00044445908e7c445050c8db89249236dc822222245340820b209c998de84210b02a2800111151421bd111312421802492460004445c4932c210d021096210428086257ee10a021904a0004c45448fdc9248dcf9249180024924600092491b9f249246bb8213862500012842b614d88c88891cf88c08916802082083b19a408b889916812492373e23022245a0322224444c49248c0008a88891680c088891130421b842500022c822453426e222444c338421914de90210a5e53001085417140008a08a90de84096e82798b789289990b78ce1091c525042a2228421812842f1945904313882500022c622419c08208970e09800042114461290c11161111210c04114104ab0c00092491800249246e3c5445048e3c92491b8f02040825338e6f4444c5488690061d018a4
private def chargeTapePart45 : Nat := 0x448464800044464481b844d1881804445d0800092511874984261942d0899a902b83c8210260012222241dc1904214946706b82082e985ea088a905e8c088928f12491d1e111111520002492870584444588e7c21086842b7f249446dfc44445c800044485449394444445c9070924a1c1c289246e7c5041b8604ca2a2510c21296f4511420ed449188612f10410c2189251188608481b94301848c003839270219800128918ce2491886131116200024924621b41084450b44923000512300007b01020ce804134b0443543000132113420cf24928633c9248c430890c902b8889b1028810a0770938ff689180024b231fe4a6315e51232a81106e42c2e2591c2e2494373e49246e7c210872558249286994c24633837184ad4084468899421087253ce40c825295464918861313620002492310c382240b817b02128006511205a25118002491886c84210957f92491b9f884a4084a0009248c7e342430c250004a2463389248c4308390942e07610942bb248c2bf641a080402120009258c2b84310aca1200ab941819c1b088888b1000088888a10434c21084a50b410854a2942b81014b8f812120240c297842506c4a2460d84518480002c8204114c00244444816844464815c468488120226842b28001511115207e4111532073084c159c25000108422a9400021038023026000422a22241f84a248c7e3608e08240
private def chargeTapePart46 : Nat := 0x222862840002226626438e2222e24000622a224706222322443849288d0e0889b89000124a23438114825094c909a129025297c3fd5415446014b316145bc508144728140c3f4954914904830a904287a37218e2182318665000492c620436098a1682a0104b18c002044c881682209e850a234264000e224240ae4963218223024000494467d4b248cb785840894500082222642de4948640c210a4ca280011132321032492320659230002e2244000892466f84446c84302f085a51f8084a828a460007ac053a70149100500a5800411141237fb4104138132ff24924600092491b7f25124600092491b9f111161237f249248c00124923a6a4924918002492474d44684448e518844848bfc92491800249246e52a1084412a45281041c413000111181223524924600092491b946111112000249246e7c458504488046b085a12800411151223511174122010856a384a7d4216b4212800144131121f514114420fc11211820001211162128022c08108b5d9c000c210852c291624924600092491b9e08701088a6f821c0421280011711121be141116218024924600092491b9e086210982537c243222400022c2242437c1384223a8a5ec80410c188d3128020202021bdc4000111119212808422140c500022222c64250040e040aae70bc8206182302918a180004610a0a9290312021310e51f851248c671422a88a2
private def chargeTapePart47 : Nat := 0x8ca950215042d2b63249286d8c8114c2128001161112254141161221c131154200004904148f44c0000af808080808dd000092491cc3041dc1082339f251246e7c2208e6109400088b8891d2022bc0820a6673e082082083b18000892899000124923ada222242a4afe2222222c48ec0820820820ec6794222223047948085c1084a000445044491986484448f498484448e7c10d00410683336084c10860500042a226400022a2224000242223048484924918005111111200011111111259c08421084562cf1021c081e60409eb081c0603db00c06354d161115111200008429084302800084e10842d2cf1216111320001161111200009021084502c24184210868579262422a400049248c000888892123b1449230002822224492c49248e4b042108421994000888888b91e4842f0842a2ba411511122000249248e4b0821c84257480820be082128600010b4210a0ae90924a1ce51811111200061111123d210436084a00045844508e7c9c4204104c00044544880004454448000081037c0812e7000e02082302b98000521085c12dbb249248ec512492476ec10416c104760d13c44c4454909044c44588cd892492373e02ddfa8c9c05a02d01680b5aa69c2084213954d1021398272a01111541200008428385050000408184d809c000888d900001406036629c067e4a01084293852538e2226626438e224882400
private def chargeTapePart48 : Nat := 0xa123a4030307036f7b439551121222ff087410940008c8891898b0889118998888c114c8431085254a828222284000228c8a08e60001084e14a8a0001041041d4c0004446448e7c08102bc0c212772a08209c0a6b19c20888d09000288888892a892492475d4104107a04cef021086c12b9f249446e7c444c4d08e10155914118c00010410415c174c0002108541615d204210a82c21400088a0a911d2088888990001249247348924923000492491d7511111111256d249248eb68888888990000888888992690888888892690421b04212bbc084210866128001111171123bc08421585c574810842b0b825000108521584ae90210a029515caa54208c632aff08624084a5000282222445fe622222645b026222e2400010868509400088c10918988a9089118984c20882f2a99211115322990205a01820c11c0005616842574822232224000222e2247781085810854500022a22284778492491cc308c24085e55d21086010a4a00045845048950230a5e128001004d815e0d19d0e0ab08890001a0888917f988c08912a020aa0832190e10210cc25000222c2244a849248c0012492373e1a842109589a42b084655fe1304340952a020b0e820826000268222245fe4140832821992a04a10c42128002117111225416040af0205e9c0004290842c2a3904c04150658c834212a02d28001123152348412213231308a610
private def chargeTapePart49 : Nat := 0x71c405b64110c00092491801511115257e24928600092491d7f11651125162fa02702050244a0148a1084b280c20842a49639ac0a240818678e6a2222240000821020824d667941084211d0ae8c44444608000444445091ce61084242bc81711112200051111223ef249286000444445c8e7d58844800112491b9f417112466084a10868500024222e4794108601284ac29e8102641813e737c1085cc280004105850f30002492300049246e7f410842500049246e7c9248c00124a23aea49246004924923000492491d10086e1084aef02108438280024923aea49248c000421084332c581111162424111181200024b23778492475d421904262b9f1161112000251246e7d4444588b7c3228421280041111522df084210d8a8e448468800061085cb2a1c08421634a834210d42128001181123bc0e821095cf8550084ae0c9248dc192491cf72492460009248e7b8888b910e088a1a110090a10c025000422c2244a810a4217950e04c1628254022c018254c038f250e08a08b910e04840860128002211611225418429085854720827020b09190e02502a2209a64021a0421314000c210d8a00044444c4800092492397c108441b95d20a888890001249238e00820860d8619d20888c191d214491800249238e049248c0008888c8925f12492472f892491cbe07704104134704492471c005014050e805eb00553a41111
private def chargeTapePart50 : Nat := 0x66108465626c222224626c222224534228682437011b02b0940005010b4e5000c2622246a0083c820992a1436084250002e222244a86222a643da70b461114b788b91090001449232de85401167059d7f98210c0654e040850b194004088891cf92491800111118230a1121532253085a40a4a00054485086484468448000421204f2b9f249246e7c92491801249247638924918012492872f835084657de10cc211940016491bef81111239f0dc21088ad4090102040e93a700842198ca87044584488709248c0006084e8612c6438302622400010a82f280013115239f2181323501612112350204410d8a9c044464888702108641194000888a8891cf82083a82098001249246000924923aa2492491d7511811123ef04158104188c00050445c8ef0450445880004c44548ef10444588e7c21804c1095a82188a08918500c84030c80c07934800184210c0654e049246000104105e117321c0842a0858538e82622440002422e244e051286000814104112b30000c10414c378c8e444445c8000924a1b9508421c0ca9c00cd24040833276267104211acab6022084371140004210bc462a70a11111235008421d04a870310842a28001084210e4573e492491b9f3111112235044924600044446089c09248c00100820820dc6000108421540a8e4104160109f31c71111712000111151221c08104164474c00044454548
private def chargeTapePart51 : Nat := 0x90ad40444485880004448548f844448588e7ca2491b5006061a00204a1c00042e384242b5004111d04160c00006030180c720301ed12f842108c210c8af84104474104160cf302258421495e60108880816a04e1c0004e10ac262ba404105105a04e3000084e1584c574814042c09cae7c904174e048335011531122350249248c00088888889000042108421a16110421084372bcb04104104b0673000084210902f2be10b021185457982a22222840008222228479810c841098ad402608de111570108a0899170154c0468104c8e89c5ae08040b01c734222e222640002a22224437c1405e108ca5bca0540412d0314f0852389400124b18002491ce50e8212b9f4491b9fd84212aef0c821415701248c001248dcf9248dcf8888c10001249180024918012492460009249180111a1123cc08681094a0005c4488f31210860572a49286e54450608a2421206e5000222e8440210acc1414000890a211000090899910dc00c0a3308ebc069000110c33094b7844171083296f0c150a04b3cc53c271842d29494108e09c250002230240002085cc28006492300049246e7c81086a12800111181221c11651122012492300049246e7c9248dcf888d8910084214a12500008e0820838180008888b91f088d088900004210870586e222234473e108421b140012494373f3084211957f90888c100012494373f308421295a48
private def chargeTapePart52 : Nat := 0x151221360ac41185450002c2244400014b44119400216208c4229645112111321551113152000249286805e110483214b2044118de6293a084c251023293621641200024a247478444c448947892491d1e1111911200024944714044444c4800092491c5029d67094000a0b0900018a18891b228890990df0a0825112180008908a90aa84221054e2800088413a82529240a228412a601ca54406a4058000184c9a9a01b903090002228e40002262a42de2225024000224a22437c2282e242de120501608a508247202128001932c140124c4900bc663409c001021b0ca0009288d2e8c90890df124a1b5a2492373e1d042129be1912120006492337cc2a4242c422e822400012458619a5989b1c4860865a8620e492c6b80081e22409cdf128918002492353423022437c047a0af48082de08348809a60002e2224437c1026080b279800088b1090001289234a82085430b0a00044c4450889c4c4454c87949249180024923a1449246e7c9844c80011248da808b89912a04b5104a6f9047c3d300820e90b802c0ac2428000b02b084a0014148423195a48428084e828001311133239f04311b0573000114114239f08130194a33501117112000251246e7c21306612b500942e090856a03085411b0acd445044548cd4250b022315700102180cb02a0e000210bc282ba40c1062053339f0410630533000111613239f085c7
private def chargeTapePart53 : Nat := 0x1a1a493a08435084a00044584486fa0050047041316404b04505e2cc4e86810c053370620e4a01d50e10098380008501205c500049288c0012492373e2232240004c237563622473ea22a473c226242a466a22302400049446e78464444800058444492fcc4454c91cc210846d31400088892911cf888a89891cf2808a0860be65761c082128001111127200011112523e1084222d0ae7c94491b9e251246000446c48001844444949c92491cee02040fa0204efb8460448fb8210d421280011811123ee1611623e108421b0ca0004460448fb8458588f84215882c28001411523e124a2373c49248dcf12512300049248dcf0378808210864bb01042109ca975924756c9250e869249180164923ab649250e86924b1c561111152000249438ac49248c00924918012492460009248c00924943000492471580b6026ce8e3800249239e449248c0012491cf22492460009248e79124a18002492373e22342473c10e4212800118112350151332235021119122892496300010ec212d1eb010413813313249246e78210c4e12a1c0842b494a0009248c009249230004924600492492300049248e8212492373e492476a892491daa2492300249249180024924741092492300049248e82020820f4673c222322473ca2242445fe49246e7912491800249246d68230ad2529ed11143221ed83021c173b0c41621112282000113
private def chargeTapePart54 : Nat := 0x448e904458448e7c1041e4104c0004454448e505888448bfd04444c8ba446044880005084508ba421a18212b13041a4d0413000289246c4ca0eb04108c950107904104c0004684448951f70104104c9149248c0012491b9f2492373eb0b8812aff04cb4104c950210d8212800118111231314521122ff245a9810204e95025984212800271111225415b1c060301c0d28e5410842d2a39622212217c06941a31c0509c7e04a114825000492460009248dcf08b89890df025822c018e626c228248400011ac2508c850001085010bca00044c44548838221b421314df08215060500022622a4438224e26437c108cc149ca000488450c887014cc0411973000111111112000249248c008888888890001249246004924923000492491b9f08421086e5000222222e473c159c21210ac4cc8444508b78118106d0c1300018430104854a83085410b4a000450445488e420413415d130001131143221c0886c0948537c22824224437c2230244000e08427395a8088b88912a1289234a81091e1384a00008102180c9029ce00021085c1415d204210b82141400088b08a11d2021820c20a460001085a109cae7c2108621494000421684272b9f08429504a573c1604c608cad4044448458800044484548f8444844608e7c2110601415cf208910891a809b888890001288888914d20b0888912a046c0942729be0a15006267716
private def chargeTapePart55 : Nat := 0xe78726622228c42482e28400008b19810a6000494460009248da808950912a0889c090000890a891700218b2981192a08b988912a09430858544e6089a1414faa2492337c22482c400022223042486302240001284332b9f04107c3000249230022322248ca22422e4000492c6f849250dcfa9a4088abfcbdf020419d2296c1084a001c444489143b0842500089238ca8923728c923000492373e4086c1280011181221c0c0c50940004210e0a0009258dcfa8888911a8324918001111922701111b200011111622dd1311132000249238ca10f02500051246e50104a081267300012112623c205e0416cd19492491db224924600092491db2289438ca42224a473e2222228400049248e39884218a8573eb0701020a09d6e888b8900012511d1e249246e7c9448c00124923728208432395381248dcf910204081cc7000082082ac2647250d421280017111225448923000662224473e492460009248dcf96491c6508c21b04a000846048e9044445880009248e7292492300049247394210e025728c9246c4c22c04254a849250c0012492373e158c21515748b1088900008aa0900012911b940298312c02064000087210940005c1085858ca040f7021009c0002f820820b668ca6020820da6784082acc099ca098a891ca1140268266262222230400049250e12088888a1000124943848e264224626108c35084a000486
private def chargeTapePart56 : Nat := 0x63a4444c50821815816081071a710a1310217940010908a9043380701010a1a1208a0428220270328860002094a10a8c50ec036180cec2c4383521ac2b0852628004222211205705505a08a302f24a193324918001a961294002289091229c08eb028190e0d8d084a001544448905045848870081723599c0008928a9107124a1b8412911200027111224561116223911175221c14132421ed2494320e234244000494300049234ba230224290222868420e642684000bb028962e955e498355ec2a645064b2300008efaa60002ec4000a89c708e11cf2a271c4a435c142224000492373e62a224000492460009246004444688000924a1d3704104107734152496382a222234400022222c482b02228479822e24473c51246e78224d1a1323924b2325049250c838c110904c088c91000043a084a0006444800112464142e04eb01c0c9000322224414852224000b82085008612249646228925118002492464e89248c9d0e089000400860b209852088a9904a128a180044b18002491a325440009846bac98468709648c7fa421185a32800111152208a09ce1224a000c5c48000a248c7e042e69400145118fc1139200025919371a22129051491200047112105424282947e142b0b02600028284241f826430400051230003820ea60004b234a824e62437c24e24400051248cdf1890b0909d08b290001290d008402203a
private def chargeTapePart57 : Nat := 0x444c44832860c4448291812058128a352151209e04145405530000842140605000222622a4472222c2224514138441884a000a11056129545042109c2f2a3904105d241052300008543084272a0121411221200013111223215531511222000086a1104a0002d0882c094df2608408292462e810a423294a5bc4c4448885bc210b4814140012892300049248dc1924a235142228426440240c021108251f8268222841d2108435084a001444444800092491a0108421a84a3f0446044483f010504c108250c3a408902854015270002098e1084e51d2121021614a29415c61c10553000026869002098113800304640854428a550c610852328a4121414220970e016d8052986921ac050148444c0589c2e51151121a20002492300049246e7c92c8c0012491ad70882e0aca66544458800021098cd294211115520001111332174184290a88522aff0180c066101a4d2290924a18a54492465bc9248ce4e8210842500049246724210a82f2886111b120000c101084a001660844709465012e040ab14ace5d0330842328fc086c108425000226222244022e22222241f8582a8209419460005084210bca000444444c8ad845c844885bc4c44484885bc0812e040ab14ace5d0104bb01041300008645084452de24e2222241f825022224000282222a241b6422262a414a22a426410c0d4302082398003c2109025280024924
private def chargeTapePart58 : Nat := 0xf01084231d4af849248e9f1249246000444446490884444648f8492492300049248e62124924600092491cc4111111172000111111523e1111111222000249248e4f9249246e7c81b0421095a8042d0842709400052110429095a192c06ad0180d664301a5600102640814e0dc1d088421b8421280008561085e558224222426442218042608ca0018444844864c2c08c2218ca5bce168421094000a0888890b79850328208261f82222226400049248e4f92494373e49248dcff00820820998a124924600092491801041041047b4ce7c484445c800092491c9f08421086a56bc1084231c8b27c92492373f2820820827997f8421086812800084217054552842c2222441f8262222c417a4a248d00888d0890004b10049860238e5bc944918fc084b4084a00021384210c4a001c444444800092492337070081036c08138fc0842d0842528fc04404f04106330bd09033084250000905034021187e090a888907e0898888b105e848e08428289e41111122000249248d008888c08907e4208a0a208261940da098082098520601404212800611311120ca812111120a408da1584a2780aa16055010264e00004e0a56dc8dbc04edba013b40005630856128a348c214842628a311104e04154c244d04b55004c1cc9248c0012491a8a259231da0820ec08261da230222400051248cb7908b08907686a6084a2785c50448001
private def chargeTapePart59 : Nat := 0xa021304e53ce1086e10940008b8891f60c88891cf92891b50111511120001131111235008c210c8454ca222228c43fc1084214b4a000604444800092491b5024924600092491b9fa1111121ff111113421fe2522300022422e44ca210421a94f38441086a500022222e43ce042e040405be84722020820a8f98ff2249236a1908421094ff8208208322463ce49448c001249246d402208421a151104f020820ae63fe0bc082082b9800308888a10ff8102600bb200499ce484210c486280011a111200017111121ff504210c4a72421085c3294e488a0888900009888b8916008888a89132888888a9000088888c11600421087454ca22222a24000222226244ca1084305940004210b52539205e81020539739bb05004105e30c000e10842c294e4aa02400a8160469cdf016a380990c68e0001041041d8c00025084352800211111822392492300049248dcf92494366c1c042128001811123342492366810842172ca889314604908920c5bd0845444836c16ca0501cc21845c4880002a084e7285705a04106130000582fa60b05a40008c8890430a888b10430428084322800024c0e1020ce00045444483f03108461214000b0888910df2088888890df0888889290a10908898a900008c088900008a88891a84270208258265d049248ee112494398849250e621249246000924923b20108421206a5988108421319658
private def chargeTapePart60 : Nat := 0x226473222222228456c8c08126040a14472e81084a40a1050002244224442e8208421b84a00104444448e5092492373e22222e243ea80bc24084a5bc45c48848000504444485bc60425c14c30cc3f021284819145284210b02a28001114131120fc0c104a0480a430a5112121620a56202190214035b0d4000121114120a5480448110901223800111141420a31846b0a84510c22626a4102101b31c04d960270002a4264240d622a2e4000302224000c2822241942c0b5180569c001408254e6000492c66ec105415044c6ec9248cc688b88a10c68461b042228db25223000041581009c74a652892465bc0701e036480a14140004cc848885bc58102d46015a700050208254e600022224c43760820a82a0898dd81020648a4c7000222e28431a0903541821186d924923000222c22241b6230222414a108462a940004261c02128db2492860004485444836c46044482949250c991249180024923acc49248c00124923acd4222247d82302244c82422e6439249250c991249193278020c2e02460340a424944629494860009488cf39249198c6c040b60434e0009648c4b8435090a003104130cb6492c8c0012491b82249433ce2e222241f859246001044588863044485884c80c736241091071f810c461294000d089100028889910dd88908c10990b18888907e0b0889900002b8a09619a60000840ae09e0a4600010
private def chargeTapePart61 : Nat := 0x410414cc29084446082449258c430908d100008888b104308c0990369260c000888c11150a88a100014491800111162214208a47084a3a84c46080012c084a52de28288ee8261ae242e24158a88002a26f0a88002a2000a8a841347341514d02591cd0a48e0082dbe098003646ef151327544c9ec448675d78104c644b248c750601104e5000b821025148185208891290488909b0902592494303222264c401a6428252806116132000112812000021d38124ece03c480902d280e25022f115542400b09cc17140004c50b4a5000520564314080431120a0008604c8000105a7c1300014511120ed0a283102059340a52496314a494310c4a2300024234410c22822e40ee242c840e63484e51940010b8a10000a8898902b9de028788b06202840b1280008a088a9048af02046371404e00044944482782124c81288608621094850002e224244148a0846c1042513c1089220b0a244f2030187d1a1901acd20004450454824411551010da3086125151200004444338154c0004711821494431013609e51835822008682708ce000458544800094491886121215320861010cd30164c1dc2179027286b0c4220a0a001c444c48214210ac293140008a09889107e05024c090071451c5289090b0905284210843428001111116239f0842e084e573cb0258208232066a0108461086a50002222222c456c2622a22400022262
private def chargeTapePart62 : Nat := 0x41714a00561085842800411152206211a1112000171111203c50421788a0cc210b0226941784210cc850002222c24066492491800249248c2b84210d42228332115111200024924621892491857084610d8a0cc110105905c302f0a040a102ad29c1581011581382f2010816004b816404e001404a2c22c530231215412021211235200050104b05d3000249631222622e410ce222442de4c2318a480607aa818a5123000492373ec222a454c492460004444a4883046444831444644800092c8c62b609c082998520988c9044924943000109102604a00010c131950c000444d508314449054482b048c894824407ee71d203c07ac000888c8900012591bd524923aec49248c00124923aec1c842109600b208310267aa22302473e49646a5c9288c0012491a971921121be4c305d0493191084e31aca508248842728fc088cd084a500010909311400091309107e08423bc2518a8222c2400049448cc8889408907e04424442518a226a224418a0c618020699c44810204aab02e4e000081208808134b4e2d4061301999aa0352246284412a82828c5080469c400550538ac08ca1211651226c38e0204095627000242226a411225cc6a81d90daa1d1938ee0ca223024000222a2240ae4a246000430cc41286d11641205d31115320002492310c22a6240ae223440004c2300050328209a61f8512463f0353042128007070
private def chargeTapePart63 : Nat := 0x29cdc010204f183c94e00021304a6394dc12492300049248f04890a90892df888888c9000088889892af90888a922d12494373e2222c4246322a228244000222222e2400022222a247a82222282473e2c22226245fe5820833842826491422222400049248dcf820820821621980004210856928001111115200011111133239f24924600092491b9f084230c4832b151111112320000842f09c212a6704d3c11c15013234086c1084a0004604448bfc5844488bfcc1085672a5f0410413ab321d11111920001111723a12496373e49288c0012492373e49248dcf92491b9f2492373e492460002108438280011111823191111152319020278022061420104105a04758c00021584690950085010862500010d821084a00046044448bfc2b084226956a18210ace12a5f11111a20002492473cc444444448000924923002222222224000492491801249248dcfe008208238265fe49248c00124924600092492373e492491b9f111117122980410413ab04c8746108426894000888893910e8421611412a01084e1119253d6082082c8ea980002082a0c89a64021084e2324a7adde032800c2a4131a4c9823b410c392098bca0480842928e6083c1020594e21846c48000605480009250c001248e2d1250dcf843c094db9506000a44600096466dc984600093060009448cf904e5804a66d51000544001510011b112153604
private def chargeTapePart64 : Nat := 0x10842d09cc574249246000924a1cda24924734c92491800249248e678408358230a67e2040810204ddc380080040810205d1e4f0888a88925510210844b4165b042108421914000888888b926788888a8a124308888a9112318430094422bf10842162ca0002108421b94000421085312bf104104104175a300004104104761533e1084214a5057ae1084303965d124923ba8492460009249180111118224aa249246000444444c80004444490918c08102043f43ba124a2300049248e7c04086082360600002802802802897a0295bcc0001084270c0b2e8444c58492a870412c105928d2e844444d84918c2108445895f8888888c900004210844d595eb8421086282ba10204083720cf9b3b9f1c111d3820c1325f24944600021084e1884a00044446044800044454c44897c2509861404a8d092491800249246e7c210868109400088b888910084280a14129b808428428250000408103e409c000102066015e7403a8208208265fe49248dcf82083b0209900940820838980058210842500049248dcf88888c111a0421585a53d6226268243704100c0300da580c0ca8001249230002222222e49301084210dcafc42108421a15cfa888888917f810204081ec0ce874444644488740814e04fb00273d60408150818813800113134121eb0410410783000111191221d020408184d811c0004216ac2329f90204f013079
private def chargeTapePart65 : Nat := 0x4446048f8460444480019248dee84211dc4573ee084e7095a8125123530496460009448d00888aa9000128a19b8b810413013000249246dbc445c880009288d00c898890c989389090bc8f169c823109a09c00c47a031ae0e92c8b32480ac23294c9098a0910bc9098a8909c05e211c2500015e082619a832491b5024a235681b0c2129be101341b0c87444454494789248e8f088d8915a124b1a1d61113121be112722000084493a4a00044c4cc86e0215209f14c4e021308a6404a0004c448cc486e04604848000080974081a4c090000446c4800092c8da80429085c12b15098237882557a2222284400049248e5d12492300049248dcf8b089891a8025820d618260002422c84000222304000592300049247818444604974044454497409249180011111a2532114812000095610b0b33c4446848000446044496b066084285164c00c9e030180e14974c632492300049248f0508888a92eda88a89100000c060301b9407094da9111141525a9111131325a99880c062a018b8d69aa449248c00124923002030180c060301f9d2000444444c49824924923c4a10842108a45ba0082098216f026b0010882288425a844222a4648c61c1c1c1cace2873e49248dcf88c88891a802082084a3a3980012494300049248dcf888889a911be8102dc09b1c6011d9f827820902400996a04210842b514000208208488289e67ae
private def chargeTapePart66 : Nat := 0x4081c87000422232477c1084217a8a000210843828001111164239f111122722f95111111224d08421b04250002222224445f2222c2222430a0820920d808261ee2242e22241ee050180e20dd01a4b7888b2890b7bc18279a0989784216ac2128001114411216f7c2028a590c02c66c052c8904441bc2128f70460417173000251246d4892491b520810410793185084610cca00048445c861444455085bc21084350940008888c090c28888aa090b7ca0204c940404e44845c44c48000270842f114e714210cc412985084210e0a0004445c48768104144194c614380808a5ad5d05bc060301955c2b603a4b7889218890b784412122128f77804509540409c708424185c10940008908a88907bb8420a0210946505a3105222800511141120e11111361120bb111241520b22121115204b1115122033111713120001115121203308461904450000812b043413f38001211113205710461984450662222c224066f084e1184a09d84c4448094104905f50c000240ace6281a084250d4a000d045085bc4444548398210872512217b4041a060a800049248c001249232df108421094a29021084352889580418c0300e0009258c4888908c9073088a08a9000010f8113d584a07b890928907b88898899073042408665122492477409248ef992491800084210e8b410444458933f881020449dee8888899100012492472d4
private def chargeTapePart67 : Nat := 0x30cb75200088088225942e84a12842f28000a562304a001144c448329044944482ec444c5080004445c895444604c87384860880009248c0012491dea2492300049246e7d5c44488980ca02040ae3a2621611121859c3c0a002725e262a224000108429814001249180024918012491b9f14118230b1111822550180c060341db92f5c444dc8f5c924923000492491d311111512443111313239f24944600092491b9f08421544ac2c4444d4895484c50485340812607003027000242e22241ee2502222430a0602d020461c00030b0082644c862222444c42822842f022822824000492491978081041e41318512117121859c4041401312f11111a2000111181121851111415217894104a04130c44822090312147bbc02240aa0224e38410c104f8c304c2ec2120681084a0004444c48800092491b0b111181121ce121181200025124600092491d1d08421b84b09c445488800092891b9e4b821084a898330842121513108b08890c292494300049248d8588c08890ed014606607040ce6166c780808fc0904bc4c45444800044445488000270902f2b0b249246c2c4444d0c800081084210d0a000444445c494c4104104162034270410410580603427111131424271112132239f04104122628ce7844454848e782109443815858888899114c10898a090a68502074870204f1a8450444491a81241041c4cef809104
private def chargeTapePart68 : Nat := 0x2474c092492373e036280e4e030180d20012170421095680a28888914fa461604212a0108a60280050116dcf7a02800503ced04211c42129da0b84b0842537c170961084a001450444486f82448d21094b780a029603ab760280a83a8000888888b10000888888a1130042120421914000889088b11cf9249246000444444548c6c4444445c89809249236a0492491800249248dcf85a0208a08260000820820e8082600022228224886c222222646a04924918001111111822c5111111162260086210842529da0413c198104c00044444c493946108434095cfd021084212aff08681084254d02622e22440210a021904a0004c445c488046158501094ed04a11b021394bc84550383978383a000088889892f9124923000c222284c18492491df21611111254511611124421171121120001311111244240422484272b9f09021a8421280018430084212a260858d084212a1e09ce9084212a0109ce1484212800331311112201085654842128000a4870842129be386281641041317912414111216f114450842e290d091e408421280014128a04104180c000b1415530410413000113131111216f09024084216948684212cc210940004210b421396460888888911900889388890bc8254c4820820987e0a4e2808102040bf38d7288210b02828bb0609582367c91c430502922811604e0004d844481ac144d4900c2e
private def chargeTapePart69 : Nat := 0xcc21104250002c2222245fe6408104046870918e980210842118d854740820ac0840ae418dc023824c00820926000190082082592e1800088888912114288888c8921380f4046023051808d444023a36340008888888900009088a889000208888989000088889088928f088889898928e8421088220d0b0e82108441984250001084216042a2c27084213842e2be0084a160424280051121311200011112111524b608461384e11168e8421104410d4b0e808014150154301405a294f8044445044480004444c444909c10410490416c148c0002109021584e577c1084418842500040842a0a8212d1d084220d021096138888a8889213810204401037008f3b200b821084422950f0c2123421090a5e44c8c4444885bc0ab16a40810260e0010444444800092492373e10846108dc50002222222a473e2222222e44c0083702082114637c10d021084a000106e04104128c0005c44444886f8281b821088a0003014f200810e700022230224000492491800249248dcf8888a889168098a8889113060a51020826000262a222444c379821084a6f8c30b021088a5e4444dc4480004490444880411412e8041317910963504252de2828222442de129128084a00088cc444485bc219842111400088890889000124924738c081f2040810275fe322222245febc0c602040813ad01451111229f11811112000249248c001249
private def chargeTapePart70 : Nat := 0x4c010842108c6c2a3a04158108109724c6e030f10040812c45b9c0008888891211428888b089900008889888900004210ac220a0b47821084210dcb0104444c444480002108421086e58080821020820e2677c1084e1098262b6e0b821084422950f0c2468421090a5e410cc0410410e6310d111112142000111111122285086010842329be01ac23a030181c0a18498402578d020204020d40004b821084222984391150041045316f08438084450002230222440222282224634492491b9f41113112000249248d8d03086b0208463b4108436084a00044460448804180305504131da51604d04104c74c210ace109ca000450c444c86e02108421528a0004444464800044444548e7c444445108db8330842129400342108425295a804210842f1940008908890918d02602438082418bc882728901020409c7e088888891000042150421594001088890a900002082b04082b906370109c21084e329b8084340842219400020a278208219e630c50a921084212800020468162042b138001114111421b80a040949404114397911116112000084240854b2b9f16111122200011113112000249248dcf8c08888917f9e082082486b82658410842108c6d2a3a2111112120001111114200008421b04412a0124928600044448548e7c924923000492491d1d11111111260b11111312251d1111711242708422086252b200
private def chargeTapePart71 : Nat := 0x80d50a02040818671ae23a98a08260000306f8b4a030d2a030c00062828242f3112086582622442304241f8050612ae2a0481c2c2822241c294b860205c8138bb02947818a0409c001888a8890bcca1822180826224223042241f802c46b68ae0280a02a870820e208e098000b888890df2108b090bcd7020841c027224108a450947e00e24035b8b00691c2390426084a001a1088a1194890208243c0a4600009408208359800090888b11cf888888b913005c50842328004c804104174c640444944c85e424b0421094001408888911301e6040810204eb418d084210950f0429086012800114116121da594214842537c22244a242f2108a85084a3f0484498480004041c4104130001117111221e0c4e10842537c718c21684a5e4444450485e421106450947e088b908907e03820558b0204e001a148821094708608104212800020558a02040c53800085020842d28d704106e2c104c000445c84483f0191214104130ca626430102040a838ca01ab0e61b0180d729000898182082b986404c20842f2800112061041043300031511111121790a04a4a020411439792111112120001112114200008436084412a0111111111200008421084362c04084210870577c49248c0012492474d89249230004924918001111111125361111119240404104b08184833200cc21284250002c2242245fe600202183402180f208
private def chargeTapePart72 : Nat := 0x246e7c21a0422114fa0585304212800249248c001249239f249248c0012491cf9249246e7c0b02f402700b50001921112350151116200041111423421111172000249286d08310a0232a685280e62030186d289911c904105a31900e041104a0018444448bfc44604489a0c46044800045444489a0255a82129f4122271217912241132179132251200022141112179088b3084a000485c4487d0889488800092491b9f1291112000289246d408584448a7c444684800092891a9f084a1a04a7d0237282129da13226121791116512000115331121da249246e7c92491cf9d0421084abfc35084212a680741010c1300061111122ff18111122683811112000511111226804d24904168c618230c8211140010b88889113056c084212a1e14111512000116111122d0098210d02573a108433084a000445c444906c210a42c0960181459681200121d884280ac21294000898a0891201b4a1304232bb1118112122d01111116239f249248dcf8421084352800111111624540180c06030180c17db4c541111111724540842f084c580720102440810d3b9f505c1084255a00ec08208409913234c05781020ce804204e6920413000084ca384253b4a220c1084a6f8488944485e442114218148688c108890000c086582083298001c6123421094000888a08890bc8889088b9086888aa889000089988890fa021d650208261f
private def chargeTapePart73 : Nat := 0x19842119400048109430280011112152179111111321790d421090251c2d808302240ba38d7041081141c0c000104110180154c2ec15c4041119300048821105851902222230400020844160505176108428494a2b02108429598a0002108428494a2b04444d0882b046044488000458444887d0410cc21314000a88891000188888891a8088888b9000088888a1142888b08910fa38280842229be48c6a084652f22232222400022a2224836222a2240004a24706ca2491b9f108571140012892373e118421c15a1128923634826226400049248d8d124943684222222a4000492491d3108421c04258862c2a224836222a2640004a24706c504c448e7c924a1b425111132000249246d08081179408738001171121200028924710c4464448804081032178238000205aa2420409ce985263042629b8143a8a04104c3f04190422294000421a042628000198066019bd0b056c06670000842f084a5402502082102cac6000222222884474a222224000492491800249248dcf81c4040812e7638b82082302e197c8c00280a02824029db44a8000421084267950a829a4082124098dc1c246042109400188b088900008a0888914f92494300049248dcf88b088914f84a10cc212a0114053a5020531cdc0260279c082798001099888990dc0892088910bc81203db810284e0018708428280012c210b425000492491b42249
private def chargeTapePart74 : Nat := 0x282244370608cc308423296f09c410842d28c804025e023f0f084240000a827104e128e14004a8506580aa38c80412c308131c300004908204958138c2ec13c328308a40c000c1204250a0a32022284212aca0002408424484c517630842331c851582222664410c22230424000222c2240cc108522089a5000228222a40ba09808409e91460005084213a08515890210209669c6148228266441463222424001680c80c06033900d244844444c485e4330846109470b40822020b861ae1084610dca00010430417c150c2ec2b104416140024411042c28c811111182000104410b02828bb08421424a51581604226940028888b106408888c1000012e0c0dd060ce000845444487d080102565810218e5e44450444485e40b7023da010272de2a2482242de112b8232c62de222c2a40001085c1504a0004544c4487681341049802317911111132000249248c0012492474c04684448ec43708421095cf8c30084262ad00800eb2030180d0a95a0282222445a02a22222400022c222245a02a22222473e1505e1084a00044444484800044444444951821a8421084b06c105605f04104d00c5054444900c46044448b401e01041041322646a6006036280c1893e8222423484a5bc4c44c4485bc4504904480004c44844485bc2108436094000888a8890fa0208209b68262f2262262242de30210a0820d461902222c284176
private def chargeTapePart75 : Nat := 0xe90281008106d009ef40888891892940320208280209a31042d08426084a0002708423085c58440820c8082802600010b021304612c621c106004138130000415c104128158d188450444448800045044444480004844444444955092492300010842148605b862222a42224b5c0c4082082302798000a088888912aa08a08889100009088888892aa0821084300842596c02020202020207e4028974108421085e12cba020638102050012004f1880a3020409002240b63c3a240101010f0109368743e108421084322800111111723be084210870573e040810314181627726060606060716c4800010842c0852572684081247c08d1234ed0822084811064500022224222c450a0822320820ae600022a222a47622584210a82573e42224248468408208380218e64880c808a08280268c410b422084c1280009c21084815961d0e08308220279800042c08821304b1880813a040cd020461e8f0209e0833821026a3c2422a222224a3c1084210845328001111111125f608421084362d7b111111116257b024a10102040833a70003260820820b041aa60821094218042596c10842408586094000421084330940008888a888928f0421084a10c0b2e821084610a0a12c8c0290085020480902dcf0e88e01011010040f02335e1e53e104104105f0963000084212848a215a10421708210a0a9102408caa084a50004224
private def chargeTapePart76 : Nat := 0x54444c4480000cb0204c8124763862222422463822a242224000262222248c4082582202083398000481104210b8af84504204105d4ccefa010848118cabfc12010c1042b8c00084444608ef89249237260820dc0841866488111821148a00021104213a8e500022222686477c2262222400008c082082f28673e18c0820849bc673e108421214c52b6e111116124e51111513239308423088428956110210b82131400088a88891122050108422134a0004544448800092492373e232222245ff474380c06031200d2a2cc444444548b0808102d8081060dd1d1d008021e4e68080c01605a06a40208209a4be082600008250e6b2082218de848328541094a6e092511e281181111261e04107604130000410434410643000084233042d2e150844c08525000224822264c1e1094210d0a000444445098542181421090b80c9248c0012491801111115262402640840206e1f07852b10421116f9088a88a10000421404293140008c888890000501084312e19211161126111111911200011114112611111311342607084250862500010848109605000082083b826c222222a24c222242c2400022228224c222084250ccb7e8210c8a10940012492460004444c4498802109021234b7e8105030129304c000210bc2b280011151425f8084210d02500022222e24c06108581504b7e0104d04a05734d7c42b32041084a000
private def chargeTapePart77 : Nat := 0x4588483f0664c081cbc64090001c1088a319489046111187280011614112000111151120001111111120001111151124cb111116112442111131124420180f20032e80c06034bb10c4240842576210c821284250002e224224763602096082099cf8c088889000188889091a80432084a1094000b8890891d8d8082582082673e492491800249248dc980a0280b2d80ac380aa43c118421a04a00044445c48910445850488784504c448878292102349400211088a10de88888a110bc8408814a48a61f8222e42241f8ac0c08e6361e0481f8222c42241f8d0a462084a38421488410b8a000445c8448000454844483f09a50a8c981020c19cb781010b97815801a0000102040818cc8ee4c44444c88e4c210a1e1095221008209ef8460002226c22448810b82108c65000150421089455ea6222c222453e1084ef08425488082420f820826402031091506038301008937a0408b025ea8138000224091410008139bd104660ac2629b81115112120001131111246204104a0410e604c00021204210b4257c208a082138982677c22422628240002422426247c80880823824ae7826000208461224e12bbe084260a8852800311711120000848108e412c2f08821485657c849248e6c04410852159400088898a11f2088988a9100008908991091ab846108421698a0004444454c8ef808102047811770eb14210b822098a91
private def chargeTapePart78 : Nat := 0xda1280009421086612800111111112546111111241249f08435084212800085e1084640961905410852308cb070d64104b1010ccfb4c108422795cf8a08889091cf9208209209e98266de8c02022402027224ae8284109da11046519c2226c224000082083182402698000421604230a0a3f0210e021084a0004604444486f8158184104104c64815417c104104c0012168421084a648274842309ca5bc72410630411cc3f04109da11046519c22482222419c05705025d6010a70009088254042519417048708425148a408b28041a90210e28c22204280b0a244490020908102f0e218410c421414358208808398260001104310a0a1ac2110436094000888c0890358301012d83013810a03101028810154b4e18026394e31142b84227a825000222c8240b8c0a8c1285a15413205709cb009424106a091050901cd021255c81382f1c148c4083026111511200025124615c21085c1120a0004445444c87d030102041e41873e8222230243e8039c80c0aa50184d26f9d0102780810874e6f84488c450869410e114c04104c3f0485c444480008544444483f04c4584482ec260842e184a0004844544482ec844504482ec604c4482004d44448000a249185721218120330c8280941285e138425000222e2640002a2244400049248c2b8890c8901984210a5462800112118200012115120f71c02128ca00184448484484
private def chargeTapePart79 : Nat := 0x460d8780c8881018380c91481084ed088250002226a222419cd090c10842328a408ca10843128890b424304212800480449102080816a71222242222e41120aa0be08209800242d0842129921411214218520432084851f82622222440002222222246a1608421084253c6040ca02040811288e6f804cc010082002010262093343ce08208219264fa222222224bbe222222224000222222224bbe222222224a3c083c04082099e008888888928f0203cc1810404ef004844844548000444444484927c210842108e857c2026258190120340485b624b7808222222244fa05801020430102f8e0001d0104104104c000444444448e7c444444448e7c05017d5014050140502546fa044444448d40444444448e7c107404104104c6f86044444486f94108421085a53341104250bca5000222242c4430a18208208e9bc67200280aea80a203a802aa0e08888b1272820de08239a1908888a0910000888888b10000888890912b7024020820de6a5e492491d2f1111121124e51511151241c0416c104464c0001041bc1087300011711112432151111524231181121200011211252200014111112000181041041bc1358a1111113124e5161111124320854108941280014111141241c0843408421280008434084a12800085e108881096190888892892729249246000924923a8c2222224c49ca083702084382686410842111
private def chargeTapePart80 : Nat := 0x220fc12118120a3184212448500022224e441fe0820826820ce60001084a1089e53182490102047421c70004084211b4651fe226226241f81584c111425000822422424194d0902108c251482422a424146422a422410c23222240d610858e094000c8888890002e0204083020621c48888888c1044820821020f0610c49248c001888890a10a11249246508168104105c3000249248cb7de0820821822985204210843528910b421085a5000a0842150425146222282c41221085010bca218104d042068300011311172086121131520860c0240603018239a9000222223243d6492491800249248da8124924600092492373e222223243d7082082082a98df24211852429850243c0603018dd4e95fec084211a0abfd44444488ad04544445083f04484604800021284320940001032c08f0204e1c7e02082c8230212a60001085211042828fc60826088212946502282d8230289800102638426194000918889090b786060c081020b71cf5842108421894f58908888890000888888891a80908988890000888888891cf042108421914f5c2082082082a98df042908c29214c284630b0230947e088a0889907e0421984810940002a021820c00980020210842d094c288a088a090b78426104257140008908892918b2c61084233957f88a88889115a04250c4240947e090a8888907e4609208408228861482422c22441
private def chargeTapePart81 : Nat := 0x980004240854c2800121114421de111192000111511225411311821de113117200012111521de24924600092491b9f1181112254086e1084a0004584448951cc444487a840416c12cd318544138105618c529e209c8128c4043041a413cc0004445c4c81ae281029408d385a0414de1c1305724a246000924918862410471e104c3fc925118ffb8040850a5809c521249231fe1086850944312892310c15856529850843111ca00045c44c8634215856529852492330a22a2a430a492466146044448001444444832a044448829092c8c51924918002492310c49246614924a18002492465bc9248cc2b421085a5000492c628c92c8c43088a2110001249432c2492460001041081e0c88844445488883108822314000235408a204600049288c0012492373c49248c0008889390000422094312af9249248d7c82082082ac463d6108427324a58444451088000444488c85844a04444833858444488339045c44828c1041dc404c000454504483f04c51044800084cc444861424110311147f8208ac0ab8211800088a8a08907e2e186606582098654411210248229852090b1089051c425084810940012492463f05044c4482190108585280024944661421604613940004a188482280018041960206b9c000423a84212aaf01602c19178c4c02c05ad00889088c1102a02108585280011111322185121612120fc114111
private def chargeTapePart82 : Nat := 0x1249246e5092492373c492491800249248dcf88888888900012492474d4444444448000924923a6a4210e4210a00092492373e108435084ae789249236a0108437084a7d4444844448e78c44844448d4010410b504104c7d44458444487d410103bc08a0274fa1484260a0a0009249230021087010842500022c2222480e22c2222240002822222480e22c2222240002822222480f2222222473e26224264728223222244fa708641104a000454444489f4124105960131f50902152825000422882243ea1084c50c0a000043010c04320b87cc010d94456d5c6142120c21524a61421502045b4447000408441498a5268226a422473c8224222846600408208076011073ea2622422640002422222446602222222246602222302243eb182082982084637c1084252b8a00008102306394a04e54c10430c134870c45821205a4188a000230a42311ca3f044d844448338243882e094518209cd0a1901980004265884309467244540823094653639a184088118521188a88905190213bc251021a0c210940040888890432a182086b1660e849448c0012492310d308c211144288889b904088890c0903701012a9416a8203001025b281380008490304a3fc610c8e12800114123217f11291120ff04115678130e725123000492469cc1008b00b2d03fc9248c0012492373e108425894ef08888c100008889290ef12d82b02
private def chargeTapePart83 : Nat := 0x61111112000111111122330118210842f28003e06b810a0409d4d0b088889114d088b08889000091088889000124924722c92492373e22282222473e108481086256602222222a46602222222e490a08208348208241800088b088911f68a8888889000124924722c210c42108cae7c3308821094003889088891a8013e041010206b9d141088888a911428210842a214d900c06c1018c53a6648000205581168cb8838000410412c1848300008421205a32985020202020402f140001111161220102040810272c9cc281010781011bd820000441084b0298508421085cb280011111413220104104104b90831850410c104b8c8300008821091a329850816411c1505316f0a4230a0a2296f2410c12c84c63128136112120ce5dc062f1630ec2650ca249248dcf208908890001249246e7ae108421094df020823bea0262a60280b4980a6790c02a87e0481690612800249248c001249246e7c92492373e492491b9f0842130685000222262e430a0b408e082b18b7900a0082a1a6000222c62224000228622247da22a6222473e492491b9f249248dcfa08888890001249246e7ee108421094df0421084d128001111127218508581185452de262228642a642a242241f826a222419c1085a41844500010a423104e51f838081382119722700022622644426804320ec6043e288a81f82086610842500038208388209800
private def chargeTapePart84 : Nat := 0x1e0082402600089248d94da08210208e648a1084210cca8a04c444508000446444800092492300222a22248ca109421884a0004845848fb44484584800092511bed211151239f5241112329249248d980821084352a280410600415cc7d4454445087d421284ae280002180217714910415310441391c522c109541414a000061334b44060354a400042108e212800111261121be08449085c530a1088490b8a000445045886142132c21494b78488084e5296f024e254a02023c41640204a28020501c3800084a9084e6296f3e3cf010204c15396418c0413ca1c9313404b0433895cc000220842199400088888b111448210842829cf10421084352800111111162228041a4104108f31be086410842728000b8210842529be51111132350249248dcf9249246e5492491800249246d4092491b9f31111132000249248dcf9249246d20924923000492491b9f0d4210842537c20842108665000a222224000492491b304111112200011111112233011111115252f020408103e009df6888888c0900008888b091f68241209048278c0948001111151239f31111113233008421084322a281111111522280228083020771d14088888b91145302040810290e73c4444445c80014c444448000844444488cc04444445c88a04444445488a010680410413cc0002f08421098a6f9668104104a30000265020202026a254000
private def chargeTapePart85 : Nat := 0x289193408421724a00021084342940012512373c49248dcf00c4a050180f90930a1084210d4a000444445088a01101041aca3185111118221850180c06e14917c3e92a64224482425049248c941251230002822864000108421a940008888b90c2924a232a649248ca98888c10518888a19100012492464d20444844832aa108841094520888b89051b40841342026000222a2241462a224240012820a418460004a246338460848219e109c410940012892319c22a222410c51248c430988b10000422485e500022282c430ac09821494b2048151ca52a62a622840007b1d80c06932f945254c610a0a42949a12491800249236a049246e7cc4444c800092491b9f249246d1c92491800249246e7c350842129be24924600092491b30a8421084a73c924923000492491b30087010842537c037780c06037d82526c96d08421280005a04105b04c000924923660222e22240002462222400049248e4592492373e2228222473e1084810c8acc044444548cc04444445080004444444c926444604488fb46444444922d12491c8b04106e0411cce7c6844448001c4484448d4050444488a687c8104104231be511115121b20204081396ce0004444e0861421084d20940008889b890c2b42120541296402044ad3a4cb1c9a00a1200a580e493b0ea22c116302d226000410429314a4d021684214940012892373e8222228466
private def chargeTapePart86 : Nat := 0x2129a20d00c6c87579c406930408851a0c20989401200681a0270000286a27a9a02c3802a8000842405a1298511315312182081e0226317e0241281502692202580241190dc21084a002044444873c107404104130000cc210842537c49246e7c1e8104131be24928600092491d04249248c00124924776c21084210c4b41008102040939670f294210846d094b294210b46611613810101011d87538320000421289e12bb978422098256a082222c244e6c820822b6098d9020826d2098c2ba4820a2098000120040a28c04e000949f041041300035111112254184260b425364f50180c76bd0180d2590211a426514a2088b989000030219a915804e00021510290948c942158ca309400088ab0900008a2891e3056e0842573e0606cd0e060a800014b021084ae7ce250405c0104773a31c082aa20980008c08890000a9888920e85814401010d1f06a20e8421904232800111111825b131111132504111611124530ace1088a12c1d3c02110c2578c500404047c5e864286ce49250c0002083a82098000103240816204efbc2c085052bde0b02141425000a2264247bc242264a400049250ddc8208248c83a672a70209233c60001084622c0ad20444468800044444dc8a645444448000c4488448e7c2108474094000421104ec0958509890a089129a0c20a0a128fc4c278710130862494464a04446c80004445c86149
private def chargeTapePart87 : Nat := 0x48d43023d208240260000940a60ba6000222228248e6492460002208c21896399249438e6108421a84ae7c114704106908c00048446048ee44444c548000444484c9410a2491c6608104104ab8cc307008461094df2121584250000a40ac0a409800088d0900008b8890df0561684a68912491800249246e7c92491b9f1b7c082041c21c0012492460009249236ce2a2242473e262226446ce1b0421084a9514444444895081084330940008888a09139a08888890001249246e7c92492373e0d8082092098df047208481280011141112000249248d4d04730842129be171112121be38521120253441104d3084a000444dc44861420464813153144121171200024a2468042122581298504a3c17c1300012316122010204aa0030809c000918b08910086a30842128000d821084a001c4444448d2444444648c3008102040c502ccf3944444444c96744444450c80004444484495c421086a1084a000445c4444945810540410c274d410260842b0a4b3948c44444924c5844c488e7c92492373e492491b9f1111116230c08839084b198924923000492491d4d2512471982118601084a000445c4448e90924923a080823e2082673e222a222473ef0882109caa6851c138178131b2085018042500015042f084a0004c450448e7c3041cc1041325404144190104c8044c544448804212182d094000910a889100886133c
private def chargeTapePart88 : Nat := 0x92491b941511212000449246ca460444448950d0416c105331f5112161221850844179425000222c422423224224e24000422628241fe22c242417410b846184a000458488482e8a24918ba0560a304c000445448800045484484640808ea40bc09046492491800249246cac92491b2b111541216f112521211908ea2084a2e821c046128000c426104a329620b84128ba84154204130a41416120a32892460009248e4992491b9f2892350c522460009248d43088ba90c102082cc26000222ae430a228a64304222e6400010983329852494330a49446464124159c04c000210d82128001117112286251246a1849844487d44858448000944919f509029584a6144684482e8444c5c80004508508464089c098881490000210cc213140008a888912498908b0921389088b09000124a2384e49448dcf14492350c266222400049248d4308210b925304082082cc2600010842a694c2888a2990c104210c16500049248dcf92492300049248dcf88a8889000124923534208421b94c28888b210c108989b1094090a12108c88c889105d0541808a28c2178447280016121320ca4882b090a2e9c14842428a41315220a30a42b09425000822a2424174c09c21184a2904c5444828c41185c81140004230b0e128fd1281112000251246a1ac40842129cf20433084250002262222450c091902082098df14c09a0020112a18a2
private def chargeTapePart89 : Nat := 0x31fe49288c000408631208919800088908a9908000c0603191bda483480008461328e537a0420c04482045083240442e0244f943800128243848532459e21060e298b7820820e6218000888b8915a125123568224e2243ea108493084a000211b021594fa84487846129bd112161200024a2467d4220a1c109400089a88890de8888a08a107f818283900101e4a04884621ac262800111131220fd0844370505000222282441fb0841100822926148108c21154a2240d5e40531c053e06911d400141304e31142d04210e8250010622224000120421904a000d844444895084445c486c808102840d6027250222e6240001020b64ac09800042a2052129190902361c25000226286241fa2c244241742223440001084372a282496345010150049ce000924600021d8425498512468ac208279320ce7c92491b9f2c92300089246ca421884292a2b24923000030180c0603f826060888b9206124b1b9f64923652083a82102649828222c445023622417451246e7d9248d2a12591985111832000259232320820820ee6a8e51248dcfa88888912a05e10b0252de11a0830166000622c4242322302641742224e2400022628241fe1084210dca0004444460921444c4c448e784c44c4480001041041d4130001111a123a40842198425000222e224748222232240002222e247481086e1095cf82082d82e180004215858573c4
private def chargeTapePart90 : Nat := 0x65041501305a09f041442085300068427084450b41085417140008a2908902b810eb5822c87842024042f0a425000492460009248dcf8421260a7ac4446880009248dcf92491b9f2492373e10843929eb1111721eb16124121bd4134220001145121850413010de30c00092491800041041d8208c930210b8213951584210c105000222c228445610a08c090a7f425104eb194f580c063f7d80d381f49bd1181420002494373e49248c0002082103b994400c0300d6480c8ea92608b0989126124924600092491c7e04104107732c30419c1401324c111171200011151622342492300049250dcf92492373e0408103e009c00010205a81847468109823794f5846c084e329bd2492864016280c2a4890728d25964124224214e08465a9400010e31a813c54e3f4089020718f3a7308421086e5000222223247cc08208808ccaa67c2030180d742248a252ee492c8c0012491cad0204081f00409e56888c088925688988b092398461096857c2242324000222a22400049248e568228208254e67c222224e47c2108433196398421086632c7304104132e33e6087410940008888a31000124923b3249248c00888889192398c888911e3843a08425000190421190af1d90410436ccee4050140501574111214494ee4210a848395dc8424086c50004964600094491b9e08c2109605590222866244e648228ef821987f92512
private def chargeTapePart91 : Nat := 0x6b6a821084a5bc3008080bb5028d1249196f24923003c820820826000492460044446c821844544480009249198d21119120ce24a2319d20842909400125118ce11418208603dc0810204e3f09508421280071111121be2892466357810324081398d251246634249842128fc12431084a33845c4444800045044448804280bc2128ce04107604104c000460444483f041405e10946712512319cb46012a040ad380021211520a308c21c9435a08b08900012892331a030a80c9e03c9247e04240c42628fc04505805e04c3a88d630300c06030210d20004c4445880000b1022808176700010e0210940008b088916d8a0888a916710888899134ba0820820ac318df00d42331480c06f34800041a4d041300015121122ff412111522ce60821085654d249248d8e08888b9910081028408b02d0c1ca9048120601280034164150104c5bc504c44485bcb04554144130001131311216f084408e031009538fc184616048128fc084250996515810b841384a000150204a04c40c32901084812a0a2b188302340811ea0e290448548c828d90411c104834c000448448c82b044c44d48218484548c82180e102724c0e5b51a400089189210430890a09104308410c443286b0aa2401d5f05433505c08821b88a00044460481ac300ac250b8041c602b429c0004d8288209860b8a809b600c19c2c8441086e228001111171206b
private def chargeTapePart92 : Nat := 0x4c0006b08585000a222a49ca0408103e4f6289248c0012491d8a6111424c7086e1216188a58040af2e04e0012108525096728421086812800111116125a8249248c0012492476a02108472096931249246000924923b14c08428204b31c210842b51400088a899125e01036c08d0c28f0c454454490b844644488058120421514c2063e65f010272de10b981094000aa08890df148a08427296f11641112000141311121d3020408bd604e000a5294a52b9f249246e7c104107904c8044446448804106050104531d30bc21584a001844544878c5450444874c494844800066104218948b05e0781e0e9b35d28000208209d61800042109c2f2b2502040841a073813ac405604104105e3000141111320000cc21084c54fa622222444fa2222228458a8084210858533420b8810a0a000d41c1008080955850ac8444444d08ac808188440814c7000123c2108ca000984444448bfcc44444548ac81a8104108130c8789208821094001888888917f86e1084212a1e20681084250003022222443c90854108465402148c21094c52de2845020820ca60002422222e42043084210a545204548421414a338b30158914c2191c036c89096030fa4000b0908904844233046510cf11022208a215b810238e812e700049448c6204255850510c2462a4410c2184a2784a1d44168521286b1111352000249286218928918861119122
private def chargeTapePart93 : Nat := 0x1114000c08888910f056170421280048541084232a01022408102049de3916107041041599300011417120001214111216f184c108a01290d084c20862500022322224000222a222443c2e62222437c618561084852de242c42240002282222442de242222c2421a20a03009400098a88890b788a0b89000090a08990b78c26084218148b088888a116284a10842f2800211111622b24111113226842040c10204098396f24a24600092491b9f311118220104105f20144c5bc4460844800024a0461094000d81104214157f9888888a9159288988891cf842108621094000888b0891f69249246e7c0d804040810664e8782b0842e0940024210ac2119500842918425194b784261043328001051108425000262a222443c371821084a6f84604444800092491800111113125a8249248ef80430084a12cbc04105c04174130001141141242e04107904104c87845444448878cc5409980808091d05bc485c844800030014eb0ec0501405a454458088824080809b57d0434213042189400089888b90cd160a041890344eac8c445c48000210d8212800118111253512111820002492876dc5444489610907104108d4d4210e421280011811125350450750413000121f501027b425124768446444494d414db041301351e249447180444444c8ac8270c8212800251246e7c270d0212a012115112201249246e7060591190
private def chargeTapePart94 : Nat := 0x8ca2492469a492491800249248c00124923a4a49249180024924749445444508e789249233bce2222243a649248c00124924677806030180c06e5832481042508430280008c210a96520428a22400066222242de0ec08208860012222224308226e240004a248cb789088b9081043808425000222222e4000222222845642a2222242de04081e80429c000888c08900012512384e2242228473e22c222242de2430224000228222242de1284210c4a408610842e4146b85210b88515a0820820caa98000421085c828d704164105630c33825802646e279804c795217b46209a0991062300065b3300c9c2a48a413312120c4025d5010290a1c0005a8084e50003020b60b06000222a2a41f816a0213946b2a0889906b040205e8102e0e00021584215147e02882082d9e61ae0828820b6798000c210843528000c901084a6f8c84444486f83010204401d27204222225042040d00a02bfa0280ae92800042c0842b28fc08040817c05c9c0004215842a28fc020510102dcf9c6b84e10856628d714111152000311111322691111118226912111172000211111522b224a24600092491b9e41111132268404210844c299a1171142000151113322ff384410902c2ab224924600022184219156204210844b39534988b889100889088a90c3118a889000089088a90cd0ce8240209e65fe622222445fe1b8421088a87881a042
private def chargeTapePart95 : Nat := 0xde040823c6511181112000111112112575114111124650a040ef02040823c6511181111200011411111246509421804257da182896b82082673c1484e5084a00070450c60419ccb104450c448000444c8448e7d6118861094abfc4444446089a4210864109ca8049c484448c7006030180c0604f624000421084342c7451111152465285e32842563826222224638208435084a7d476c10420414cc001444444508914210842e098a804210ad41090a7d4050251802d6a5640501547d4270a521084a7d4a04134c05804c6f44c44484886189d100053ad3a14c9d015400044cc448485bc2320602084a3f023205e1104a0004858444483f0304b0420cb48830d7090e11894128ac01203d04131653110c40000410d008164a3000088e10854428d7088a90850328ce090e110d22114560ca10b082194488d020460c7478e1d02108705000262226400058c08208349800088888c11590888889915922492300049248dcf088c0891008890a0890de811acc08702bce3f292032980c16032524521249231f822c22241f81604216140005a1085a12800151115121bd311131321b1084412064522e30ac2209ca3f0a24918fc884a10848500049248c7e3824084241940012492463f0c444c8882182108aa2286e04404119f3cc000444449c8000210ac42490a1b810660c32c6305912191200001b74060359991200181085462
private def chargeTapePart96 : Nat := 0x28ac11113420ac0208084322a801380011311212000249248cc9090888b906b88210944e094560421098ae28910c42109c65000c0844340845148222c42241222222324564108421a957708888d10000421085112800111111722b2111112322b22492300049246e7c444454800092491b1124924600092491b9f249246e7ec10842229e32492460000810207581187000108661088a6f42f088a728ce08421a0ca000210bc412947e042b0882d28ea10135808140c33849044c8338d010204d017e14e548114210106d3269111124521860144f65c08040057dd4804490842b0950094082098c02618dc088890a910a902083782302600022262a2437a60a0820980b860002322222400048264224000492491b501118111221e1151111221e121121421bd11111214215208601104a128fc04204a06814c00021205e2094a3f0118154305a04c3a80808b40ac85c0903f0485c44483f021815410c168c0004504454483a82540425494560425504282800084211506128000604084701c8814671f808212a1a6402098750a0889210001088890890de842110861a148102084d82202c187e020803c0a84fb007827e2515151b9da0002140422484c51d408809a1182aa098000107821db784011b20671c0aa4027021980008b108890000a088888917f94410882179534b4210842151522814029b002e120280aa7da14081
private def chargeTapePart97 : Nat := 0xc0980009088c0907f820b85029980002b1009e7826324622222a40002222226461422222284614492491b0a08421585450002222a2846ac492491b9f28421086256ac492491b565111112350249246e7c92491b9f249248c001249246c2892492300022a2a22400028282247c4a22a22473f209421088ad40924923614492491b0ab04210844537c30242224000822222245fe230222244a830242224000822222245fe10852d08485000109d610848577809892c082319d208c0888912a0501884212a0102025f0277041e40000a82c08cae9014c160704704c0010150c23095d2143008421280011111111200011111111256d02040f5020409dd2088c88891cf8103d80810404e950924923000492491800249248c008888888910000888888892920661084212be2084e1704212800131611123a4249248dcf8a88888912a04e10b8212800284300842500022c222244a813842d084a804c4544448805204604c30b31771a4221242428fc28421285a5168222430410c082d2260c60ae080ab380999c0005260aca16410635c13000d68150306c0300c508524944621844464481ac18040b4796e04485c11751205c0428c15c13000085c1484a171a541381305a5608e026670ae180521194003421384650ae2a682240aa64c2224091760180c1803392400124918ea2492460002108441a140008888b8907508210852e
private def chargeTapePart98 : Nat := 0x8b089062088c0889000208888990001249246770104184105730fc116111420fc04505106008c00041385a109467090a20906204250a5412800112144120c412133120c41c134e6c1308608c75094358421087050002222e241f80820a21c60986204410a20500022262c2418822428a41681084a14b0a000444851482d04484d082d0118135848c21830a022e88f386b11172206b0844a0b4a000450548180498844812018102cd09718700010a8e51942c84210c165000a2222a240004924919b8211611120fc2512463f04458444c800092492373c5cbf85c06030180d2915c4444448914604448491943308421288a000c4444449194c4c44448e52b04b0410413000249248dcf04210cc212a0119041804451f82228222441f808240208369848846ae032b00c162d48a4784810844428a41211118209124a246000230942179400089088b10430888a9903a02202082fac600022222a640e940208259060b4492860000808085a8414f103fc09b408092505000037084212800249246e7c3808421280051111122545842141ca5dc844544883fc928918ff2494300049250ca40821086c5168492c62d09488c000a088a10000112980814c98e0002240428414dc8988998890dc902121081594a112492300049248dab125918000410b704332011119111200008561085653fa2222442a40002224442642842825022c
private def chargeTapePart99 : Nat := 0x248c4312492300049248c43124a2300049248c4308888c9031021be0b260b810842198ca00044445c88188216842b1142e0b08a8902e0421160a000081260445e380011211920d7130410aca3391250c6704a7594a0009488ca9b9099108892492373e1087010950083a8210209800308888917f8c088891371c2190425402c22222400049248dcf8102054019e737a04881ac4409c0010312042537c160c21614de8d611856500022a2224000262282464c4084350953a010204081ec7000108421a953a2088a091370888b09000124a234e810d8a1094df08a88a9000098889913710330902537c0b408a0b4637aa2222a437a158503314002427184a52dec284241be030a9b0440e33391200044c44d482c4924a18b151f14204130006492312049250c430888b903a830021346000148561384a0010544c481640b28028158405480068421484450ae0820a461c698258581228412848084b1084a000449c4481218348441283c04116f1013000084250ad0128001112143120c4112133120c43c110120119a3000111212620891121321200012121152086111811206208447604e5000226a2640c0222524000222e2240d622a2e40c0108e8428001111a1200011116120c424a2318814285ce14e218451c48218446844800044584483f2214842128ca05e0410415cc001444445086f8544844885bca1884211147e09
private def chargeTapePart100 : Nat := 0x8815c5444c80000a30206a84380038421784a6f434090412919111632000111324219a249430004a286688419048529190ac230b0a4588dc444800005016415e0050bc0550000b505084251be22262c240002248262434462224224000492491b9e041d8104104c6f821c8421094000c8888890df0ad82082d82637a708521384a6882114c240948c8c8072e3180c640349110b8a208c25222845ab360430138fc0d12db04204c2e8c9444482e8214844f280008c21a04a00084604486f8105804160a31bd029c081029d61cd782902082928600022a222400051248da810b88889143380be08209943010207d0102700022e2224450c1304210c0a8585104448000240cc21280021711122961341112286249246a18413842189400090888a910b0d18208209e637c808421424a6bc2c08c2639400103508421280033111112000171111120001311111239f249248dcf924924600084444c480004444914912984444448bfc92492373e3022222443c40083c80408138001191111221e0ac216842540215042c084a00104544448805044c48c85bc272842b28d75863810463013000131113120b121119120752492460002138461608a00044c44504835c48444c4835c8c444848218924918860842c138a15c21a846228480417435c130000b421588a00021087650002223240c57880a1280a5e80a0c28521249231f849
private def chargeTapePart101 : Nat := 0x4af3142b842f0b0a001b8102040a92e700049288c5604217206510c23622419c2222324364222232422e30340209c619c59246338a10843228001111262128111135200024928690ce1984250002a222246a049250d67020e8082398ed0c888910ed014e04d3b380011911200016141121da120250aca618c4851086189248dcf9249236ea49646000446044800092891a012492866c8548444800045cc44800045484486f9e718421094b214410858529520814c106330001118112000111511221e11411721d6045046070312810444095a522e0be1024029987e01560411d02b8e00121098215146b888a30890000209490209879867040907020ac6185609188a19056288a9381011e1086a000090899090560c2128da510207119020409c523890889052510889044098889900012492310c2223440dc22224e40001084e32a0a1b8219082628591c12000848d819250c001248dcfcc02200a93aafb603311341122491985249632020845820de6202168944280028a232de512465bc844454840492c8c59090b08900012892330a2c2a224000108c34084a000484604486142270561094b7894140425296f384a1085a525008609930e61640821986ba1180008891b09059124a23164d08c67088a000928918b20630415cc001844504815c4454d0812c2b09142284811211632000111114220748882128ca1684584c
private def chargeTapePart102 : Nat := 0x4168c694601026409802e4e0004484844c8694118205705610c3f04450450483f02123c240945180db0033600ccc0f1ca4002841284a1194653c24084811145209309089051a502292811204d9c0008a088990518d6118502288628441248a1b82808e4505e2e2a24000a282240784b2460003710421280091111205a249630ae9020d409800088c08900008b08890240d027c0d13800131171202f065743a040998520024444c81689450c2b80f0d00e03b9aa19c08208416a642c512460009248e87124943a4c2a22e485c06b81028409c000888c0890000686084212800249248e87020ac083082685c2622a22485d022622478c1b04211150f0c08889000288888910f218153810106a08cb4a10aca338282b02128000854d084a000510c4483f0a23382128ba13251120ba80ce10944815610912510c4223040eae09022098a000924918d724924621ba00c0c0c3501689258c2b88d0910240461b08a0018108cc1294001251231884a248c430628a0d821831088c0903108217a4a15c21095e628001126320591113720000842608625000222622e416449250c5903340c1cc1c710c22426e4102492862044444dc8000924a1881984223142d01020409db670002222704164492c62ca84444800092466e423904232800271121211258421134a3fc45845483f0504450483f04508425794591088929059124a188608
private def chargeTapePart103 : Nat := 0x450800092491b47249248c001249239be49248dcf8435084256a0d38c21095750e61084222a54072041047325424924600092491b9f0d021084454a89020820ac898f992492300049248da08360208211a637c1d981020413e39a5384210a50534a22242a400010a0217940004a10a82a29b810c21305e534a2224288434a1088212c4a4a1530104105a31a518d04130174c000844844c86940a402040815898e0005c44448000c4444448d4092491b9f1111117223b11411142000249248da4098888890001249246e7c21a0421095a834c3084212aea1cc21084232a540710410411cc950924923000492491b9f0d021084212a5444104104159131f30cc21084a5000e08421090856a010842108e4547642222264000492491b0a0358081020429a39be211511220001131111229a022ea01020419939be0ecc08102041be39a5384210852829a50600412014cc000114104905548c0001041e41041325404c041a8104c000810bc21084a950924923000492491b9f085410842d2a3b08501085e5000128421505453701090e10bca00011490414c14cc6e043084260bca694444485108694f8102200812704e4a0450504883f10444508000924a19a5111912200011161120fc38b7160e201601603042060004111113216f2512463f0108164105810c000450a861098a00084c4444885bc124304306218c3fd50412c10
private def chargeTapePart104 : Nat := 0x94384e49250c00124a1c27118122394b4c04304cbfc92c8d57a088b900012511aaf08836090a3f01101d8130001119120fc11511320fc194210cca0008108425714941249239ca492460009248dcf820f2084099cf125918002512373e1186c1095cf08a08991ce842240625364108821628a46c4845c448000404130106732231111162464084210e0ad3c8445448abc5c44444800104444448d4044445c4800044450448abc2109032094f5924a2300049288d5788888a900012492300049248dcf90908a915792494355f22224243b64422e2400049288d578421090332800111121721eb1111111520001111113240d09c210860573e492491b9f7c104405404c6f821084b42800111127220108422485653d61084460c4a65022088c189400088898b90ca02b0430281a629c382702094e980018888b1000124a2355e2225024402100e8020469e1392892373e262a22400049248dcf842112225364262224a42504501a2412038f240009888b10940481785051f830a421314a3f04c45c882cc246842928000413810819cc00044644448001c444448000924919b82111152000249246b3c924919b808421a84a3f0445844483f02109661280011127120fc70423504a389a111c2109465089888b9059829825040b860008084810aca2cd81184214945209288a10518c08890002249236a049246e7c44445c88ec450
private def chargeTapePart105 : Nat := 0x141113216fd8104104230a403e00810471100f208208460010222224149622224110222342400049288c4312492310c7d7b80cfa0301a40038a0890440501106051020408162b809a38000842a484a51f82282822441f8182504482e0a616624242a24167022224000492466e0446c483f045844483f20448480009248cdc088d8907e08b088907e202209c652800249248cca06a130425000e22422437c2a224442de09610358261f8422c22241f822622e416610842c0b8a000444545487ac188e80c0158f01408500068421484253b622234240002222c243eac8081340408f3e737c08e08281e9980000dee4e0300d5a9000b91d81006823d80d276c604130c04c3cc6e0448844d0857cc4445488c28081020740b0673ea23022244000282222245fe5874820821992a36c82082084648a118681084a0008604448e9036084212b94249246e506844448951204104194132010bc24204852de10982168ca0004c4454487d498444c486f8c54484485bc45848888000504444485bc60426035c108c3f021284a17145984210b5a12800111155120fc1114141120fc104250942e28b3112121520b36411c11814843000121214120b3027c02532c40006114320e261311220ca1111152000249286e7d8444448d40210d821280011161122afc8421084ae504445c48abc92891aaf1212162194111a12000111119200024
private def chargeTapePart106 : Nat := 0x222e44166496462cc21186a5000492c6abc9250d579249233298c8810a04e3889249196f1111720b38d814060301b4922909258c598421a90a2189258c94124919f53111152128249232504a248c001249233eb31842109465642108425148222e24146e020b808860004b24628c21805850002c282410c057bc0244e0014584883395444488328210aca8280008421d94000888c10d2888a1190ca04a13a4c529c226846400049250cb092c9180004f40174d0b8a2870b892c7498844d48e7c80410b232ae2496355c1086a429f5249233ea085986106619c1c882128009111120e209821490e500010a4219140008988b10d288888c9000124918002492372822222c455c222232447622232473ec9246e509248dcf8103340815873ea061017004e001614842629ea1211423219417111320ce084211b16500049250c0012492353422222a4364e084415154d08888c10d908888b909408888a2108d820820b65a660002222a484328120404f86e2a4e82de040aa32046aa394e094211994525010842b2a0a000210843a280011111821a511114232194084a13a4c529c226422c400049250d57098889900012492353410c421494b788888a900008889390f988888c90d90208208bb1800382108545534222230436422822e42502422248425022622c400049250c944061084c51c4270421290a33904458482cc928918
private def chargeTapePart107 : Nat := 0x111572074085a6394000888c10001258c3b944a18571219200024b1a698491cc608629095cf1248ee98888c123d9258dcf81011108e421613088a11202248c0012491b9e08421c94ea86c2090a9b8262042079c0022491a6e25918002491b9e08421c94000888c90ea8a999090ba1248dcfb248d370741094dd16e1094004248cdd0b29090b7d1941009a07c090d10001260cc69489196f084c7910318e000715604944c3782b4852514a892460009248d349249180011111920d712119200011111a20ac1117320a579e04131ba44919ba251433d60ec08a0987e0ea1194001848c7e3248c001248d0086c1188a3f04684880005c448483f14e0191d0f46d391437855050821ae1084250004923002492862191288c0012491b2f5114112000249246cbc112b0412cc80445445887aca248c7e054109ca12800084b6084a00049c44488044a044483f04c4488483d07041048b0c22421187050ee22422c40002422a46410c226226a40ee1286032943110a891102b898c8900004a60c02500034222400109230b449230ae22344090f0b045078232640010923000492300249246000c44445c8002c108421280024924680444444508548615042169475098889907514492310c4924621821084372800111192059086a11942405a108525000a2222841482e2264111602082818430621104c5000e22262410a22232440002
private def chargeTapePart108 : Nat := 0x7c9084210bc4530240cc21094000b888891168521085a540262228224402208425808a0000480901222d061d3012dbd6474604104b6cd08c0008f3042128003111115218110421106e521022222324000222222c2484e1084213c0af1021084213c4a00044444d88f10444444c94fc10410411f33461041041041d4230001111151242711111153200011111322427084217112573c2a2222245c24222e22440203f180c06080182126fa044444486f8444498485e4444494c484202158ce1184a3f00b718b8581027000a08d22084a3bc504524905f3000112121621081046a185251f80a80a028eaea00ac6a87e042360ce30947e042124081280032c10014056557e01545bc445050485bc10412a728130fc111262120fc04115110139430e6088e2084c828e60a4c28120bc09e38a61826053c128c28c544c4882182908829394002088a19035888b89019888d110000402e408902c4e00054445481a0e1084ee284d24b23066108e8109400088b089019c8214842504e2e6224048412c8a281724b23020261449280a10a5a910c7000120663280021712200a0856e114048ab109004842240dc500010843339400088b9890080208688cf980688909a9000124a23032110421c14278209a0ca3180c8425099a500049288c0c8888949006c021208e50004924635c4c5488218a2460005045880004c4508800092891886
private def chargeTapePart109 : Nat := 0x82492864209248c84486110485000492464204498508218460488000217042c280002071980204e00046484483f0119b64130002551121be294290a0a5e45c030c9780751490818104b6ce08c000a0c448000c44454860441088372908084210870500022223047884924918002492475044444548e7c5444448b84845c4488040bcc0808081106fa44444486f844498485e444494c484202b198230947e04023dc016470001784216140020888a11a8224923560492c6000c44588c349248d8686c11042537c16a088098004888890e6b8888890df1781648101215812491d4e11119120001117123ad1811122b023171220114108ca8c5e444945485e44505c80004c45485e481618262935028c29202fce42094845083f04158c214940000a02a202080a7280ad7a80004e2098215945f0222020209c99800144923000622222843021084410cca4200480978038d1f0091f202563f0210b8216140001010163178101200004213502129794c104190104c000444904485e4210c4810947e04210874500049248c00924924600092491801249246e78210843a2a01111118220108601484253960c8082a826000e22282439a2c26222439608cdb208260004aa222437c5284290a0a5e45c0301864bc03a8a4840681084262800811111221cd1611111221be44924600092491b9ea0421104254bc492491b9e0e421084253
private def chargeTapePart110 : Nat := 0xe611136208924963000494310c892465bc210f0a2609246000e108a42290f1113720b51a1122000604410b4a2604446082244464880004458c88188214bc450b01085af280011561203324923000082082b4460ae49246e7c9248c0012491b571184121798c10492030813000249248c7e0a1888910430c410845328810804081a890e1889248c000888b9902b88aa08890000899888907e1249231f810a901104650002266222241f84924918fc249248c4306082083b1831124943000482882482a9800017604081767000b08421594de88928990bc889890a10ab4b93048102900701a00012492463b09249188611111820570842134ca0e821284d12800121126203a1111a120001116114206b085210c4a160548450843044a04448000485044485e492492373e040b71ed0081396f1521411216f2152111210c09041a04a28c105a20105530001152114210c688c20848519532082108ca290845844828c210bc214140008a88990358681084c50002c222442181084210d8a000444444c8a9c444446085c91249190c11191112000116111206b14111720571115162000113113205708c34090a0d86170469283614415202f04e403489300009421a1400108c0901b02082d3c09800042b604250660429e449899c1509a0a1101510ac28ca084213c0c5000108703280064108540128c000928918a6041489060310
private def chargeTapePart111 : Nat := 0x60d2082082600042c2222241f8262222c417610843208425000222c222241f810a2010842519c1809652040816c717624822284176d2043664040404828148246222641763180b0082798430c34084850d61a84241142b9702042551870902226e405e1084cd394000889a990151251182a085ac084a0004554448199c8384250b48228a40af0820901226000492860bc4854c8074210b5e5000228a2403a09809d0980c8260674060006226e4032a3468d82e80481644a232de49232f2033f615c4c033f64e66a10fa1845b94000512865bc84485483984446c8260211066728000710431cc0004445cc82a49450c4c1248c0028084083218000888b90449e08209ad98001208a90000b10990000446b1400026de098001308d5a1688d2e9260cbc85e40a0a3f11250c00124919eb14ca1104a3f0104307704c000081025408cb47000224250474c4928733c21090238140008908b11d3043608ca000b248dcf8d620a82573c322422473c4a802e0eeed042271802ec5e83185862301180004e368ca0002109d0c280011133521eb0a88129ca6f822510a7280014212321be2c45451cb316f14111721282a00c0603cd80d28d2c1084232aff249246e7c44460488d04444588000924a1b9f61111122ff111119239f249246e7c4644448974213c021280013611122010228025d740241eb21415121eb312115121283111242
private def chargeTapePart112 : Nat := 0x1546128fc7a04084661809c77a009e0920a0637c4924919c9111191120fc201041141226300011111127211508304105388c0002208428714e4888891190e4888899a90e48208208988c61f810842d089051f8222a222641f8160c2a104a001444504483bc262c4815180825000010412839853000111217120fc604230a8451de0ba2027821126194c104c108485194182482084b2a614c08cb8209c71851842b3042a280002053942e0c59938000a4a50846628be3821c805110930a658604704e0c730a41a4613086514670848d214408421924a0a89248c0012491b9f2492300049288c001249236cc49248ce4843008525000168422128a1ad44450c81a04446080bc2108a082800111163202a24a23054224230400022222a41fe58a0d6082600022622642ee22223440000da08c2020994d2088888914d042c0842d29b12492460002120421894000908893109401480c17b0bd80c59a30000482085c828fd14304105280c34c210aca828bb9900501405014055f54290924a18bb084210d8a218458450821819014810413000704e108425194a2222222400022222222440249249180024924600444446048e7c92492300049248c00842108424a1400088889391e8042108421a1400088888b91df020820820b822c60001084215892577c0820820c612a66cc2222242246cc90320208208260002822222242de09
private def chargeTapePart113 : Nat := 0x1a0425000222c2247d8222c2222400022a222247d8a4222824728230222224976046e702040813bec1171111239fdb8d00804020100895fe22c22224560262222844e408c0b6d02098000c2a5042429f5131311521c92512463f00c09226c084d000026684223947e00c96034ac4c0690001089610a8a000450445086f821385a1314b7a850298209262c83a019cdaa031b8f524d4210c08828001216132000249246af81046043bcc72421084382800111115239f0237404020409df60b888891f6043308421280016111123ec449246e7d0504448ac1c0c10426cc6f845848c85bc12930c115531280c104b05458c0002cbc60195809390000444854889c82178502280015131123503121511230d1112171200011112152272020808703a831ce49088c09000124a234021084290c0a000445484800092491b9e0c86108425560428a22240002662222453442042d094a8044444c54872444484d086c88109da42800113512213504731904338c3f04440421614698890084e5146222e222400022a222241f8d820820b2098df088909890e4c60a428208266a04226222473c222222c44e422224284392108661184a3f00580b2da02eda00b15ab0002242e2241f91c481480428138ca104c1085e517612382149451888a888900002082782085198000426084217145f042160441414002421095212800249248ce48421
private def chargeTapePart114 : Nat := 0x421584a6f892891800249246b8464444486f885044448b84445444480009249235c21070802040df3800185870842553410b828084a0004c484448a686110421894e4a4210850929b25e8070052d10142d4aaacb2020a208a434625c3e04047a043afe8250226224c425008c0b008669c61f8240a102100b82871a6092502a8a598530888c890000888b0907e4021404251942a2a22243ea16842908ca0010444c448bfe044844489142108aa10950088a8a8890faa2c07152481c0603496f1521211216f211811120fc11311720bb02040ac020651c0004280842d28d304505404188c000a108421a140012492300249249180024924600492492300049248c0092892300049248dcf8888c891cf4e082a02099a814492357c49248d00888888b909404210dc25000108422a04a00008104157818273be302222240002a22222437c6222228436449250d00888888c109404217042828fc311161200024a2465bc104805f05130fc0180c56035480e3c91a61105010b4a34c304b04169230bb04768140b30a32811620493000116112213511471120fc09c27085a5000082a02183018000437084212800249246000444c444800092491c65249246e7c5c444448bfc460c4480005884448bfd020b8210955808a088b113910280842c28000c11c1bc104d2ec444c44492ec211d0212bec08475088212800116111123ec0846
private def chargeTapePart115 : Nat := 0x9249286724104407118c3f0210b4224147e02602a300284402d46a17c2c081022c0ae6a7000a7082109400188898910cc8421110312915084610d0250002222c2244021820a5082118e4a2492300049248dcf0178040817204e00029814c104130000bc28084256a02a2622246a0622422246a01da0823020994d2088888914d30210b02129be041045281a8c4a0210bc2611400020840e408a60002222e2244026084410c0a000444445489c892492373c0820840e80990084210bc262a0111151212201084210e0a00044446487242109821915780208380209260004924918002492474ac92492300049248e9592492300049248dcf888b88911cf0421084382a28043d4104104c0003308421094df03010101810155a1a000042108430394e4843608c250002e222224534222234400049249180024924728112491b9f084210e0ae784444588e7821a04272b29161112232936504114104ca6950410c105e04c9c9a4030200c06c70593126f844445480018444484800092492373c222232244022820820a3018e4888892290d91249246e790444444800092492373c33c0820aa098f11c210942a29b283c00230046008c1f660230edc0e8478000842309a02292e084411052a28fe04805e10140c000230b0413947e1825584a50004a248cb7872005e811080e3f0610982371400089888a908a820b81820b46000160
private def chargeTapePart116 : Nat := 0x8a8899000042f1050500022c22841f8063005943081f820c0224147e01020638954700034222400042a22245c2222a22400049248d70843880838180010888c90e4a4210a1253641084649149410210922500022224c425010b02239ca3f09248c0012491b9f0c4210a4255fe94c02602610c3441526ea9d6c554282c2400062a224ad8226c24a8c10851009400089a8a12a304214cca000081029e9813d4602040a3920449c000425504482d3b0842999400089a9092a30118643810724f3fc444c44c9366c082181047341e1135142000121311324d91112412247c1111133320001111121224c8191111123ec16081022d5411c0012492473946844448fb0924a1ce50410410cc984347c037c0820e5009df608888a19000124924733818102043168a04a1e3e088889209123e062108881095f6031820864023046000c222422247d81085070a8254e40a20840b8518698421b84a000604444800054444486f8c4445086c89250d0088888c109408b88a107e08260a965000198b820a8600049288d3901ab01cf81a18698a8889186888b88900008908a9139010e040eb0c739242302400049446804210a43028002492300049246e7c6444448ac085144480004cc4448a68840b8252a0111131521c911213421b2a111112350249246e7c44445889c8924a19c908661184a3f0620cc232800083053062300011141721c
private def chargeTapePart117 : Nat := 0x129bf1811121bf51115121bf24918002492373e10843341528020820ca8026000040810207a9c0012491800249246e7c444458885844458c48714c444cc48e40080b6c08343c090940390842128002492373e49246e7c9248c0012491b9fb06c183060ce00092491b9f041e41041321e191111221e104210d8a00044445c8940310842a2a1e0bc210a425000c222282443c908464124a508105d15604c2f02141449094000990989032027e30d1502708e1504aa088a0010449044808c549044807da4288c501224c246400051246018124f09b20c0008c54880104a04c80009c84c801d458488019a80906500a5304302800249630322302840241534a12810981044050300024924615c44844988000924a18781844d08925000222a22840d6c0a0222942d9249230ae20388208660500b40c209812030340840980035610842504e82a22404822c6640005124607421705812800161511202750501504a0904c514808500545c3301d094467940c8de3384a04829130a500082a424020224504000492c60344c544c8001b0410512cc0009288c5d8421086a500022222e4176492862ec20820b730861116420868844109ca0009250c6992512300049248c9a924919352722220862496310ce0842149400124a18bb111172086604210a0e5000222266414c2222aa410c49448c4308b0a10000a899104304a70181d12040
private def chargeTapePart118 : Nat := 0x9008721088250004924918001111181242511119123e1111151239f161112200008741096540a8898925400c68030380c359f4be111111823e10c421094ad5512491b5581111122a30e4210940022491b550e421095370cd1084650004e222244dca2222c44a49084312800249434a4222c2644020651a20680003928049604837e3960b609a600060a82c2800289434a4422a2644023222440002228a443aa2342240002302246c4a8222246aa422302458849248eb9124924600092491d4b249246e7c94810410db3000311115122c2111113722520842e19ca00031085254f0740819a0879d0088c0890000a888891aa98888c1162819e0461e0274dc292e0208479800130889891372088892912912494300029408361800124a18002492373e49248e9504210e8af84444460880004445888f844446880004445448e7c8444548948445844c8804104105421e33405047d8f88c6014060572cb7867220ae0986b8433404a6b80804b0a3c0c9000171821314df1c302882b18c60833104c5246032991a00c35012a1f80929c2098000928880867071ae4622e41581020b20bc600022a2c241d622628a41ae4948635cb04e39604c2182218ea50de8c222400049248c4308d889032152131c6500049246218445d0800049c448000a248cc91021b04a3ac5c448480002d0858128000dc2109400124a1b9f2492373e10ec2
private def chargeTapePart119 : Nat := 0x118421b941908889b10190421a9ca07c210856c094000888c890000888b090190888a289017ae09a096682604610b8a90940f8370741a4380015313220004492462184108de828740bc48214380581108e42800511132207009041a94000908c10561258c56402129ca000924635c4cd04821892c60009248c00124919ec2117120eb25118eb3091a1e24919ec0878128eb26118002c91930419120eb0895009400046b704a000204155a0c830000451c106f3252111117225211111362000111112422520810650cf3000131118200008438084a00092491800249246004924923000492491d7011181112444084e1984af848444588b085c4450800112491a78115116200014111142340111118120001111141239f289247318a2491cc6249248c0012492398c0d2082096099aa856c08425000882222246a042222c6458410843b280024963636262222e4000422222a4584178421384a9b921084255952912491800249236361085c1198a7b0250c423280021161121ec072a028202153341ec116132000289234dc422c22643d832222400010843b2800311172000111117235408428588853aa10870428000864608ca634105a25310c618610a5a428002206f0940018a8891518a08b1129102180505402223084000342224000492c600044c5c4800092891c441131723e12494373ee22224546362244f08020d419
private def chargeTapePart120 : Nat := 0xe118421a94178888931017bc230aca08821084f028002492300062222a40001728420940030a088907088611482328001171312000249239ca49248c0012491ce5111b1239e251246e7904454448b0c844444c94e89249239d40820820ee677c082082083c180008888c91df0a8888a11cf05230b8222800030384030c036240001042208a41280011111316240f08421186e577c08208208e0de60002222230477c084f82182b99cf1249239d44a248e57842110434280011111723be042410205b8ee7c450444c8e7892492300049248e5992492373e10c0210a0ae78444444c800092491c7e111116239f24924600092491d431111117200011111523e111111a239f11171120001141112239e38821584422ac3041041041d8c00044444648e7c45444508e7821b04212800249248dcf0888a089000020820ba082d9a72888888c920788888a089000042108821916078421084382bbe0281624050481598973c15042109ce56dc08808212ee18000888988a1155820ac0ac09611800052148424094de9c08272c08e098c28a09188890b7820a609ac8260001384aa084a6f444684800044c4444975445c444910c4450458800044c450902e8208421195a8010204081e014e00092492373e222226245865820907b0098c2920c228e0841187e31888889066b91e04103020551c00108888a105912494310c22222a40ae
private def chargeTapePart121 : Nat := 0x184c5084821862a0841286b12121511206f5058a85260481c3488118e8271819020820f060002223440462222704000108822c14000888b91025909989100012491886251230ae1104278941781ee040813800111215200024924615c215842d28001141152086041b4124104c00008103d408238001161112201111811249f1111a200011117241404104226e04c0004445849518924a18002492475184444a049050584544900c3a084212a262121162185331115200008439084a0004445c4880004445048910c460c448f444548448e7c92491b9f1118112201249286614584484483f12c805cc8405dd6c28d830c1a8104104904c001c444448486f8448454488614095034c0910204e3f14444444800092492373e0408103d0082380011161112201090250860500022228244000226222249bc0820840e811a0a042e08565000492491800249248e6f0421084362c14085c1085612c031511141240307404104108c89884484588614b256041052300008421c8425000492491b9f0410673410413000117211123d11152111239f249248dcf8888c089100920888990b790b08908907e098b0889061848148421614000103040ac0224e00058450448385305934104330ca0542815c204130c30515832c10cc000e9114210946520240a42109461848140421494590c260a42728a312141320861151132057251230a
private def chargeTapePart122 : Nat := 0x18242211111182533249248c000888888c1299888888c12110888888890000888888c1211088888c11f0888888a12999249246000924923be0222222224000222222224bde492491d33249248c0012492474cc4444444480004444444494cc44444648f8421084210c8a00044444588f8444444444800021084210c8b08844444648f8421084210c8a00044444588f841041041077339f411111524b208430085012b9e38484189022b2a14040810c053bf3800084210a1812a6904108204c4d932521114113121867b19008032080c363b49be2111212121b8084360842128fc17112122000511121221be1151211216f084a1904251f808a0a6082f8261ae202682083402615808e0b80ae0985180ca80301e7c0690004086610947e06082c82d987b820a00828b461ae1084a1904a0004485c4483f0230ac2b0947be008208209260002222428430c422262244020820ec0821187e30988889000124924680441087010947e010205d817c04e3dc088027c0a16671ae180960204bc538ad0902d218a28d2e2601a5c50033c80d228c45044c4828c089700c22604acef586f171121120004a84c28031d14560034872021659e100c19c000102240b302c461c00016b405161180a24488502b4640a8a402a805621421128610a4a2181044d8108c00010ca2c468410c1bc1044d41300011a111206b085a6484a0004508c482
private def chargeTapePart123 : Nat := 0x11912000111151112462084210d4212800084214842139631020826820c618c67e80408f0205b816677c2222e2248c4223022240004a248e3100808f008080b800b52000046108541495f0820f208208260001a0421084b1a821084210e0a0004444445c92d00ce02040810294f1a8cc4444891882118421505450002222282847c22226222400049248e310a888891cf92491800084210d4b50c10630410d03462084290c4a000444684800044544449188444444c8000924923a9449248c001249247740210c821104b18844c45849088210a4218940004210d0212800111511122462084c1085632c2204704105b64cf8470410416415cce7c2c098e1194000561318232800040404041307d1044000084210843209400088888b091f0820820820ee099cf888888c091cf888888a089000010204081023c1673bf908421106212be11111111120000842108437096a482082082083b99fc8888888889000020820820820ec67f21084210c4257c21084211062128001111116123e111111116120001111115123e1084210843309400088888b091f08888888b09000088888a891f0888888c091cf92492476f44444444496f4504484491a8544484491a845844c4480004c4444491a8454444491a84584444480004c4444491a84c44444480009249238d4222223024000222222c2473e49249180011111114253311111
private def chargeTapePart124 : Nat := 0x1280002074810234e5bc54444485bc250868128f721115120f71193120a302600de02040833800111612320001113112220108607084850002c62224437c71b421084452de101400c060301a3a569000208421099a54a40820820839980012492460001042041041c4ce7c21084210d0ae64210842123cabf8216042121ca8782368481208a5bc4808821784a49c880a20080d18081503f009702600c9027158c26222400049248d008821c04251f8040bb02f809c7b810205c817808e3dc08090c091809b009035c2e032d00cbe039180d22b0484858482b09288d00a2492300049248cdc08c888907e1408370209800088c08907e088c08900004290842e28d711218112000121611120fc611111120000d821084a001704105d0473201249248cc3124a23402842222240004924919b8111911120fc31161120002512465bc44860483f0230a4217146b88260843328ac04705b05630a37b320221020d1e41be249248cdc04360842128fc204210d0a001a12a0253a6a42422400049248d0088888c1086a3088889000188888890c2088c888907e0421a042128000414c10417c130d7084a1a042128001217111120fc05452325026502400008421d9400010205e813a6cee4c4450444800092491c6a0b282853e14ee7ca2491800249246e7c9248c00124923a9449248c0012492475284444648fa810415812d93359111
private def chargeTapePart125 : Nat := 0x440260a08220272c6000222222464284108621184851f824230224000153823084a001184444486481290204db30270002a822224000492491b931171111200011811111246213111112462206410842573ee42224245fe108436084a910505f04150130001611411221e411124122013411113216f1410510436c430d7113116120ac0842608a2128000211020357028d40d7111141620d71113116120ac08461295a51220aa08c0aa498002208a0a211a09851888a11210488828110892886181113206b1811420001342f28000ac2d29400020820ec11800088d091d1088c091cf818181ac84492000088a0b119a9848c000b8919000164919d32491d482491b9f2491b9f084361954c125118002491c712491b9f04307a331a2611b1a12147225041141221c50420b904c000446048a60080d1808368d08e092460009246e7c21304542a0e111a1229808487085853ec822304000108497290d249230000820823de6000108471384a4349250c001248c00124b1a98041043c463140113117200008c212ac8526c118421a9400088a211109384210ae0500010948d108a4341f83f07eb6a33ac001252188690461384a215c10842c28002494315822230410c22a28410ce820820b009800124a231582a2222400089248cb7924b18d7111118200011111520d7249431ae222322410c0c183a688e000454504821821086e
private def chargeTapePart126 : Nat := 0x250c7bc821214a00092463dc9448c43088d09000125119132491913a11212000249191326118860410f3043300024a24644c9248c899250c89d021204250004924644c3408505000c22264195222424148496314625222410c25064000512462186c488001c4444821421d04a0028444480009246004924621ac4444821492c60009448c4304e9504251ee422aa4001cc081061ce6f89248cdc1021b84a00046044844c5144483f048510886e09848488001124919be11a111211314611120fc11a112000259236a110a0212aed8311122d1211182298449434f2c92466f8f408425000c92469e49250d00820ea2846226512460011248cdf088c89089820b510261f813a42928f704105880104c000105364134130fc084e9504251eec0649868209865461a480930204e290898844828e604a04a04130002492463dc4545483dc104107504c00044684483f084545483dc9450c7b8a0a08904312c918fc041076041300021151120fc251231f8c08c2c09400125918a311611120fc41111112000249248cdc108b088907e1289231f804084e80409c000661194252de04c01097c09c7e108a88907e04250cca28d9047059041300012151120a35c11815c7300024b2314642c422410c2623240de040d41224b9c0004e824024186000b08c230a025148242444a412288228228e3a460002222448412222282c40002224622
private def chargeTapePart127 : Nat := 0x2da8888890b92ae0421084e1596820421284290a0a00044844c4c909c448444c5080004844484c90402181021084abfc2108421524a00044444cc909c44444c5480004444c50900044449c88e4c2179024084abfc504484448bfcb008821084a9a42208821a1400124923000108c210c8ab104444d88000924a1b9f1114111239e2492460002108c21995620422084352a692494460002118461895620422088342a6911111182269041045081c81300008441086212a69021410502fd8813a5130421614212a510480500de04c00084c5444484c0444458c800044444588000444444c8c6c44445088910e10b84108ca5bc2a1842159400210888a9122080ac0827028990f05210982159507042d0a08128000ac27204a573e84081282d5923b9311412112000249248dc18b088a0910f1821090e13150084217088828001141311221550856508c2528001421121221be0a040b5028901d0f088a899910f308888991a80821084382800111111822440b8c10908537c58a0ac18668862de10902f110a000485848485bc304d08464134c4c00900610f8902e8e41c218154a04248c000405020d0413cc3f0125038e04830ad0130d37069b99721bc055a804c3c5202092894782418000424414e1214659a10e60e582318652a28a91450088b121a808892b0520921108904b94492310c5224600008102ce41c7b908a2907b9
private def chargeTapePart128 : Nat := 0xf99c992892300049248dc18888aa89122080ae0827a2600015042609ca87821186c109400088c0891d8888c088900008b08891d882050410206c4e0002d08421495cf8421086e59ca222226449ca1b0082f820980020210a821415c992492460005c4444800104444448e7c2108421628acb112491800020408103e409ed70890890892d2088888a922b85c1084282c96249248ed20581084213964b1021084332c00249248c000208208209e23e67941084210a1e575008208208a0a6c9800088888a291d408888c891c98421084c171596102108c23815499a08241e4027190080c0603019190928498608421199a530c082d88388798b7850130425214aa820822839026000222232244d20428502fd8813a5104d04178d04130001172112000111311620002492870d092491b9f249248ee9888888b12820889888a10000890889921a04e10842e2b9f118211122ff111111520002492870d021084362b9f1111722393085e4204255fe282422245fe22c2222400022246284000492491b9f020998d08040b23ade1411111422de116121120001411111422de01f80fdaf835f71400fc07ed000228282247262224c2400049288dc98216169950408ee7844548448e782108a6509400088c10891cf088a0a091c98b10908917f88b8908900002082602b82a98000890a099213890898911cf94210b0a1194000888a1089
private def chargeTapePart129 : Nat := 0x2628000180c34e80180c54c34c62249248c0092492460042108701096310421584236162b8421b04258c4108701094000102d80810304f4104c44458936c445c44891880813604081115cefcc087dbc080821890f3c232860109400090b0891f404414042169400089888b11d40888888b12820208208208399a1a8102068810298efa036084210940036082082082d1a168888888c1200042c0842a2be8588212052560010a8410bca00044c44548b1602420410ce325a090210c0c1280018425684212a44041053047060320e04105205105530000842508661280011211171225108c2162c212a4408424884250002222a2245fe0875180820992d021d26020866000181421104a96806d51d00c06036fa4002c610842c2a51120202024a440257423912111132000041041041ccc0004444454939448444c48e4c9249237081084210d4b0d8924923000492491801086e1084aec421b8421094000c088891d89249246000924923002083482082096676204ec04040404fe875404ea0404040404fc8000c084210b4aea844444588000458444800044d4444918894491c62a8c21084ae7c44444508e10210842199400088888a91c9a6806030180c53304aa4020408103d409c00020820cc0a4648810b4210b4a0002a0842159528a0210a4292a440842809c292a390842162c2500010e821094000c888891cfb0082082
private def chargeTapePart130 : Nat := 0x88992e492494391e492477e49248c009249180124924600092491801249246004446848fa2844444800044444508000924923a0a492491cdd11119223cf0842188485000222c24479e0820828a80a460001084e809caf3c2109d01308a00044cc4c48f3c484514800092491b9fd8040830820e9681041082c8630000842188ca5488222262a441c0820829c860002226c247260408104aa79d0088889a9100a80b020c08c62de033d80cc8f610a4b7989288890b781145c1860348e41c44084e169483900a01bc102600020842d584a0009251180009421898ae7c4444d848c6c44484c48c6c44450c489102168888094b784410b16128001111541224404f041593300031115423821511132000249246d4010418c25cc8784544cc48878458450800045044c8878210b42b0940002082083c980008888d11c982082e82c99c1088a8a091c104c01602c3980bc3c405691044446088911c608484094df048180881280018562188e52de2622a4242600a608a282b0c60001084280898500022226228441c168424104c537c226222e4000242222a458a30842281ca944444444608000444445090f4444444908000444444c90f444455088911010884148ca6542150901094a001d43c8ff018060b950b4219842121400088888c92820c088891236998888923100f01e6b71180f5800084d4088a001010b8212140004210d0
private def chargeTapePart131 : Nat := 0x9865000b08426304ad403041043bc13000111118122440b8c12102537c64222282432a08a0863540980008211342339498020841a80c460001095026042521a3084a108a050002242222c420e0245481754686c048094c4b1f812a142088a0002108665280011171221be0854f08ca6100984ec0386396f2341131216f04c3c211c300029422504a526024462c40004262a224260059817e2409c0008210a44f280008a41284a0005c484488d4144444492fc2109c2e1940008898a891c99888909919b06e10842500102222244b4082082c82e991c8950890001388889216a8210860580049248ef838888a1263e608208229a16888888b12820421c84457f82a222240006222222498e22222e400049250ef8088898b92ed924924771810410410783504611111324c724924600092491801bc104104114d0b42108421b9600042d085857f8422302400005701020669c0024210bc212bfc4db04104124d26d0444444926c0c202040813c64e00104444488931c924923000492491df0249248c00cc21084221161680a0280a0280bed80aa7f8108434088457f81085810b4afcc640842199400108888c1200092a8101010bb9832000015a040819604e0012108423604b000210b02158cafcc10504c13c533cf02040816afc21c00088ab091f40208292a0a2600022882647d1022224000108421b140008888a92478888
private def chargeTapePart132 : Nat := 0x29c2428cb04135850130000410516c13cc00021391613146b82096aa4094619610a201094000988a891620888a8900012491c622492373e1086e10959484290864558808288c0c8600026222c458838674408264a222222e400049250dcf8621084a5652040d83e0421c000c0988919492492300049248dcf888b8891c981b2050010276528a422245fe23022224000282222245fe223222400049448dc994492300049248dcf84220d4250002222a247262c242245fe2242222840002422226486a232222245fe10c825084a00050484448bfcb043a01041325111111a200024b2300049248dcf88888d116208888b116208890c900008888b11624822085054b4030180c075c4800d2000211060709528816a098940204e91028032f80c336b49301211811213015202416a8b85a06804845590d09821405a5000422262a441c20842c0a4a000444504c8911044444c886f8444485c8000218042b28001611411221e2c0408e360539139de31113620001111214218611131122215511813200016122121d3020411a621151c0004215042b2800113113245b1131113200024924716c9248c001249180111b112462086a1084b188a248e31089088b900009088a91f918210868573e26244c465822430444881084aa0a0a80492491800249248c001249239ca49248dcf92492373e10b5c1095c99e08a48ab0c632a149023
private def chargeTapePart133 : Nat := 0x9248dcfd421084222aed0842108a855880409212153aa16730c14110109ca3dc504144104d4cc00054444448000a10842168ca4c444445c89a444449486182108441b9534a888889110df088889a90000888988990aa820a0818126d159c00210aec103024ce00021084245a4a8a0c44d44800019c105304c001e10a0212b9f020408b2c06b9d6f050108468395071249430001204212c4a0000480901324c04ab801221560002170501115d8842e0a421114000b0a08891d8820b408280279800056109c262bb10ac21384262800511311323b11111118200011111623e808421c04ae7c21084352800111171239f08421440a0004444d88e7892492370608a082102caa60008185c1084a0004108421524a8a014c10410513cc8382a0842c214000c2108c23614aa8421284321948394210c4250002c22284000282226443c28208235e62602222c44260128421884a0008445844484c010410d114278c41c2510421710a000454844480004c8444486f88444458884c42b09421210a000410bc2149400088a889910f209088a090ca80c030aa0300c34e4ea00011042270905260120404169c067ab0820e108ce10ac4520e2084a1a14000890b8907e0c086096085218000889088b90838408e0b20947187e011405328020909c7b8890b99000090a98907e0210c0aa582998000461494242947e0809e4200826987b8488
private def chargeTapePart134 : Nat := 0x924a23000222642244a22224230432a108424b140000e0380e038e533a0aa000222232240002222c247ae2222a2473e1c04212800111183254624923000492460049248c00124923bf8108434316a312492300049248c0084210bd65a8c0280a0280a7557223aa82124924600092491ccd2492475184444445c800044444548fcc5c44491b58444488e7c71c71c770c0009248ea30421084552c6e2492871b82108422995cf92491800249246e7c44444648e10210846f3159604e1085c12800131115122981c104138115f3239041041d45300008421290502a0e111131720001111431228415111120003111172293111118223911118220002492477f0444460951892511d462492460009249180024924770092491d8a131113124e511111a23fb0842108e65000082082085a980008888b91fd92494373e49250c0012492373e222222e466c1084210cca000210842a71549842148c41414fb0421618e50001104382a51249434a249448d0082f5828282a00032491b9f249239d3022224638409c2d094000988a91128924a180021153122011151112000289246c708446448944104168d050320111113420001711132383249446944445084c88049248c0012491800249246e7c444446480004444588f5c444446480004444588f5c21084223acb3002108422a95fd888889911cf92492300049248dcf9249230004
private def chargeTapePart135 : Nat := 0x2244111351322011213413200011415120002494469104a044480005844448e7c92511b930410412ec34e5181112246225124600092491b9f289246e6912491ce424924751c92492300049248ea389ca0408a0274f828a224400049248dcf88a88891a6924923ac822224264acc49248eb312492460009249180101c8cc540712407527c094213b8a8044448c4888042109da13940008892091100ac086302188b18aa88a0899107e1421a04251f80826038185180eb8032b80c063c480002e809d0204a0e3800508250848328ca804810846228a412161122097161313200051131320ca71211220a424b2314640b881190a21826104312872135a2094000a1189100014492310c10856a094a0004451048832c44cc48832c1415a16014b502182559423288624a1a5111c12130191120002491a441111b20001131720f72492300049246e7c9648cb788a0b9000098a89098124a1a51084370949804250d4a000484dc83dc45c50832c5208828c3041076300004106064c3dcc24600092c60009286945924661094460009246c68a24674c4864800096464c09448d2892491a9804107804c00035084e50008924687845c4484c0450608000250ad251ee222344000222e241f80420102f80b838000842d094e51f80829a80828987b820a853e60000780a911189880a82a8000888929000088910a1107020983080ba498ca
private def chargeTapePart136 : Nat := 0x3726492c60009288ea311a89100014491b9f2892373449247518567022809d3e04a13b8a80440118580d3395511351320000431810c1b4c4b0210982641ca00014c26013cc00104544c8d4021620252b29115312232938154f04124c0004c844488ca492491db503d80810204f18821086a1094001251238c422c222473e4a248c0012492373e10b421084a5000262222248c422c222648c41085e1084c5000226222248c42a22224473e10b521084aca410620415cc0002d084292b684c105804d335008171304a332911541223293c158f04804cca44c848448ca481810c19c33252a7010d604020e52b249249236a049448c0012492373e22a222246a1280190165ee03c07ac001251236a02222223040002222222a498a228222448c404081023c088c470002222222c498a222822448c412132812121274873ea22a22246a0226222246a014a421284a00084c44848d4023084419153781023808103a411c0004610883209529070205d816a0421d2207006034c80d16b348004810415414cc000210a0280a8a8e492891800249246e7c21084e171400088988a92a3924923a3c49249180024924747892492300049248e8f12492373e108421c95c988888d100008888b91c9b008209ab02669a22262466441c09209289069800108919111008308229220c62de128421a84a00081085e13952204215842d2a39111181
private def chargeTapePart137 : Nat := 0x273221e0650cf14c6f944844486f8704122c300011281221e11156220111333121b80886a514a49c44604800092c8d0f01b00520138001813121be51211121be08868684a48842085a9292274105104b30fc249431220b06065825180007212140040888890428181f58185a0006821084a0009246004924621b680c0c0c442d02149306000944918862492300049248d2d9088c0907b925118f7b810413013000249231ee492468a092491800249246912484444832ae10842128a41117120a3119112000289246805c810205e0538f70866509443088c08900002082d020a469800042b084283147e082709c25214661249246330446c480004604483f0445c48880426086a1280021181120fc251431eef8240240230860004924918cc2811120003911120002c92337c1c042129be4492466f81044041dcc41c0633a500c067849be17111321be20c360940008c08891248a088b11141601084c537c10c421314000b088910df12492373e1c0421094df1da108462296f17112120003c104404394c47045044c83f0350982128000b827084c5000a2262264194f09021090a290485848825c9249180024923a3c49246e7c9248e8f124923000492474789249180024923a3c4a246e7c9248c0012491b9f08421c14000888b91c9b88a0891a6bfc0643018f4067349be111b12000113513220112a11200027111239f24a2
private def chargeTapePart138 : Nat := 0x5844881ac106e04134c0004464448000445c4481adc5444817c45c44448000450444483f0924918fc1a111120862111712086111b1206b11181122000115111206b0ac24284650ae09808338e6000480a728380a1384b02680c50268e08e6108525000494306417842809400308918901388b90900f888ba100012d0c380a988902b988d894b0183a02588e02082d98239250c8e0894090799646001511ad25918f7a3480b4ab809a2930135a2909248c7988230dca000930619846048815c30084e4280071c21204a0011248c6684240d445000224302430a62226242dec92463349248c43026b2082a1800152109c24296f0804081020799c0004210843429c505b04104168c6f82d0842169400288888a90df052308505296f308212858524e62228241ee49246218814114165030001b4c1204a000125b4af0145c04d5a5000494230842928a4204410ace51141184216a4a218444450c8219c444c881c021705a5000140ca169429888d09000042a0b8851ae10d0832992252237270085612a1e2892332412143428002217120f5104e2884a2b0120c31e309116223200052214120a42144122000384210cca00044c458850844cc88849c0cc24700813800bb40701c6327546f8cc54880009288d4c08b8991008908d10a004e30cca000a20a9242927104951140012591a1e02550328a022400090a39000128a1a9811
private def chargeTapePart139 : Nat := 0x24d510d04164105e3000086e109400010207c813a0111191220111511621f00bc290940028988a10dc08b08890001289234026514b28060301a7525bc504444c85bca2084247148698210866515822e2a410c49250c00088d890001249196f2492464b04446482746c444800204444482909258c4e840b60be610c25022400004747020519c00093089907e12491800d04210953712491b9f2592331a24e2241f840c421098a000584444886f86e1020408c3a491411172353511111224924924600044a8480011248c00088b08928f042e085a569a49248da693908890002249234dc342222437c4a0421094002249234dc234222437c43222240002e2222437c90b82108ca63447161c104c0002c48c21296f44e14104150c554a24918fc2592300047d47c80a4052029014c781a000c44445884b0a24918fc116111320000180c07ed0180d23f048584483f044c444883f048446482745c844480002c1842c280050c215044514622282a412e0815e046ce1ad204114104f54c00044444d08274211842969443502109425000492463f092c8c431259188611411342086111b1200010621090a50d62c222a40d22020820ee642022222e442049248d0088020408103b4e84092492373e222222e4420e24222442de51248c7e05e8084212800513111120ca821111120a421116120a3030303f203406b0c10661042cc0004
private def chargeTapePart140 : Nat := 0x111111723a8249246000104105f04150cd4c94491cbf249248c0012492397e49248c0012492373e0c40820a81198e208890991800c0820864833180012492373e108421205e5410148421086050000a4083182098001249246c6c1c4104108531be384210842c29757111120001111812201041041466318601525014055a41601546500021311512000249248da98a88888910f1249246001c4444448bfc92492373e150421604a804c445044c8804210b88141400042830421494aa988b08900012892373e408625094b79289232de10bcc1084a000548444486f8a1014c104158c58028014c50c80501405b2d441c2418421514a41c119504184c00068134044ca02700049250c001249246ae82108422a14ef3c0820821ac637c2480c035a25a844a2de10ac61310a5bc9248dcf92491b9fc042108cabfc4444588ae808a036c0943a018042a088a74c2b2842141400210888990df08a088910b789888b89086884004081680cd9c6b912109c2728c42b500321035c408605d04119830002161320002892331a8a2460009248cc69249180011111820d70471810ad3000117131218d21161320002512466344594480009448cb789088c106b88888d1056042f0b0a28c1041044dcc00044446482b09258c56382108565000492862b0460448800058448483f0107704130001181120fc0a421138a35c5c2e0050140523
private def chargeTapePart141 : Nat := 0x213230f084211066541c10b42c280015125123502c92300086018700680431412ce8104104412f320e249246cea9a030180c140b47a4df00d8803788f4069000222302400049250da98888c891008888a89100a82c18423296f04f04d781316f28489085452c0512460009248d8d0890c918d0421d04a74c44dc885bc08a2e18081a2720e083c82098000c88890df2d202082630882a4242de11968128fc0c768104160c3f04444544800021088750952508888989125042d204e1296f0bcc108425000a422222437c22a422242de12d021084a3f0280c0210940012492460009249236363222222437c600b002040815a72de4924600044584488042109c30298616a00c30214e00105c4448878270a0210a0a80421a8422094000a08888910f1a08a890000e08368208260002302222443c2822a22440262262226440210b48109ca000273044109ca5546040204381ca70002880823d611934888c889000088951000124b1b5316213122ff161132000449246bfdd0810445cc93806100278806034a0102040815c0641c00088a0a91ff8421a98a00092c8dcf5502583010220ebfc444464489a421584250a8a804504a04104194c00021086e1094001249230001b8441094004088899291924924600092491ceb2492476b49248c0088908899000124923a0849248c00042108421915f98421084372ba80842108431280
private def chargeTapePart142 : Nat := 0x4228430c2262224a42aa108437094000421804c22b9e08564085456f422222e4400049248c0012492373e10842113c8500022222a447ce2224226400049248e82124924600092491d04111111522000111114123e71111151239f1111162200024924600092491b9f1111141239f02026a28020363437a042041047b4c0004444588ffc21284352b9f2492300049248e8204c06030180fba97fe2222230400022222a47fe108423a140012494373e082083c9a4102082083c9a41124a1c822492860009248e4112491d232892460009248e918888b91cf8421d04a000924918002492300249248c00124918012492300049246e7c445c48e78210ac815140008a108a11bd0889b1000042108421a1400088888b11ff9249230000580b3b504e059f0ac00044108c342c5b249248c0008a08a0928f044108c21a162d888888c91ff8888888b1000088888a11ff8208e09a1c065ba22a42640004a248d8d0481088332a395112132000249246d4c4468448804c04804106331552c92300089248cdf0208294e6000226c22473c49248d008422086a521a2c622224000510421091652c01822020822d2620e0840aa08aa12620e14081317809c7e01023dd815e71f83084a108a050002242222c420e03152a10c030180d3091f81325810940010c708428296020a0c10418cc41c16417c104c0002d0842c2b50141114120002111
private def chargeTapePart143 : Nat := 0x102714824101663828150711422a4228410c22a64400051248c2b856b09425000a2a2424146a82424126040af02900a638001111a1200011118120d711165120c408521384e51881304a16944e888b890001c0889000288888910f1249233884b8421094b78c210cc451ae4944635c2108741280011117120d79c104140130a48113120930b828304a00161304a12945209890a904e9248da3105820b2818c312491b3a71214218416072011871f8a2222a40003331d2c08194a1e38111221e51161122012494466180ad020648538d70a8c10aca001250842928d104d681501300004d04154158c000210ae25000082882d027986b8209a0aa0ac61a21304290a4a3448408a850012422440004222304472f0c814e04eca48448548b68240a1c258d08045c4c480011248d7fc0889912732010957fa2491aff1111b22283091800649236524923000492373f7084211157f8888a8916202b0210282864020c60ac0980038a08906b00c06be01ccc0691aec62222400049248d00888d08907e0888c89000088b08907e04290bc251ae13302a09462023820820da6000308602084a521a22230240002222c2473c89248da80b088891340f24c0302824068549be0384082020c99cdf1c082082194f98b0088908c100002082883318c30252041010724e7780816c041c238000a821604254026084e10a8853bc4222a24000222
private def chargeTapePart144 : Nat := 0xa19b1112117200011111721090202dd1c0240fc11511120fc2410490660cc000444858484a085444c483f0a24918fc111921200024a2463f2a04b08104330a4121118209d113118200020421205e5000222242a42661085c2084e500010ac41085451f6c0842c08ca00092491800249246e7879c204104a30001512112000449246bfc684444887844844608000104104107430001111111125a4020408102040f43be1111111823e104104104107430001111111823e188104104158cec5504118106032c8111111422c88111112221e1113312218631161320002512465bc212862309400090b088907e090a889900008270842b1946b89088b0905618988a10000340a420480cd53248000410930c1061300004134204150544c344081021f30d0271f8108450104c5000222c222641f82242c2240001104e10ac651ae282482240004924919bd04a04c31704c6f40bf34040a1047000d30427084a6f844488c486f433108611948285630b041280048c29104251f848809a2920a860002262242842aa1185e2084a51f8082990094998000a1089210de9a28298239a6324226822442de08e48710a0987e08414042d1946b85044c18502ecd8138ac08c2c0a423289d084a12ac6128001121251120ac0c08109c25000131821510a00084c4508835c10444436c93000111315220d706fc802026848538a45c30103029431
private def chargeTapePart145 : Nat := 0x40820f064720f4082098005088911228888b911c92494300049248e628888d11df1248edd12491801249180111111a20001111723be249436702c222843ea2222e41a0222344000492c64a044491084a09248c0012491ab70e421094be8459084a0006444485f5660104d316f11b20001615239e2113522f013115212811112720d01112a209d70049812e5ce0009248c5614088900032491a451111822011161621f514141121f521181220fc251231f96201964060d17a400124918fc084a709ce228001121612000111411620d70180c061fea00d23f044464448000445844483f044858480004450458835c4209821894562d020411e6071ae49288c00088988a906b8441285a728ac1123133120ac08ce12116511602636f43c0009802630641f7b853b0240854228a70561814490cc00058844c80014320484104a2904c44c54822c810958728812491800084370944092511800141721bd0f00c720301e79241c4459880009448dcf924918002492373e4b2460009248d4d1088c10de888a290d8856b30425000a0a8a1094b6a07824020a262c0cd01b0c066201a4b20a898990b79808c08e630625822242c41a2492c60009248cde88908b1000124943250492464a0444518800021084750940008a09890001249432cc24222e41ae222230241581084c671448842721123280026118000843809400088b890de928
private def chargeTapePart146 : Nat := 0x38212042119452089088c1048940822ca08e61f849448c7e5d81030117810420521249231f8a0208a0820bc6000222222c412222e22440004a248c43090888b904360806073080c060b48a42492463f04464483f0a10864128fc24a231f822e222410cdd0180c70036ea400124b18a31217112086084c1a84a000230a821714430602600d80608e1bc11db68104c1b0e270029a0f43748561058e0941785a40a8250002222e840000820ee098000888a9901502e020bc09811b090a09011a502cd081381f24918002491b1b2492300049246b6a8444486f8a288cbf0ba89043128918002491886544003018021009c001248c7e2a210c492c60009248c430d09102e04372940018461724844815c92460009248c2b888d09025c20ae20460804963000492334a42222e400049286218444e48140c5444800092462189448c001248c43124b185705f70160b480071111205708421164a000444460810493060009250c2b888d10006b040881c53c18890be9248c001258c000890c11cf8908d11c2018801832b45a000088a0b11c20888d0900014a52a8a000460444948c9248e919249230004924748c9248dcf842108455280011111823be0482010080fef52e7c4445c48e7c8450c88ce01041185bcc8e4c246001924742c924600092460041a41404346502fc00a054d11404342cc51911200058425496329888b119b0
private def chargeTapePart147 : Nat := 0x8430208d2291124918cd984212842500049248c7e12512310c49248c43044140625102a09423504a000925118a305504b04654c0012120469084a28c48450548244e1c110e04250c000844c4548244081a0219c08d94ba43a082508547287460c21394a1c0a248c001249198d68961094000908d11568888c91290888c91cf92491b9f1111a239f249286e7c1041a014cc808e10c4250006820be09e640410852e294ea9249198d60423488a5bc9248cc6188a890c61248d0175010102058120521249198c24919c028924600044c54486309249196fe883c06030a011229046044828c924600092460049248c00124918012491cb12492373c4924680ae308425195b82082098521308c51840205aa93470008a246000484608ab4844608948210c505404222a8644044224a243181c0421288611a112000161115208548430084a1bc39084a001c4444821421286650de08208255e6000222250428626222840004a248c98164918cb1070109465d0500ba6a80b814863b052144918cb11a112130022883d370224980c38084a32c14c1a0c28c92891800112511213008458084a32dc8808dc08138caa20d3810208e2904c5c4828c1a4104334c00021385e128002892300049246d404446488089248c0012491b9f113151220224a2300022626244022422504286e6222441f890c82228860902108665000156084582098
private def chargeTapePart148 : Nat := 0x20a02508ca519a130461144a244444444c800044444608800e04104106a32c810421086a5590082082083a19000421086a229c00b02130c652de54081022e90538fc11613120cd0206505029c09c0008b0898906694492319a2085e1414000441086420940004210b049094face02053810204ed40924923000492491b943111511239e249248dcf020820a5084098e00208231630ce18a1010105810a4f0499a07e0481089a1294000561205042800041c08103b809c000888c0890fa86a67c0810204ed408c844448d409249236a034b421084a000924923728492491b9f08421984253ea622222246a0492491b9f041041d0104c7d40810205501a07380a224264432442222a2441f822a2622419a10b0213046500008240628349800090888b907e08417042828cd1151131120cd098211862512213e7820902180030c108c2219452108908b9048889488900012512310c188421284a001844484448290444845c824410412010703086112111820860cc61084a0000c11204081607000d104210a8a2157001cb00145c5c005500012125120a34048f088a21894491800249246000444460888a44444554877447410412cb31be411122421b20842210e252501084310a4a3f044037f01d0a072324668a0989106684310a42519ab8209a092498df12492466e022084330947e0a144082902619a282262419b0b4000c0
private def chargeTapePart149 : Nat := 0x20001112172185131113216f1cc21104a3352108645146158c2b29852492330a4924661444445480009249196f2492330ad0842169400124b18a33911120006492310a3022640e0a284610a8a000924a18a312612220000664c104104c00104844448d41444444489b821a0421094001249246e7a50530410413000249248dcf60210842129be13c05014056247e6614614210a881514c28f0274096465ce0004c484c885508108da41947e0a8988906682e8219e28660002a22622419a89248c6692892310c24222a410c555a2c0e060a810ae22222410a298421294383088b10358b0a0902b9a89890002249185708461b04a00048604480c850dd05630000ab40a34c04e0b104d0880a84446c80009246000924615c4445c80bc70448002210852504ee22c4044b084ab094001259182312b120002219200008929294a000a448c2f0a9820a87180004a1984a0000a3c02bec0ab84800185a10a8a2142a0854728744111432074096a109400140889042b088b104082f920a260e005b8f0278a9c00099288900004824042c2800214111520864412450410d930001211115209178427204250004a248c668a898890430500209e4026000c084c3084251481094610b4a245204904504168c00048444548244a118422814430204401021374e00021584c1218a0000501467014458912050fc121116320fc1082d09c8519a
private def chargeTapePart150 : Nat := 0x139500820a20c2090637a0820a00c0418000898b0910de820920a2e08630a1090e168c2500011942a08c2537a2824027b0202630a8084210b4a000444484c8e7c444444c8b0c210843619400088888c100012492300249248dcf888888a11cf88888a89161888c8889000088888891000124924735c92492373e1086e1084a80445844448804c10860109400088a888913e0426784212a0104744106204c6f42148421794000a0888a91619421684272a7c28924600009e020408b9c04f0708444544907092492373e49248c000908888a12b712492475b81041d01043327c0b901084a546c0a4502e02098000e0c09020826000108701084a000444444448000924923002492491b9f0b704104104c00184444448bfc445c44489f0590444488d8c8544448804230a0218140008988b090dead62d80a0296c930581328b79c230882b28cf24928621821086e22856411132200024924600092491adc0843408ca6f49249196f2492330a15208209e60010222640b90d1830a201833800249248c434888889038124a230ae49288c2b0a0a109000188990902b9461085632800085660844528001142111220cd132111220cd684e1088c510d51842108ca2144444504821816c105d08c1ad8108582285707104a041303d78461304a0f4206105604c0005c504817021206612800249446614210903528001112182185111219
private def chargeTapePart151 : Nat := 0x1a040884a15b813a920204081021b81c0005e10842728003111111123550410416c319732590410413e504d35c92491cd7249248c001249239ae2222222a4000222222648801084220a94573e108421229454a408208221b38260001084214c0a00021084270b0adc8684444800092492300049248e78088889891cf92492300049248c00124918012492373e49248c009249246e7c4604480009249180024924600446444449018544444901827084218940018888b91d704210870500022222c473e040f8020408138001611112417a11111239f020408102040f43800084210866575c49248c000888888992b7088888a123f12492460004444444c91f82108421c15d704210842189400088888b91d704210843828001111116239f04104104b65333541111131239fa11111239f020408106040f43800084210866575c10842108625000222222e475c222222c473e1084260b4456501084222b8254a42084210ad450002222226644a422222284000492491b9f18c210843428002111411422591111119200024928761421084362800084210b5059ae04081020408b68d0e000444444cc90cc444444988000444444c90cc2108421a166b9249239ae1084211294573e030180c060301be5de94a42222228844a41084220c0a538c0820a00be418000898b0910de84210e0250005084210c8a00044444588948210b82
private def chargeTapePart152 : Nat := 0xec0821094e7a08b8900012491b0e3116122000249246c39045c4480004454448c3892491b0e021f681021ce6f892891800249246c3822b042329be19111121be041075041300011a11121be0b421684a6f4226042c280015115121bd30426518a60821110cf2928113124221280902433ca00084489884a1e10888829040ac82198451f81085010c0a00044c458486f421485e1094001249246e7dc4444448bfc1041d4104132360205701940409d00898a88891008428085a1280013115112201204270b42537a0824820a2e18c29449231f80b40b2082299ca1898888a11b9089088c1000088888a0916194088889000308888891228888c0891008661094212800421111122ff91111112245111111212000249248e7288888a191cf888889890001249246e7c924923002222222244000492491cec08421b042573c492491b9e08421b042540210ad61088a7d40810209eba02700010856a084a7d4104e3816c131bd084c1528212800094284042129f5204c60ac2129bd0240801027d9073985141112320000842a305450002286282437a09a08e09aa98c290a089190b7898889190b78e13609220c2187e098888a106782782284190b98000988889210679088889906784210c9250e80d002402402426a0376485d6c000130421904a00092491800249246e7c107904104cd5415d804104a335028b0410476c132c3
private def chargeTapePart153 : Nat := 0x40421484a804c444c44880445054488550924a180024928600048444608b1092491d7711118200024943a3a49248e8e84210982f280011121623be94128304704cbfc444446489a444584888804a14105464130001113141215408490284251f81120610b4a35c2123c25094000930908907e1c210c02228003202150425000622622244022222a2442a862222e24000222228242a810c025084a3f022404616946b88c11043228ad21171320a35151220866c0470502582973800249248c648208490c0b831800088988a8906b8890898906bb8212082611400124924635c251050249443090b098900010a890910430621105250d62865820a8b180005c720445000a62422410cac0ab02545813800289246285c138481288603259a14030320408523c4108ca510a0b2202082c98002c4108d0128831121145208151540202292c406b0c861090a001b1010416c130831131412207d161312206b41211620560842c694179035084250002e2222407aa820c01846064154022280031511205793111203d2111920320842c684a0bd7197041085300025111120a24492310c20842171ca0009251187480502084a000a248c66b4260842528002892463350444908218581342c8ac1a7000108429894000889b090de860824a2e18c28891a990c108d88900004560842500026a22400049246c389648c00188a8918712491b
private def chargeTapePart154 : Nat := 0x6602418aa0b2c04d9202b4e000844c85484a18c444883344584884800044c444483f0924918fc6c224608f308611118208120105230150c000444c8508518944844883f1124918fc2492310c2223640ac892860014c4444800092491886911112070249430ae492861589248c0012491801084210e4b0fc9258e1f9248c00124a18002492872689248e4d12491800084250c8a0004484549028259848574e22a6a4000286a477c2a6a473e4254459889230004963598223444a422234400170581024809e63924923a72108436095fe12591bfc084214c0a000445188ef810441ef32cc44a23000492c6b305c54488d42c884a000a64674ca2866c83340ca001cc4448590845cc8519604106631b211217200011611520001318122352512468d4484454867c410858b28002492300022232421a108568394868621104e5000e22226414859246288331050510c0921c209c60004928600021084732800a0421204abfc4444548b104584848804c445c480009251195418131120fc20067813204e00045c48483f02808c216946b8c2138430280008649094000b09891a8218408465634108c21b140012494356a608492094aa14610b4212800111141121541113117210d21827484a00084c4c48550449c8483f0680860109400188b08890b78a08a88900004127a02f1200b0160ed68d881884210951b02c3e082082643c6
private def chargeTapePart155 : Nat := 0x888b109092494324223224414620216808260002302240d62823040ac1685c10940028a889035944918571b8140ba10ea41908ab101781527d1113800206a1094000b888901ea821808a0c8e44448001124621844445880009250c40964918004492310c1a8c2109400408888912288b888911b0a08b890fa94f82882098df0b8a08900028988890df0463620252a818321840261f8710421618a0009249230002222232481e108421b95df042108438280011111823be085e10acae7892491b9e249246e78107504204c0004c4444c8e7844445108a640510bc050051b1c1a518d8608255027c082380081311121cf08104f04194c0004445c448000445044488d844c445c8758121904105a31b251181084a000121704105930001a421085453645084210c0a00021084210c4a000444445c8ef8444444c8ad48444454800092492356a198421088a6f88454450800092492353411c821088a6f9c44444c8d40644444488d84450444480004484445c903c2208421a15df09c0320640c819033b8d6e7c1020408102e67000222222e473e18842109cad4104444488d4031384210951b0303580810280e0002180421315a808b088911a80a0888911a8108b888914d0b98888911b1a174c0810204e6f82388421114000b0888890df1c210ac272982084612c02500024224c2430a208583504a5bd4814e2809f0472c809e22
private def chargeTapePart156 : Nat := 0xc8dca8080808080b2d08dc44444c48e76a1084210957f9249246e74444446088dc210d821088a00044604444880421684210a0a804504445483ac130104180e3197086810842428001711112120fc2c15410413c73000211121142000249248dcf888888891151057b6030180c060349e0911111121e0884210842229be0856308428296f13111131216f04130104180e31970412a70410473000091c10846228fc1411111520eb20601084a51462a2224410c62226240ae10870128250dc21084a002444444809c9648c1286a108425001022222404e4b246094644448074c108e250322c22a402e82286402e0b8593c3e784800151820004591832b11120002512337a077010230e7924444487904464486f5e10b0253405c00a0098b783282982098000b8a0890b7a8988990b78888c905b84216b4a15c4c644800096461ac31085250ae1a842628001811320cd24923000492467d48846480004484588000924a1ae311612122350a4410c4a0009248c00020820f20991a888b08911a90888a9094324918cd24963250492467d4c4445484a09248c9412892300049248cfacc610842519590842109452088b89051b90205c811070004b24628c820a02f2800153112200078427208250004a248c668a8988904322492310ce28720482404bb6a10222262c4102bc1320468e1ac44445c8000c1a8425000160821694b189
private def chargeTapePart157 : Nat := 0x82e991c988889911c8433084c50002c2224437c82e22242de28222842aa50882123ca41d66084e128cd2a111200071111211e11813120fc11412420f0249231e0e23a047814321c81484a248c5c0908c103d9248c0008230e0a14ca2086a5000c222c40764943000494303a19852500021e8204d4e0011286200924615c5050c80009248c2bef02202023827309182564a181d309181708424a940008894100c88b8990001449181d02032f5902026d40002810410ea04c0004445c448910210a6210950084210a601280008427684254021095210aca7b0083633b380603039fd26f4049400553f85000901236d60008178821188a3f04c4445083ada408421210a0009249231d606060607c42280cc3022264001108421098a000924918eb0844108ec5000222222a41d649250c75c8210842628002492463ac924a1886384810a8a500022224284000492491b5311221162197111113221970410ed04120c000460448483f030412470524ccd3810410490565cc0002108481424ad38444444c80000810204f9802f4ed4c08102182811784e8fc21784210a8a0000c5137018152a48002142c0846570220e421094000a0888991cf8481084322b4e2492460004458448000924923a8a222222e48f8230226480a10c421104a50002a22224480a492491b4e02900bd0204b9e0d98a089120db821084272aff0410410c1cc
private def chargeTapePart158 : Nat := 0xa02b920980e8e092228a980c0b30046cc3800312812011022e2011c80e0006d08c26281452044310c4ce044454490804503608c500c087a23568000623040322c2a402e2a2a64000109e422800131712019228493140b8b8a100024491886030303f541d81251620002141520f044923000494372249246e449258ccc02d9e0a20980000a2b0602801400a00c097b69be711111321be2810c106f3000111118223924923706222a26440208379808262de158c210a8a5544d8444800090444c485bd9248c0012491b9f111a122011116112201084270cca660210983128001113162198085e10aca000a2491800094211062500010ad21084a00092491c9c331111239f1812112350085e1084a5000282222246a0422222e4542894460009248dcf8c888900014491c9c0c10410743384111182000249286e10104c04106d31e62494300022624e44722282c4000496460004510848c6044844548000924a1c3c11811120002492393849250dcf8358209c60010222646be22e42246a012882859550944a18001013c11a3323911311821e69502740500a06802933acdf050a040f13800204e10bca0004c445888e4212862128002494468042c08c28194b785ec084a0018a08c22295815111520002492300049246e7c300842a2b50249248c0012492300249248dcf92492300049248dcf8c888891a8140ae082c996b02e82
private def chargeTapePart159 : Nat := 0x8081c1d06f8845044480004490444868845c444484642140601094000f3a06381020429c0003282502082398b788c1084228140004210905328001111217235361111142329085c1084642a970501410413d3300024924600092491df0249248ed104083a020826000a2222224a46422222244a1c10843808425000222a222248a6109a41084af54924923a1c110435084a00054444444948c4454444914c204107504104c0002109a41084af542173021095e30408408390209800042109621095ea8421730212bc60842b484212800115411123c631111133233c0413410410e4322812111115222809061504282800111131132201099047401045316f2844d084212919098816842518a12ac2a0842500004081a0a008102700010bd0108425194082e9e4820826000161881084251940aa1960ac08260009114614842518a122428084251743304ca084a28cc490448218211d021285725124615c10e03500910a7072222242a240002222226410c10952409c412800084414842e2800088270842b28d9088255042828c508487184c2094628465084836144884c8239a08251800282328c24084a290448448948244c0c704c04510f30001213111420911418811032cc1ac090038c0810c7072200ad020a281382b0261f814a04e090158124138b3000085c1304e50001604a1098a09d4120426294138920a9101090
private def chargeTapePart160 : Nat := 0x108435084a00023604211842500024222222493882222222473e2222422e46a6222c2242452e040950204085c073d610942108665000040c040404053ca280001084210bd056a6492491800249248c00a02118428215a8040820820c69180008888b0928f1249247478444485088d4c2108601090a0002109c2113ca8f82408601090a000404138104484c8d021090210cca7ac4484445c87ad5060205502046c11cde820c22a408460001688e1084a729220942a094de82b04402782498002421184c1214c9854309423184a5bc4c4484880004444445889dc4c444548800084445088f842108421a1400088888a911cf8888888b9000088888a91f0888888b11cf810204081a66449dae88888888919e088888c090fe86c1084210940028888890001249246e7c2108421a95ae8421084352b5d249248daec20820820a2098df02e825029826000b08481404a64c2b184c1184a5bca208c2111945200608581084a518a224224a41121088220b8a500022222c440c442e2224000138c6e088a000484504482184449044821844a04481ac06273310180607d400046444480005cc44484f846044484f85844848a5c446844800045cc4484f85144448464844450c8d4c92491800249248d9990d20842518a168561094000a0a0890431032084212800113111122010511810504cc000c4444cc8cf045044448a5f387008
private def chargeTapePart161 : Nat := 0xd05c1484253b44222228429978e082088098df12492466e021a04210947e0581088214947e098b0891000108a08910b7c026104222912112811120fc0a02f084a000c4544485be21308212912191111200061111122ff1511112297203068281316f38426704a0009289196f11281120fc7629381020469c708109a4814c81012000073605c850204a9c628f0067d5780c068a48b21311432086184221d0a15c9248c003c4908425000512462e8a24918002492310c4924615fb40c0c140d00f092460009246e7e44448782c444486744115c25000222e22432e22282c40ae10d0212141c92492300049248c000473084212800117111120ba2892462e8944444480009249188624924615c92491857086810902507208a0821e60980008888b89062c40821240821985204213043128913c104804125630000a02178465000124c23088a00086044480004458448a5c94491a9725124600092491a97a8c21084a6f845484c864824a046128fc261111220fc41114112000249248cdc0c08888907e14a909421280018c04604104f44c508204604109568230000810490420a60cc0002108c210b4253d6108c210a14129eb02500d4020499c0004a1a8421280008425084322800115111112249c04704104106d33e9126111111200012111111249c11111111720001111111523e911121117235321611121229708421a84a5
private def chargeTapePart162 : Nat := 0x4418027224110421910251f822222c4241f81084280882b28d80b4610a44128005882109c4128e10d40412c10c13cc334e1090210a8a2c821284210bca218230a42109ca2184130421238a1e591c1041151307040421129050ae08208303260560820830320980014660942a28001211214208627111220706111122057c0421088a0f0210849509419010e041406408e0ac2108438094000ca12842b2800249286218448464800044588c483a8444d0480009258c0012512337a108ce40b4a4084448648000211286719475010204081ec740c22223043fa22362400022c222437a28c22400051246a5c410c02829bd24a2300049250ca92426085453141104226a4a36008081db0082d24bd000044844608000484445883a811ec04604c000a2491a9708421305e52a408208a08381875042108c372800111111720ea088217852518a2262426400049249198a111191120c51042a084e428c5084e1095c51221184a6604a15c1011c040e40a706422222e2406420842c484a0ac2d0a0c12824020244b20203400064104e04148c00044c45082c8704104904198c0004444845c84044468448000450445487ac08470824083441000037820420d5322611131112000249247238240c8812c8e090322042591c4a248e470b908911cf8889c0900008930891cf05410843029eb18481086252985204210b4a0004909821394e
private def chargeTapePart163 : Nat := 0x88214044b28d80a040a4260423838b2113211520b2014054ec0529405085ea50b2085012042c28b26004b8118041a438a461423084e51240ac5823020a2600089008a0820985985210220842569443a502c05010208d9c000a8888990493c2308429288608821084cf288604d3411c10814cc000c13046108505164a284610842728a42114111320a370104704108154c0004484445082c946036800cda1601a46681008080968147859720c5142a08428084a000844444508000444444488bb045c4484485bc4c4444c4485bc21a042328001711112429111181200024924748439084212c2904104124184934e51121113124e5249248efa089889292728368208408c11a14a82f084412c03111311320001111812546249248ea00421804212140008a88891201842a08c210aca000504444508f8c68810410432cc0006444444800105444448b40360842109513042108427616c512492473941041041042dcce4821b84210940002f82082082a99683888888911130421c04212800086210842329da090210842f28001111111322a0084350842429da04164104105c31d102f97810204088380059104104105231be2282108d01296f04c04106d041300020421704610947e05413044141466820820a80880b86000c0004809012026000cd012b00010dc21084250000b80820820ae637c7184210a8253155c081020
private def chargeTapePart164 : Nat := 0x10b481184e50002284222441f84924918fc04198c048300011621220fc0207881020419c000c8888890df188888890000421084342b9f249248dcf924924600092492373e198421084a6f96041041063318a4b02135e02023c41532892463f092491800249246bf064444486f9504204188c628449850854c45c84488000064701c68b2031ca47e12492460009249235f83222222437ca82084083118c504211b0282953121621220fc114211120fc12181120a358c2b084222800114111120a30e421084a1ac2250421614000a088a90310c888910000a54041011ed8e00101084235943c9318208209a6000c222226410a18942108ca1c02820901098a000e1208e1094a28d084c44c8248b0b0c58082024159c000c450842449443811604083027a79c000209a382102a2260000280a02a845480a02beaa164108504085851641098610850728b2048141041360308708504085850003ca082082518003888889108908888b9107e38210854228e102040b2340432538cdf00202040202034000249248d00820820da0920987e01620c0810304e8050444544880444844548c75234104105c318a2111124218a084210d4250002222e24241f8082282a0223660003784a1090a00184844488448445449080001041d010413000118111121be05504104188c628c208561494b7888a08990b784412862428fc112116220fc
private def chargeTapePart165 : Nat := 0x249246e7c92491b51041d41041300017111121da113171200024a2388642a226473e24222e46a2302222452e4e008208463b448222642de4084211c8a3614b0842728c56a04e01020d41c0009888a1059108893902b842108705064110661090a0002170822394358a888b1031042a0844c280014111520622514300049248c001249232a64924654c9450c43124918869824c104c2105c454854c2198421294000c2108432280011111142252041a410410ca31be05b0410415c731be41411122000249248da808888893112902082082117399290101010101815d9b20e8808c0477fe011808c0901722ddb4df0a88888917e8988888917e8781718101018120df00af000a0280c02b2039a8df0c888890001249246bb092491b9f111111522ec041041041dcc74421c84212800211111422ec2492460014444444800021084210c4b06844444648f589249235d8c4222246a049248dcf8103b8081021ce6f80c202040816e737d008421198a9d42188421294000b88888910df1c21684262afd249248d7e84580842129be08aa1084250002e22222437ca084210b465338082d02382a9800056118521114b7820b808eb82600005601160519d396f11118120001115111220101440510144051da641461b71c804444584488042109821814ce01135c096020ce00033d02400815072de90228209e60e62dc284222441f8
private def chargeTapePart166 : Nat := 0x180011111111239f0842140c6c28000842138c6a2d041111211225041611111242c1311111239f111181122d3249248c000888b08916986413842128005121112408449246e7c92491b9f041041d0104c8c092491800249248dcf88888b90000888a089169842108436280008421305e54a01085810a425460040c202d809c00042d0ac2543eba60a0082099039249246000445c4448b4c1041dc104132303804b8102048b339de1181111200051111142350249248db608a88889118020e80820826000222222c4000222c22445a62820e2082218001249246db0445844488c03130421094df263820820a4718df020b658209e60002c24226433c11a48109ca50000825c268209800042469421299e5c650120104c64c6808c21310a678c2412040812294e508271342129400079303a5810111a6a000102808424414a104c208529114870b5eb5d8076135923615012805db0076e1f85084411342516c262224a4112084b82082b10600015046321c450d4808469384a189704115b04c0c82180501280011283084a000b248c3832491857c04210941e0421092a506449248c00124918860597c110c0015c444833492491b7c084210aa052a4228228400022c2224000262224642a40c0858205a1c0008b088914b842d08541296f1151142000116111200013111242152249246d4412c1041b4c00084446086289249180
private def chargeTapePart167 : Nat := 0x40580c163460f0272de10c0290940005a13842129ca0a82168425000492491800811111122ff249248dc9100dc082082600049248c00508888917f92492373e3022222443e4086c10940008c088910f8541085a54028222a2244029084a10a8a6f0105c04a05230000ac24084e52993481046041317317005314504615204c5bc04ae90120280480958688960002f08541280061141112207084c10848d29de25124600092491b50988210842540e10842109a653bc04040406040510d4838a082482082ca8638a492491800115111122d3084770842500022302224460408c33094000888b891a8088a8891a81251230002242a245a649288c00124a235a62223424460086eb00820990f84226842a2800111611422300a901084c12a1f14311112000249248dcf8457104212800249248da80421b0825000226222446a01184210d4a9403018e040815404e87c10740410413000249246e7c92491800249246e7c4644444887c2180421514000561084270950f82082f820ae09800088888c09000088888a891cf8b888889000188888891cf8821a84212b50116111123500942d084612ad31151111200013111111235008421086c500049248c0012492373e083b8208260004924918010cc21084e589a10d821084a0001381041041accf849010204081ca7744222222e473e2c08136040ce0274a0222222a2473e49249
private def chargeTapePart168 : Nat := 0x10444280011211111235008821086412a3104110104105d4cc00022084210ace54421084210a1452a2111111217200011111182000249248c000888889091cf888888928913f04210a43128001111214239f041041201420300008421184cb2b611111111420001111121225041111611242707070707c60713439f04104104b0683000111121823a2084212864573ec0208608c594119a80888891891be9249230002222244246f2222222840001084210d02500022222248446c222222222400049249180011111111123610842131d210952800a1640300b80a05bb74052d1a042e08824215a80908888891a80821084320951a0432084210940005a10842a0950f830020820b209800020e4082082098000431084210950f85810842a0950f888890990000888889191bca202040810251a0d39eb0b4220854228001404101021c0e53a31249248c000421084382a34084210843729eb0842108432280008424086c5000222222a484f38218209a67742222c22473e178421094a0018444488ee84444c448e7cc1084a10a4ab9892492373e22222242400022222230446249249180011111182234111111921eb51111112000249246e7c92492373e2222222e43d6a808142044883404e6f0210982c404a0002109429304a6f024084a151ca00010413c14d73000084c13842929eb0412412c158e31bc1211214321bc1
private def chargeTapePart169 : Nat := 0x414c130001404281021c0e53a3111114112000249248dcf042108421b94f58421084219140012492460009249236a0222223243d6a226222400049248dcf1249246e784444445c87ac210842151d0538a132021684a0001b8104c04132ff411111122ff041cc204108c87c806e04204130002494460004445c48e7aa1084262aff249246e786044444887c21585a1094001002040e7087000223222443e082c820be640214842b084a80493812d114404c6f00a302700816e70001384c10aca6f0c488488486e010410b504c0004446448805c10b021094f5042508526394de04812842a39400090908a190de0c2318483214a6e02a0b421094001021b0425000230222443e15042d09500a08a8889100a4250842a29bc022898102045255c728419882108425000e084214842540e108421095a429eb084210864128001111117121eb1311111235010421085882a2151111212000249248dcf820820820ee098e2842148426504a71421a042109400017a0408102e809cdf02182082124c166000108481a0445000108c2f084458582228822484e282c82d02199cf888b08900004240d4222800111111612587711111112000111111132587084210d4212d1d1218111242c088290a42128001131311242711411121235011311112000113111120001211111522a90180c5606018137a034800140660114045113b500843
private def chargeTapePart170 : Nat := 0x4444448c947c5c4444490b0a4444490b081984210940005c1084280961620888919204888898b9000088888990001249238e249288dcf888909191cf8421186a500010882f094ae78210bc282b50113121223500902168426280021115112239e04109f4010473000112111112350088210b0e12a310438020414cc00010411c406f3000112121612250084217a0250002226422446a0108c22086854a0086084082bbc6462108821085c92800088210842b3951084308200809a9d0d80a10f8908888a900008a89910001249236a02222222240001084210870592a040810205847027842108425a04af84444584800044446491ac444464491ac92511c6b0410412c1a813000111217123e1111112712000111125123e1111111620001111113246b19111223c70c82109025000c22242478e1084a1904ae7c4c448448d40105b08e04718cd40484444448d404444444c8ac4924923000492491b9e086610842543e10c821084250000b20820820b8641610d8210940002f821028920990f924943000492491b7908421106c54621084210d4a0008444460800092491dd324924774e04444492744444458918492492373c492491800249248dcf088888c1118820e4084082098000431084210950f82c020820a849905842f084214940002b0208209a9190f8888b0990000889889191bca202080810251a0d39eb05904d0
private def chargeTapePart171 : Nat := 0xa10413427289246a00910188c04c000458844864806358d80ce2220b247e0c1d180813a700024e22641f82a2242641f84944600092491ab411281120001cc25084a002048444881c924918002492872c02108477280002040811e0739c00020820820ee6000108421c04b3941041041e4130001111131224e504104114198a342a04104305394cf84498444c88040b9021c0b839bc224214842500062262224378082202b8eb988705610944528fc0404081020579f4a700005901020409f4a700049250c000422a04220952806014042128002492460051248e65124924600092491cec294a5294a0009248c00128923994492473289249180024924732ac44448ee892491b9f312211122350249248dcf1208a08320e600148208211e693a22222c448c2492491b9e08422085692a211a111120007111111220708421084af29de08421086c5000222223043bc082082082eae638a222a624000222c624000492491df0249248ed892492476c410410410793504115111324d11111113125d31111111125b11111111225b1020408102080f13d041151111324d11217111242c1121711120001114111242c1114111120001131111242c114211212350251246d4044c48448000484444548aa40500b1501500547f4b602968c492891800249246d4044446094b84444688000444448c947c81984212800041041041dcc000
private def chargeTapePart172 : Nat := 0x4454877854444508000d04105404b24c4f584484848334444548800006032237c060367249e9888a910000308208289060000ba402082998002c610842829931ac2130423296f48104904105a3142249248c8705c108c2309400288888889065020a008309460002242282427b110c21204a3283b8104114230a48111111120a404154304374c244e813a0c08324a0e000640854a094001088a209087042d098c128fc6414c120804c3a1b9c022c18c0634e328780808097d8071000044451488438106304158c0002e08421494df124918002492373e10e021094df017a040817a7378232222240001684210a8a87c09f18040849275cc51248c000421904213140008b888991de0430084262b9f211111422e62492460004a44448e7c92491b9f042dc104104c000180104105a321f041cc40413000249246d4041c04212a1f1191112000171111221f48421085a53d6a820820aa698de00cde2501bb8902e493d1411132000449246d40b0ce40701c07560d44923c1ac222424bd6492460009248ee288c09892a88d88892e920888b12e3842108705b26168421516c4183008485aa205381180639e96092a88928e8435084c50002c22244aa249248e8e8e08388209aba88a889892ba8b08889000188888a12e38a088a8930092492300049248f02b0210842b2dc70842108685b2670a821094b5d412c1047069352c0435
private def chargeTapePart173 : Nat := 0x4918002492460004584448b4c54444488c20108421294cf088c09100009021158102fce0002148421694a104a109ce3290e084210922500049248c000888889927b124923a8049248c0004210c4431940008b88900012491e23101041ac9361a11112342612041041b4418d7d7b041041361b24923c4d4084212170b8421106e500024222e24c2410842b08945bea492491cf6118111222912492460009248ea812494373e108421250a7ac61084372800249246a809248c0012494373e49248c000421804452a91111118200024924600092491800249248dcf888a8891148888888a90f590898989908024220898128b61113312000249236d8492864f4a1085091948712492321c136810224e000104105a6c3310e1211331210e02980810344e4f492491b6c2492864f7004104514230a4a11111209206c5406030e01d5e90001a0422088a001a108822404a29044444dc822416416430c13000191112200061111220ca11911120a40b421688a28d4454444828d404f08254c244210ac2b114000889899108703382482482619a2622c240002821020e66541022226443e1a8421114c9124a2327a2222222e4000492491800249248ea00b08889219188888b91cf820c00820aa0998383d02082099cfb08888991cf9249230001084210a1c556630222244000b0842108985418492491800249248dcf9249246e7c4444
private def chargeTapePart174 : Nat := 0x12494327af0846129474088c1089066842f18ca50002c242441d090884d19466ac2258c2128ca114111620b6111151520001111313210e084322048519ac021ae28229865018e880880220e29183010c10d004c290d4444c4828c2108c23904a000a20c421280011611121921211421213d0e240811c12c1c5b020820ae3b0621c2422626421c222222e2416c0821821a1198448898a0a100012020562c26700049288c0012492360eca2222443e1c04212a3024923000592468c20444448678108171d04c43844510884384444a4800061086e500049246a809248c000102051a4627522492460004444648bb021085502a3111111521eb1131313210004105a688310e111442210e3131620002494327b0422641d0302422419a0d40920926000222222a400028224a4000422226a44fc49248c0004210c881095188c210849228002492460001a4104e04c001e1084a119594924a2300022222282460e030180c2403019073694422222e422446249250e42090888a9000124923908224222646f21084210e0a7ac4444454c87acc1086412800041056056149310e0902609c47280009d4109ca00089a020548642727a222222e4000282222844500b008208ad980001f2818681a000488889119488888a0918380c0300c0300c43eb2a4501d0421094004088890919888888c0918385410844b2a280e021084a8c092
private def chargeTapePart175 : Nat := 0x21366000222222c4122118441144a2184504454821860444c81ac091e4c3c3c090000d408080b0d0648445c4864844c5484f4444d480009250c9e88c09106684029668838a30862121025000222e2400049248dcf06e10842543e7084211b0a77810410410f5314208421528a521c1084a11c4a00092491b9f03d40810204e002444444893ca2491800249238d422222a473e0ca08209e0990f83502082898000b8889910f92492300049248dcfa0888a8910312494373e49248dcff0082082098c9888908b10cc12492373e2e2226240001b84210950fa088890910f92492300049248dcfe02108425326108661104a5bc104c053509310e04598120808c33444c510480004844cc4843821094322af9249248d7c88888a900004210b44b293d020408166d079c870888a21108704618108128cd249246e7850445c84f421b842128001811112000249246000924923ae649248c008d0888910fa2492343e302222432449248dcf92492373e09a8820b4627a24601ac0491c6688b091090668a3888905184cb104e500026c22240001485a3184a001010ac6309466854910441194651e11c1821a60985b021aa08a0b86000108a85084a000c44c5880003708421280003d00810a04e87c210866109400088b8891de04390842573e25022445a649248c001289235a6ca2222443f022222433c22228e427a49250c9e98889b1
private def chargeTapePart176 : Nat := 0xa41084650002e222224443e222222224bae492491d1e111111112000249248e8f24210842259506124924600092492373c1b0421084a6f98444444c86f84444c4c80000440440444b0045e084c575d84f4810842a508a0004444510484384854488483f060444448000210c8213140008b888991cf8429604232b9e311211123501911111221f5111111221f58184104104c6482808c218149e820ea08208260003022222437c3022222400010bca1084a00045484448e7cc4444448d4033084210950f84210d42109400088a888921383c02082082643ea222222443eb03082082098c90a0a6c82382600028a242242de318581094a3f044c4488483f0485c444828c2b185620940002b8c0ae186600091852108425146209c210b4a2244c445482182188426280008c22106650002222230410c1a0425088a001c44844448290448445c824540411410826cc00044444588244230a42169443089888a90430b888990359088d10000888d10a09248c0012491b9f1605f816404e0009246e7c9248c000888c10ce032812fa6812b10f96491a1f16311200030c21914ce08d8890a985810bc2528222c26400022ce40001320254948a0b88a109a1090a910700465084cc280048563284250002a24224124e24622410c224226a410c0c1a17e341833800113411120861225111208610ca10b4250f21b2082f8260c4a0228210
private def chargeTapePart177 : Nat := 0x54f8121821784a804484450488044444c50c86e004a2010a4044315184be928a0920c2082698000c0b018209078461f82622222641c814102311c61280038481188c30945b05a1128212800511141120e81613111120ca484450856128b611128112000111151120fc684423842519410cca1084a290270704109104c2900b41a05a010a04e0002e09c61088a001444c444483282f20821084a29163084c11042514820019fc06252891934911204628e0870048c80f2f9028341a0571244286a108465000e222222414822222e4122a084210b8a0004444588244214842d28862512460004544888000a60843128001c1041555101310e0410c13cf0d131000328081020571c0004210843428000c8e1084256a0492491b5008421087253d78084210940012492373e222222e43d649248c0012492373e1a8421094df128923000492491b50111111112000249248ea31249246e7c4c444448d406108421a951a098888891cf944923000492491b9f249248dcf8681084212800704210854543ed084210a0a6f824684a131400128890990c91ea022820a862de1084213ccae645444448000810c421095008c29090812147e0988888907e0461684c12800111412120fc04106004d34c3f0445048883f2304904410110c2902308841a944490210a94228001111441210e0812c1a45300011511221200008c2c094a1280008
private def chargeTapePart178 : Nat := 0x8421a940004410842d3152904210842143ca8302108421438a0004444444d4883030411011ac3000084212842a31400088908a191eb042128429295cf84210844d4156902ab008e08e60000408156c47011c700010a56308cae941541607047339f405211846573ea2a822088ad40493780c08242758c30ea820820ae6000340421091255664020820828c06418218421085e5000108461099e50001084e10b82500022242282473e22c222400010ac21604a000060301fb0060301a6190421a84210940008888891100008888888900088888888900088888888927d08c0888892190a08a889213924924771026084260b0a0008444c548f80444444988dc445044448000484444508acc444444548830a2491800249248da81249246e7c104104107331d00410410410f3325211115112000111115112000111131124271111511239f1111311239f09c21085a56122222222e44a4222222c40002222226a46e6222222e4000492491800249248dcf8888888a1129042108561218a7402e084a1190a00008396040972a7000170421290a61d84448448861c92491b9f0204081e80419d0085a109427114000431084c128001711131219351112131219324924600092492373e108421a04a0004445c4448804104104f0583cc6e0114104d05534c0004c445c4800009402040e302740222228224000492491b9f086810844
private def chargeTapePart179 : Nat := 0x262222442de202702085106616c0900bc0a61185184292042359400042718422494720408208361a6000108421814a740c54444800092491afd15821084a6f9a04104158731be1412133216e09033088651f822a222241f80c1010205b0120c0e0002c0808c0086295000044584c800081085e82b9e1113121239e084210842c39400088888a991eb042108430495cf810206001028499dcf04240844d415690c661842c28002135312000251246d40216382109400054b084222b9f04104169d04130000842b6042574a10856c0844500022aa222474a10b02e084a0002a0b021115cfa0290a4212b9e4894c128108cd408c484548bec44604444800045c44448ec83408823095cfb021704212b9e16131112350183548702040ae380014f0c1041451327b09c21085e50004021020828c0641818a1020820e060002222223043bc51248c001249246d402108421c94e8020880820879992908b09890000206081710408ee784444444480009249239ea2282222473e058160c817d581605a9cf0888c0891cf0a0908991a80888888b9129088888b9000088c0889000088a08891cf0888888a1129042108561228a7402e084a1394002c2120422294c392892373c04201e8040833a010410500416903000131171120000250201c60409d008908a089100888988a190dc01022c081222ccb3394208104105b0483cc000411
private def chargeTapePart180 : Nat := 0x804e001f01140d38112758c108422a04a00044445448e7c107004118130001711111246c041c01046043300017111111246c31111612427030303b72e0c03439e11114152287084220866129c178421404a7282108c71204a4ec11c164128d04c3f0653a82128002341112216f2311116211b0cc61104a000904181104c00092891ab408ea3104a6f85c444486f90180421094b785211842d293b1141122120fc0903010c2514682222a400049250ccb3202040818e732c49250ccb0421984851f822a22241f9410180d420307a4651289231f882a082082b1800188888990cb0421a042428fc08561088e228fc09431084432800111711120001114111239e48114104909932a91141123239e04105d3cc300011153224b1249247768924a180024924762821085aa2ce50b426204658de17042719637820820ba79860002222a644962082f8279031800124924774c44444508000924923b121084216a8b3942d084c408cb1bcb04114390233df11211131234c088210d8212a313c104118729531961111112321960856f084a0002960421094cf1d210842a29963141113216f249248dcfd08888900012492373fa0842109598c08888919692a1084212800711111122302116111200028421884aa00444c4448a00279e01910060349be884610842537c10ac230a0a5bc104a06704730fc1216111120fc30561084a500
private def chargeTapePart181 : Nat := 0x48208808e6148242c22241463c08102b9e01380011114612100085a129c251f84304219140010888b108d86a3084a0005c44486f9124919be112117213b1821112000311111122a5043041041d0c0002108421904a7acc108602108aac6a10842211552888888c91cf9249246df444444444800021084210d8a82c3808425000c82082082e19cf92491b9f1111116235820421086c500049248c001249246e7c104104105974c77810413c14d63000111314421de6c104904b30c61c2a0a02809400308888900012492373e10843609500842108434280011111723bd2492874109248c0012491d922492300222222304a08e22222487c22222a473e22c222458c82c222400051248d630da10ac253d4082083b0260002223224403222222400049248dcf84210e0254022c22a243d482262624370a22222400049248dce888c889100c02148425394037d00ca80301a91264d8109021414c9b008c082318498b78a08910907e1841186050001022020c0998f59249230004924747892c8dcfa88a8928e0a8888900012491c6c111a1239b0ec210940040082a0229963124923000a2222248d849248dcf888a0a91438208608329c6383022824394108c90208a4ec24032f80ef80948a30843209ca00044584c83f0944918fc0416c10cb3c130003316112000204e112861293b094220a1612900081044041cc130000394090
private def chargeTapePart182 : Nat := 0x4df4410a838102730f41e182082098a39421085c21149d820821829850188a0421884e2280004160208908534c3f040c02c00930484e000230a82409ca3f08638442198a00008466c08d0086500004e084a1194c91188888910b71c9822ac098001889889115c8424084332a281844160525402b8208cd8265ce49448d7384230d0212a010208381540631ce8042130526214dc0481708250947e06220842428001042808605000222422844a4114861094a6f884d044800092491ab4116112120002492472f492491b9f041d8104132fd184c9504aad092511ab411921121be161111221be069c2cd020409c001d83bb0101188107a0b782400442b0220f9c9d882719421098a390240844a484a270240c04119400010a600de0270002243024146082c820940a260000a86820b2600082622a42deb20428084a51c844c544484ec21288270b0a45061104340940008888a891290a61084a129be1a1111200011111172000111111422520c821084a537c082f900828180008b108991cf2c210842a2a7c5111112121be0410810783000121116220198c21098a61eb0410480483147084230bc41293b04119704905030fc1141121320fc04105b04b05330000842a0902728fc6082608c2528ca12181112000090b2084251f8509d21088a00048c444485bc0880404081de74a422c242243242442e2241f8222822241f9202
private def chargeTapePart183 : Nat := 0x2502247642250222400024c2224764124c210940013888891cf980bc09e099a80c0c80a40980008b88890000a888891cf9888b891cf021ca0a6099a808b8a091a8124943aac22222624aac49248eab124923a9649249180024924752c92491b9f6a421284aca42122981094000920a8891cf0a5b409c08266aa0e22a895455018192d4091048448d40b30174604132d320522085455a40837940826000324222473e0ae282e02673c2822a2473c422622846e8228222440002622224473e49288c00089188a12820422204322c856c204504260d1fc2180821496260908c0891cf0421204342ad20473c10e43000198250b4a948905b0815013230141d030413000249246e7845844488c0444444508000924923890222222c473e22226224000492491d1e11113111200011111111251e7111111240811111411200011111211251e1151111244d1151111120001311111244d113111112000249248e26a08888891cfcc0820a808266aa230422245a680a425084a0009249236a028268608331929208890890001249246dcc2160421495183848208208e518df04210b02c2800131141421b8171121200051112122ff116111227c04b4c105d32011511612000311141239e0c421284abfcf0574c404cb18136908104c8c048c45c800048c45488044d084a1294cf1c0204581861441c9d908b889000125123500114c8109
private def chargeTapePart184 : Nat := 0x44800044c45c482d845084448000059a40a01405014943894000924a1800411211220001111111524851111116241124b2300049247478445884800092491d1e64923892222222840002222224c482260842170caee039154240815c7000108681084a0004604448ec81d8104104ce7fb0102040823bfd1111911243e24a2470fbb0102040810477fa2228222487c2342224764082083a0209800088c8891d9088c888900008b88891d9043708425000302222473e082d0300260002a22c2473c482b16082799a83c02a809502765c222222244000492491c851111113239f11111132485111111142000249248e428888888910001249247214444444c8e7c21086c1115cf0a0908991a80140ad902c340a90002a22c2473c22222c400049250e5a0434084858101086e109400124923ad4223022487c04081b60409b3800041041041e4d2d0210bc212961f0b2088920400a202880a3f0980a202880a2e000108681084b0204590444902028984212bb20509810410cc000dc44448ec8106c04134c00021084392cb4117112243e084210d4a00044445892d0445c4c9134924918002492475aa44444491fc44684491354444448000924923ad422222324969182082082a9a3f8421984272c4d114512243e0204081f00409e268888b889226888a288921f0425b04257640824d60821980009408891d9020824d808260002
private def chargeTapePart185 : Nat := 0x53408421087057c2492491d8604104107933e108421087257321094219140012494373e22222264732e222262454a9084220a4450002222224245d82222242c4462108421c1400224923000222223043d6082082c02f18001088b889000042148441614f5809c0270daa0271cc48feafc2e0000222a00227605866e802292ac3821305e131400098c08900010b0890913e05810842d2800411111422ec1161113227c0a02108da5462083c06082600032222476432222224000e222224764492460004444548e480ee0c040820a7001222222476449248dcf8601085412ac604f05704f04c000a4140f1c08090bfc4604448bfc2a0bc212ac6305210986558c228e2240001085e10a8a0004444444495004584444490f81cc104104133b2249248ed208b8888921f03c82082099d9408888891cf908888b12a30378208208a29a44988888b121c12492300049248dcfef02040810218ebfc45844508b184d4448489f048f02054856673d620209641459a6370b08ca119041296f09c650842628e43ad010940022491b292111912252084214b4a8a048451480004444d088a068444800044445c8000924a1a520c821094a6fafc0c0c0c0cc10d4184445489f1444448886f810410793000249634033184262987ac104804831471121811213b04104107932526112112192115121420fc3c10461ca54c658444448c86584858
private def chargeTapePart186 : Nat := 0x88a9190000888898a91b8a1088889000082108434094f592511800112411124882492472202108c21a940008888c11d7928923910492491800249247220e10842e0957612491800249246e7c2108437280011111722ec111111420001111128223108421086a5000222223046a8b0230209c09e66a01084212cca0009248c0012492373fa8208208209800088888991aa08888b90001249230004924747844445c80009248e8f0686868c86d7a1cf820820827d266e622223040001085210b4a000444c45895942108661094000888a8892c5820d86020826a960c048208269aa581663808102d8e00151810415893546111112523540842108665000708421085e50002222228445d82222242e44a40820a0602a10098e0817e04a03302809c0004220ada12800111145121eb0c0212982530ec084812882530e222226246fa0b408e08e68260000820a40bc49800253020820997fa88888917f88888c91290102065811490e804104106548c000445c44c8804230868128000e821084a0028444448bfca2491afd1111712201084270b0853a00ba09030e498000421314c8194000421290a6194e0820860a60ca60001084270b4a704270104a053319358424190a2299324924600092491801041041041d4ce7c44445048bb081084240c0a002210842511400088888991cc9249246df44444458800092491d34111111112
private def chargeTapePart187 : Nat := 0x4270a4ab18c198421094000561084672ac62512474784446895189288c00124923a3c7222240000820820b4d980008888aa92a0888a091128f0888b1928f1249247479410842d2c1a24a2300049250dcf89888b11000042198421280011711123b2086a1084ae7c4544448e7e8301041047332e2111124123540314103020969c0000c44e900800c08a9fe8e41084222bfd70421085212bfd041050048258350411141222000249248e8f12892300049248efb924923beea222224b2449288e8f124924747806030180c0a03f4240008888b092a30421084af2d0411111262000111112425046111112249d086a11046500030222222487c2222242640002222222244a08222462444a3c49249180011111111251e1111111120001111111125ed08421b84212d4b0842b085812d4608425084ae2d041111515254651111112249d08421104311160d042a084216940004c188421280021611111243e0a0210842a0960d140820820b0b19eb0888888c1000088888a91f8888888b91cfce0204081025491daa810204081665d79d690d41084c13140020889889915492492300049246004444446080004444548f84924918001111191239f041041075300011111242000249248e80924924600092491d0408421086812800111116123e1111118123990438c105104c0002b08426415a809a8889090000881084320951a088
private def chargeTapePart188 : Nat := 0xc21090210bca00044844548f8444544480002128421895cf890888c11cc888b8890001249246000924923b1622822e484449248ec5888b889237820826020da600022422e47c22222430400022242a47c222422e473e042cd02040a63b500a861584250002a4228400010cca1280008665084a000608444952c093c5408094c08f50000210c8c1280011713125520ada4084b52c155a1c10413000084323042500022e26224aa40aad0e08209aa5a563084212d4b111171120001111411258b0866508425a9630cca109400043328421094000888b88890000888a08892c5843328421096a585e408421096a5a22820a408269aa30561084c1195a8046108435280008c2108a612800249286000270882d1157608b088891a8089888b10001a811b8107013287062000048138441298ab4841084812b8254a408208208788460001084210b14541e05501020689d291c211842e09529124923000492491aec04104104609570c00021085051a02541e49248c00124923bf81286a1096a308888a9000124943b9a2a22224b1e2222a24a8c1020900b6b1a76924923bee08209809309a820102040bc7e7000222aa24a8222223040002222a24a820450103c0e000444cc4800092491dfc11112520002492477f010740410cd6cc2608421816c685c060301c399c034d4602040860e06d123c7219c210bc2500062222c245d8158
private def chargeTapePart189 : Nat := 0x4ed15c105104c00144504824821504cc28860481c1a81300009cb0202264130511151211b13111222000249248cb74f02044010214c9c52088888c904892492332c2222268400049249196f24924665864444448001c44444488290444445c82440e30204094067194e222242419451248c00054e084250004a248cb79249232df408421104a290060301b20251a48912494464ec9251193b084210c8652764222262427604081022399c488d0888900030888890650c88889052320820b2182614610852169448b4210b421280011151120a30415c108180c21841604a14940008a890a107e0b898910c90f03342050c3ce3f02188826094000c88891000129118002492356823242437c2c2224437c8084270a4a5b8445845084ec2108432384a000810844142ca000210843909400040820860b451c63d6230222400010842169125000082084083c18005821084212800020418102a80cb3b9f084210b4892b7d084210a8672b7d09821186022ad22492300049248c0002082083982219cc888888a90001249246000924923b0c2222222a4a0822222264914108421884650002222c2247c2222224a400049248e8212492373e49248ea00888889990000208208210591a110421084352be1084210bc292b6108a21284250002322224000222c22240004a248e3794492373e0868204081673800111141120002492471b
private def chargeTapePart190 : Nat := 0xc82828194b8e630842129be09e03084250006c22222437c822a2224344108461984a000444c5c484f4454450484640a0325cb0067901a47e0930898907e046c384a12800143112120fc2ac29104a2e91448c4312491b5c1111712000249246d701e0104104c5bc210e42128001171123d5289246a5c5444448a5c56030180c07c7499841151321346844e09462c021124250004944631701204250ae4924615c2a105a428003111412057111261203f06005904c00012b2041300029111203c61151203c08421c08a001863844328002892318a4a248c0008810a5422886111351206f0680410ce300044924615c44460481190010204515249ce0004444c90822422c0421280018111120a45e05e810a0441c490581085a512215b82109400258108422289251111520910760410423000784210a82514822228e411249248c000a088990b79249232de1b84212892076041043300091111120a48111120925404081026d99c0008889a90448421198cc28864000c06800580dd4900022822c41122c84210940001dc040811671490222242414822223441122222682400051248cb78521085c5276492491900020408605d0e2245908421280003b8081022ce29204444848290444468822554030180c1e049ba40008888c1044820a8103198431250db81301094f51248dcf8d8890f5324919eac842129ca02680be2250e
private def chargeTapePart191 : Nat := 0x52ba730443084e52a442c2222441f8952702946030617d2314120105105328c00024084e1410a300844c4c8830092491886111115205721219200011151420572402508ca0018448448215120504905114c0008448504828c11c0409d02427000508421085a5001508421084a0009249234022222222842a422422c24000222262264370608421085c5001802382082098df12492468044444445085482108681094000421784212947e046150421694000421286812800084817842528fc08c215042d28ea1114111520ea0a081484a518a082c026820a060001504c1084e519a140481484a518a6242624418a2422826410c2226284410c30424240e0148c41504a00108450481ac41098342847084610dca0c80877e040b3382d0aa80815688e0acdb00270b1c1204223442500049446000a3104a410c38862492310c4924615d62ce30304c000a448c5d2250c0012491d971157258a11217252924918002491d97b11124f41181324e52492373e1700820980038888917f8b888914318c088910080e37c45980e00e310092491800c8120104cbfc9248dcf96491800449235fe23422443e15b4212a010a82d084a0010544448804129704168c6606170429094000ae10842228006111111221f711111121be1121181213d1111161200011115123d5111811239f70104704d28d270444d8448e7810103b0681027000082
private def chargeTapePart192 : Nat := 0x421084312800111111312000249248e469249246e7de108421090ad40444444c8e7c444444488e7c06030180c060301f9927f43d014050140501405e75481844444460881944444448b6c4444445887f415c10570412cc000060312728060301a40004540842129be0b4210b42537a9084290848537a0a208a4820aa62a41084cc084c50001084a9084a5370222222424000492491c8d11111115239f249248c000888888991cf9249246e7c444444508c1c92492300022222224460e040812004102ca760e0d809a08211800342120421215a80888888911838888888c10fe88890c090000888b089100842109da129bd0580c0718232300692dea26224246f8082d8e70208e62de092b2409209800112809021114ae8421186a12800084230ac2a28001121411421fd0882132c2629b80882132c2628001145111200008841904212800111611123ce1123111239f0866128421280013116111245c184350842579c2266222473e0b81020820b4652e22222824000492491b9f249248c0008c8888924e1249246e7c92492373f208421184abfc44518448a5c10472c19c132010218501029241cde8218a0828c46000222226c437a2222482443708242222400022c222246f8492491b7c0410414e504c0004444d8486f4924923000492491b7c086e10842537c0b60820b6098de85a1085a12800511115121bd0ad211942
private def chargeTapePart193 : Nat := 0x82e020b667aa06060606ee0606e48000222222224b3e082083982099ea88888c0890000888b0891ea8888a08a11cf84320942128001711211235011211115200011111111620001111111523e111111116239f111241112000249248e2e82083b820826938222622224000492491c9c1213111239f11111113239f4d7041141045333b05f04105b04c000444444844800044444444892b82108421086e57c20820820b80b667aa22222302400022222c247aa22222828473e230224240002222222c4000222622224000492491c9c1213111239f11111113239f16111212233b41114112228e1112111721fd0d0230842228000a36022702029140001416c14c124c9e85044c4489e8c44845887f4670b021094000988a88914b858d084212800551111122db220216842552e4226222452e1284a10860500020a8280848500026224222451c4224222c43fb0088210850537c1084454aca000444491086a411c1b810c1329731116112000111411122970b16408425000a84222245ca62082d084aa5c9249230002222222e49ca492491ce508421984450002222c22473e22822244000492491b9f10474084256f8169c23084aced44504448a384485c448804083562cb013e2ce5bc704e0470c940c00014810c149530003842109d25352228224642de2622424642a412060208ca000206004840130000b02330424296f1
private def chargeTapePart194 : Nat := 0x1e2a08a0be6064043bb022179c168181818181f8200008360842228001711112070621111205711111a2046084210d8a0c83041a1104c5709449195c181111239f1511112000449246a5ca249196f18462a04a314095504a5c0891320be0a00940980030213848328a4613121209924943000628284400014a0210a4a000210b98228000856a104651e21485010a4a3a904c445083a80cd04040810294e0003c080820080b7d0000444445c881805a540b014050154951be11c2108645000124028095a81449236a02c6242400089248d8408b088a113d04e1084302a06311111621fd23111112000249248e8a0888888910001249247450444444448000924923a28492491b9f131111122db289246b6d90444448a389249235b6128421085e5000120622084a000c8584448a384504444c8a3825084210b8a8188444445487f5e1084210a0a6f821087210940008998891be010a100ef0274026e222224000083034082099be08aa08891be0a19088919da0888889147088b88891008208c58219ac18a9102720424414001801012f98011d20b788a090990b78989089190a90908b089000088a0889114b850108421794001888888a91838888a089114b92492300049248dcf8441086a552ed820829824993d042308421794000888888992e58421084218963488888888890000421084210c8b0882108421086e57c2082
private def chargeTapePart195 : Nat := 0x10846e094a3f02108941694753220211a0a0619524083260409738a411216220a30844a0b4a3a8211282d28ea28421305a50001c04211140048888890df124a2334e222422842a430844a0b4a3a8444c4c83a980104300b01e70002242a44146c08461604a000448544828c48984448218485c4880020109022294001249231d40820ae08ee9875088a08a90751249431d5008481114a000924918ea113114208612151220860c4083040f04036ac141bc170104270c1a8ccc450800088449c80fc4459480ac0a37a04e1c000250d81204b7ca0004b246000a248c2b95088901f38210aca0f941085e50640ba08222e605a082102756600010ac220b8a0005044588189084454815c4444e080fc9288c00302809825000514462e8fbb0a6829c2b9b089900005451056500010bca5104a000260842e3140014210ac25295c111144221530842f294451f822a442241f8c2422224000492491ce5249248dcf05a1085a12800411114121bd111263121530412622c504c0002c08821614000102074011c04e0002198461094df05811042c29bd511111521bd084291aca52a60824831962987e090b108907e0223c80a28460002c82222419a842228418aa5814b009d8aa0d002995c1a00045444c8264a248c4312491857250231940022491857b1111203c0842124ca0c8115911b3000289430ae4d40844981f3739820b8120
private def chargeTapePart196 : Nat := 0x50e01685c109435a40a6b8260c62882640ae362224000e22222410a492c60009250c43582108ca215c450482102128451286f24a1a8d0842e714a905a10bca0004445c80009248dbe12491a8d58421604a56c9258c7508889410000888929075124a18ea2592300049250ca912492300049248d7c8c0888900032491bcd2492373e512460009248d6d88c88890d3842f484a000508450854884445c83a8210ccc5146b0856121400124a18001a11122db2492351a89248c0012492373e1c8421094df34082088e18d348988917f92491b7c2c92340230842c694a9128918a3249248c001249239aa2222226400049248e3088a09a10fe028020a6a980010a099908c164918cb0862118ca000458444832ca248c659248c001248dc58421c94d388b8890d385220c8a52c0620c980c064248cb05f04174c00184458867445d04485bc262282729302492300049246e2c210872534e222e22434e0828880c86296226428400049448c9808b88910658a0c090518d4109ce500003c42e480e03a800382c084a6a19044486745c4448000e1085e1295b111155211811913200011151120002512384e2e2222473e171c25095008a0899908c2482cb8606a043050b0c2942c70004a248c434c610846128859800c184c2e80c06114800249248c75088a89107e0208235009a61f84222a2441f849448c7e08a28889043042108e8500
private def chargeTapePart197 : Nat := 0x3421311e1280012115121191511142000249246a18210ad6129a21c1041c8131a711155121a208421b8ca69c444a04846492491800249246e2c444684869c9449196f11143120002492465bc11650cd04c33446027c104c2e8d8348e409c518561384c500082662442de2322241743820e4098d388aa890d10421b8ca69c44a0484640810fbc08538ba11191120ba25923174a82682a8260005144628c5816e04d1d380011513321189111112000249246e7c1e0104104c6f9c4448486f8104605a70c46006039900cb86548fc08426b15c504210e0a00010410d584ce7c92491b7b191111200061111222ff2492300049286e284445848a342e0842b2a861d580811a28e6f89248c0012491b9f1b11121be0bc210a8a00021a8423280011811121be16111421be51161121a211128120002494300049286688448d44856c2b3848428fc28104161a3000111144211805940120930fc02048e802700011cc21094df096e080816e737872088209a6344489302090623204f4b020448a380008d4608c85000130421694a000095020730138002113152215b0844d098e52301084390950088888d10000888b08910084210a43129bc111311621bc280408102bda1c0008888a2108c020b280241261f808243a092518000892891107e08a1891107e09b8888905d11016844514662a22410c59846109400308888904284510942
private def chargeTapePart198 : Nat := 0x71444460951c92491b9f2492300010d821104a000a2491c71111119227f08421086650001084215b4a8d0210843628001111114239f1111118227f07a0410413000901041057320708421099e53d6108422724a698464844831448449c800027084ae294c24928646c44454880001041041d4c000444464871444445886989251195b086a12082500018042308ca329620ac4109462c20a208608a614826c22241460420872040b638001111352000249286219c4448448214104318a066306f0208107303026d406b08981085650d624a821414319258c001250c431290c4304270c0450002262c24174494462e8240298530861a11120008111121be2512334e08b082a987e4d64d80e5c80e18a97f9249237163304817140022492300049248dcf87410842537c3422224001022222437c2c284242de62422c42322262e4174056042c05b9c5d244128565174e09029094520909a905190a309043095090358898b1000124a188624a4310c2254240d622ce40c610692a0a2600028a2840c6222ac40004a630c622ac40ae92992109400148918a30738241c8b8196b0002236240004a246e7844458c8a340701c0701fe350000180c074f500192464250acc62800111a1200008561684a56c4c44d08460928919181561120ba0864118ca0005c4c48833454584482e91448c5d1649188624a246000924919a70cc47084a3
private def chargeTapePart199 : Nat := 0xc82540211842b0b4a6e0211842b614000908a0a90dc060825301aa634c222428442b40900ba2922980010a8890907e098a88906284270b8412800113151120c524a2463142198c21280017111421be0202dc1d0241be1a21121be58821684a6b044c8cc85682390c2328fc0142b4742b95c050ad40002c085c109400043508425000302222437ca0842c084a6b044c8c4c85682198c210940005c20842829be0180f6a3a0380d26f8331842129be588210b425358222646642b4108e4308ca3f0082242e40b1671f82242c2241f91011055101501855232844c58448314240a1c128a3200d13f0a0ce21823b04250d61089a16140008a88a90358641184c50000820b80bc629822262842982228284000108604294ad8441984a500049448cad92492329806b01020511c0038888990d40621089252de02eab602e02e293224c34c222234400022222e440c108421c9555924918006492361022222a4556108421b15030b088a90f520888b10d305a1084a72800511112321a86842109c852dee22426419a492300049286e64081024741ce292491b9f9113120002492477b4444458960ca248e388888d113f88888d10000888aa112803d0208260013084262a0711113821eb08422724a6981ac104138c001e1084a52a07084210dca0002108485714f5924918002492373e222342451a49246000924a1b9f020408123a0e
private def chargeTapePart200 : Nat := 0x28d208209408e637c108421a04a000444458488060108427094d4064109422296f5e0408c0c05c1cad8428704651960820834826980010082082ea46000222e222452f602302082398df088889410ad88888a9909804216982428fc11211722000121153220fc1042870465196224882418a1105100940008890c90000888b1907e04220a6051962228e241961585a1084a0010504444869c4446444800044454448804444c4444800092492393820e7608310620c418835b9f1118111239e11111162538aa04616020409d7f84351842328001711111229721c210b02500062222a244a22622e224260120c30084a000e0108e1101027000228622242de0880a02fcf8138fc249248e89d208268208265fe108821c04a944a1084310940008888b091288888b98910080a02b8a02c380280aa00015042c084a69cd0593c10c1316f1132111239f04104207504c8044444644800044445448804448544448000444c444909c444c4448e7ec1188210957f84350842128001711111229721c2108585000622222a44a209e48223809898108b188907e04254a82518a0a00907a2198001c21218e128c558465304251482246824146466a22410c2522240d6e2228240004944631492c8c43089a8904314213056628001161112000249246e7c4445848e7a8108ca12aff1171112297084a10c8a80492511a011116112000084a1
private def chargeTapePart201 : Nat := 0x5e1085250010084215140012492373e49248dc592492300049248dcf84350842537c2c22228437c02cc0059833bfb01660f6ca863a4ccd385410ac6534e8228226434e0538130280b238001131712000249446e2c9249237162e222240007084210c4a9fc4444444495181041cc104133e81117111239f249248dcf888888c911a0421086812800084217852540208388238260002e2222452e178425084a000109206804ce2c54c44480000518805014ba01acb50000414c106304d69018102a40819a70001089010b8b6902a28428096cf142820920be6ad2108421c04a0002108621296dc0421605a12db6113135125a40450462418cd5a4444454c951908102043b736700022222844a8c0d608211229a6e12492393849249180024924727044c5448e2c7310421114002088888a92e6098a0888924e6608c082084679a224222224000492491c9c104210d02571603ad0b806033380d2bfd44448448bfc444504480002140431095c59249246e2d30410c18c13251404a208545298228e224196108471098a001011042a29400088898910d3820822c280661f8222c62441f808a0868c01180008213b42228cb11244120c50a024420250006224682418ab08ca6088a290448d04828c081029638b380011111142000249248c00124923a8c49248dcf9249246e7c6044444800104444548cc821085a14152888888c891
private def chargeTapePart202 : Nat := 0x44015d350b6124221056516c622228416c2a82264000202d2c518d392492334e512460009248c000421087454a0492460009248dc588888d112808888d10fe924919a7020d090b0202d540b6111111920b611111520b61a1111200071111120a47111120922496360e49250c0008888d10fe8421b844537a10b441694d3089228908c08889189000124924646092491918084211cca0004444a08714446c480004604486f82d0844c29be0b08112ca000164805930002512300049446b4c4468488c0215843029fd08c210d4a000460c448000b248e043988891cf944918002492373e2e22246a022263044a0492460009250d698888d1118088b0a11180209e083518e28427086850005924600061084342a502492300049246e7c444468894044446887f4a248c0012491b5011111921fd11313120002492389849446e7c84446089409248c0012491b9f249286940210843629c5046041d8c0004446488c044545088c02109c3429c511311821c552111521be30c25594a56cc44d4880009251195b611221120fc111115208604205d04160c000205808131330630a421520a1881187c013000084216b8a00044455483149290c62b421098e50004948631444cd8821810c1b8811c35b40234c9b0804e00048cc448314254a841288608449804a000148154504b30000c1041041d0c000444446087ac106304105631be08
private def chargeTapePart203 : Nat := 0xc508405c40128c000454c4881ac071a41101f2114540cae1090212800084210e4a11892c8c0009918a0900010918989043308909090428a030946128705882b104a1ac213882f285208c210cca0c82d80f01602d5984690ab052036f80ccc0a5524120888d900008888b90001249230ae49248c00090c088900008b08890359249230afa8208208a604e22302404810d421094000c08889013b0216842504822ac2404205d010605e9c0030210b025048222ac404210b1e1281d0413c149730000842c0b8a00045054480744c50548074a44c800212460f04849c80c904544800044c60811c4846080c91288c001249188624924600092491b9e11111a21eb08421b8425000223022244020820b6082d9800042b0ac2129fd11111a200011111721eb0842b085a500010a021428a7ac83784411147e1449231f8480c80224b0138fc2892463f1124918860303f30303406308438094001249230011084a1084a000924918fc2492462189249188611911206308c370940026c8229209800324918921231142086784243842500049448c6592892310c24223040f220c42928632892460009249188611b1120630d4440940003060c1f0380011118239f0180c0603018cb72900022223047c249248eef12491cb32492860009248e59888888c100008888a91f0a0889291bb85212ac2500062246242b659246334056181a0f4
private def chargeTapePart204 : Nat := 0xc2129bd02ad1041e04e9c0024e108c2629932c0d28a024ce81396f131112322142234211046328fc318215844518a82242a41221084849140008b891000148919302d022094658898899000090a8910980837088251960820ec0880980004330882128cb05b04278104c3141a1c6b80c1ceb4800089810b42500025042b084a314c451088298151714104b30004284109421289b411121520912311611200004805004284c000484c4588314924a18c550114104b3463000111123220a614104a30105b308611251142071020cf01261e11c260c08e202150600080890209ca0002128c3011423890a10a101bc888890001248c000921884a0000fc40c0c0d0c344c54486f458c4488e7944844480001041043073300011111923b31111119200011111723b3249246e78701021c081cc7000222222a44ad8e0181c06030196926f8448504486f43208c210947e0a54a08a09800093888890001288888907e1888b19053125118862892300049288c430889390388ab089000124919bd25124600092491998a1111120cd4492326a082103184898000888b09905312512314c108441624a00045054481a9304558a0413000115211209a1273112086142141208631181206b24924600092491a8c4492339649250d2b1249434ac49248d2b720820820986506880f76a00f00f30000437084250013c081040469d396f1811112
private def chargeTapePart205 : Nat := 0xd304720144c21833810451816cc1c4ab08841494380490218609e79800208889990381d460409002ace0000a202164070e700070ac27094000aa10844552e9c0d2060409d4b8a8888914b94219042540251248cc90c249046500024e22241f82ac22241e42230222400022a222482622a2222400051248e098898909211b28425604282800088810842f2a770842b68425000228a22243de1098e1604a6f4120905005804c6206430461294a0008c44848885084445444800092891c1224a246e7e004304704534cbfc44444508d944444446089dc924923000492491b653754101020451d35089088b11b2b08888891350421a842109400042c0842c094fe9e85182ca28c202946a2de48488a09268262de0b42020b408260001084818042500022228222400022224222452e22242a2243fa28226224000094083402398001088b89114b8421086812800111117122971411311226a14180105504c9a850444c489a8c44484489a821a0461084a0002f08828084a6f84454c44800044c484489a82498c21094df049208c212800271111121be211611120001116111229711131112515111151122971113111229711141112000191111120004111111235011114112297249248d4b8891888928a94210d0222a9711111142000249248dcf8421086812a971111311229711114112000249248d4b86811842129be584410a
private def chargeTapePart206 : Nat := 0x311115200011113320570844a804a000814904905930001211214208617111320701acc18470710c622684410c0d718020d91c0004619842500022c2224402151821584a000504304106c14c000210866109400042168421495cf01470814055d805014a73c6222e22473c108541085e56ca1084210d04545e222222c2445e22428222437a180821084a552e208481405653300c0082b820980030214842129e1084270b42329bd041ac118108830fc012060b4da10122d40480958000902e0882328fc13111112000249248da8188888891a8124924600092492373e0820e6082098e584083a02082600022322224396f02e02082098df04ab184c1296f1251111200013111112297111171112000111511123d5115111122970842108433280011111114248308433084857aa2222e2244000222a22247aa42a2222452e222a22240002262222452e125821084a72c231904704d316f14a06704504c3f0a10a825088a00044c4484485bc210902f09ca0004485444c880422084e168ca6f4b60c01ad406032d9fd20004504448c85bc240bc2208ca3f04d1e4b00c26030280d2335250854109462b20b8202082652e1a8c22084a002084444486f8206918104b3135028e501022809c7e0486684222800225111120fc13111520c5090210a125280008c2109d0428a6211133220a604104726930710c915d04a04c00060
private def chargeTapePart207 : Nat := 0x24536108641098a804104148106431b3084a10a92129b30a4a10852500049248c0012492373e2c22264000822222446a04924600092491b9f084210cc6557e108421a955f888889b9128209088a10dc04750842500022e22244662a2222844662c2222646a02a22224000492491b50249246e7c92491800249246e7c2e084215951998210843329c508421086c50002222230438a1584210aca6f80c45c040810a7000d48421084a64cc05804108c20c5bc09d10040811d18e468770110104438c3f0c1085c13945305462052511a0c8250c0519d38001a0a138ca1ac44c13815cc0011250c4308273898500018142129400390889109c908a90909a842810dc521620b421694000a088a10de9502066052a726a90308608a600051248d581088c8910088889b10de820b02323989809898a908584243bc45000246a6241f81c69b6610b9c658920b90558424405c500008e682b200985584660a4e428a612143220a618032a1f9940711111720002494352022344437a2ac222437a10856d2800111b200024c1a1a611622070843151400088e10001248dcf9248c001248dcf888c910d088b1910d088a290fe8888c9000124b1a5611114422502492373e108434294e288b88900014491a631211a21bd1842a50ca6f42128cab2942117113210b08021912026e594000121154206f3131132000122171204708030815d3034
private def chargeTapePart208 : Nat := 0x4140194c000a248c9aa98889000035820825980014492326a492464d4052d8050161b059075000111a11200025124664849c444842832701100c074b48bb211161320a6092808102b8e001a1085012145208898b904881499f11010420653189089065124308425148c1042c09451882f484a23412255780d5e6d48a31242930465146740813a480ab38912492300049248dcf8b888890001cc060301c38e2034a85249246e7c445050489402120426794001449236a0222628244a00820920e0098e29e0204201b204e508444449485086844480019248d038431084a539610b421714e299888990df0cedbbe01bec05b00b61976f214262226a400042222484284180821194a42901084332800111115229052c21088651f808d70208c600022e22241f8083002088a180008b088a107e3e80210211061940ba5020a8632410874109400088b08910080c917c0180c5e91f825222240002a222241f822222e400049248c00088d08926a0421a04212cd4784610a4b0b14448448bfc92491b9d0428c904324c804d84444800112491a9b1171122220104148110184c6cc08988c1c09249ce106cc50414818413000084e20858129b811111720002492460000e70244081380098462084b0b14444448bfc92491b9f04106324324c804cf80c01a0331780c5a011117112220108421087055203222224000c2222245fea2222
private def chargeTapePart209 : Nat := 0x334211ccc12800116211210a0c140590130cd0842e204c500022a42244214109c5008ca3344c584488334212d421280004107904131920204b610204e428498444842892491b9f0180dac038e80d25bc092a060081390a172113239e11811121920180c95493100d200092491800249246e7c92491b9f1115612000449246e7c92491b9f0410790413192113141216f126211210a1127212000115211210a11c4f084a33480546056812c714c102e360826000082c2e08241800054a0842328ca3e10e814c0499c53021ae082f18000208b782198000888b8900012492332408208da02619a223222419a108873094000888b89066b0425842519422a22c4176c4c01027c08f38a431531220a310e041a8c2ec84584c829808102067044c7000108421a84a000444458485084d844c80009449196f0622810452cc0004444548a414844448842892491800249246e78a249199210504107230bb10421704e514c0820a20ce61224924672dc444880009248d838421086c528422222e423406e860204c9c668181f48186a000144919cb29111210a11111920001111152142171113210a2494373f02222432486581020471c668236a082600032222419a040816c04538391a13131142000351111216f611111223324924600092491b070e021084a002044444864c460444885bc4c4445c8468844844c8469304164134c2986
private def chargeTapePart210 : Nat := 0x100924923000182082083b98f483c820820980048888891a812492365a1084210d0a77837084212800784210856537c1584610a0a5bca1884211947e04c10b8e514c1205a809400060c89020826000082f1e0820966000161821090651948c29202ac0812a714c0867820ca098001021304312800112111621200842d284653240820937021187e04236842828fc11227112000111251120fc74310f04124c32844c45c482edb8e02051010244e290854c448828c272842b288608931c04a300023512206b3844459045000224a42411a370444394002889189052088939046a021111a5000492c623422234a3288611274200012532120860cb64450c1ac06ccdf09a95a9896d000b0954128ca1241520bb145d79d023ce28c10750473135249235f223022426a108741280011181213517411210a392010946692492300049248d5f8b0888909a8421c04a00045c4488c3421d04250000ca0820a8656042222e440c0da10209662de2a2226400049248d5808d08890b789b088909a8cb30842519a2a40ca09851898b21000060a3302098000427804232800136111220cd09c4f0846500004081a60412438001161113210a084210dca00044445c8818a24919cb02409e741002434500028924672c846444842844444a0800092491b9e249248d2b088888a90a1088888c9000088888a90a1088b8899085010286581023ce
private def chargeTapePart211 : Nat := 0x4445c4800092511a0111116132000301041041b4c000444445c8948444584c88044445048880444444588e7c5c44448000c108601095008889899190dc14220844c3148a02602f0209e614c0960d4088600089246001445c48e309248dc612c91992084960947e12c918fc0c1301b8c28c45c444c800092491800084210d8b0889249236a049248c00021040820ec63d2109021248a5089448ead12491d1d28923ab449248c000270350209a8e924923a3a492491b50041081041d8c7a40db0208f8138008111312193085c4090a52de123421094a3f0124190108d30000dc21084a00060444486f9444448c86f844484988508485844883f0850c42128fc114111220fc12181120a3086e40940005282a02099aaa8898891aa8c908891581240140810908e948c4444588948450450886e010435c15cb30000dc23084a0014444448d5431084292ab024a1c0a03018362a9000622222c44a42228284437043bc21084a3f052c1ac104c28d1448c00124919cb1118120fc08434090a00044584483f2214842228ca111542000084e50b4b6d044c85c96c42c188292da411111a20001111162504085c109cc5962492491b9d80501204a0009248c001249180101806a98060194155a424a24761d84c484800092891d8741211112000249248ec3858e0410102b0f47492492373e2234224001222222400049248dce888b089
private def chargeTapePart212 : Nat := 0x2002600bf02700070942d084452de045ae3a2008138727e2642222842400963b608208251800106908421094a3f043410410411dd30c11c155204108b30b24c13013413cc21808060201210e54832249630002e1832263c05208000224242e40e2c2222a40e022a28440a422234240643084211d0a001044444c80004444608811821085227941a2781011881013aa00008988b104886a1084450004a2460009248cb78ae1084a2920444448290164105f309106de081027000b684210944da888b1048dc2308425000492464d51248c431249180008421a88a2ec4445d082984454c8298a2464d43a0842526a512464d492464d5c108525280024a2314c10a021994431a782682998002098a10489248c001248dcf924a19e91811320f20883a2800131920a324928600045045880009248c0012491b9e2492867a4924a19422492465080603bc80c067548f211811320f27892108ca32824c04251e4522465bc9248c0012491b9f2492373e2ac4242de6268240004a2465bc9648c7952602082218523c2d084a26845c448001a2085a5000496314622c84410c3808104060aa3800111613200024a2468045c4448000c10c4212a010204901242659ca288888b1908a06e1084a0006044486f944448c86f8448498850809303940833800185a10a0a3f0129304105b300070a50104108c00087084210a8a50821098261a0a0
private def chargeTapePart213 : Nat := 0x28821208a448210ac6159400020d6082096600062c22245fa49248d7e88350842537c2e22224437c5d1180c06ba01ae525b8445045085b8104426304930fc1126112120fc64544210118130e1011040010801010f8f40000848e084a500024a222641f810b923084a0002b3882109ca4fc20414e504130000850f08422296f0204081ec0409c00088c08890df020a40c608262de0960ac0820aa62dc109c6d084a0004c4544485bc742d70e8080808e504fc28288210b0a480510f24104154c0009249180011161124cb087010844588449249180008421086a5ac08820c008231a65842199c25000222e624bfc22842224bfc108741096ff04210e025000222a2224bfc08209608359af2888888a1130e042310429596f288b8888922106a0280ac480a7b80a9880aa00022822426248340920ca302382676c1827028820b06000262622284834302440082599db04212402129400089308911db01819681de8181a1cf8888b889000088a088922104250cc2576c1185a208c2573e8224242240002222222e455a90330208208260000a20820820c2655a4e0404740404052884a40301c9c060b0180d78944c2aa22224000662822245a040cc21084a8982808541094a8044c450448800011160417413000131114122012111311222010416815010473000084410d825000222230243b410b42a084a6f82909c2108ca6f81
private def chargeTapePart214 : Nat := 0x8208208789942842f084c128001511121235008421084322800111111723be1111118239f0cc21084e56a083e08208c08c65fa42222228450a222222286445c180421084a42800151112200020421104302a8511111117222e0cc210842629be2111111420001111111222f91121111420001111111222850bc210842329be5842108424194df00a0280b4b14c0280a54a8b7842171021214b7820a62820822b4628c123428084250003260980820848989f92492300090e08208309ab5888888a12b58208208331e6a3a2228644249f80604d4040405148000140421504e584e502082683099e0924943000222262249f8222222a240002222262484e108421305c128001111216123c141111113200011111114230930040820404259380011111117225208422a042573e282222245fa3804040405b204840205e8102a40812873b416042808485000c2242224000492491b92084210d025402108c21a84a00044445c48804584450487690444c448876808102040bb02f0e0004444505086e0220842b0aca0004444505086e00810324981024c49cb788888888b1000208890909100008888888a117c20888888917e88888888a1129020820c84824980000802008c88ca020083331ea2dc7094410844b29200454c104138c14c3744b40248081527000b090210a0a448449844c83f0240a021410a000844c44c885b9a1
private def chargeTapePart215 : Nat := 0x1111200012111111125af141041041043b0d52421084210b165a800820820c8088598000888988908927e020821820b0d8268322c2222224000302222224b5e622222224b5ea0842e08425a9604081060450105a0f0641041043041d4cf0421084210d0a00021084210a1c57c2222224282400022222242249f810842108821a140008888888b0920c820820821820dc60000201010040d01008de7f7aa5f08421084254acaf04212142181400088888a127e0550608248419a350548608248460000408102bc0bf0e04e000104104506d04c00044444604954c44544449820081e024081027bb00be0820820b06b5e2a22224c3a160501090b810844444589790105f0c105430001511111325d830d01010205404380024944600092491e2907304204108d884c4444494987c9249230021084210c465c2cb104e109ca00045c444497603608421088b6bc310842108ca000f0410410592c33596249248c0012492478084c44444480004444444497b808103d00810208f52fc6402b015833406202b02734000888888892f317b10030580c0603480071111111257d0842108433196ae81020408e0205a363d53020500a5005301027aa610902158c842cfc40421105c12c300842108421894000888888b11e0808080808200af80a9a0a0000208208298289a677c80842308c662b500204081060414364745c49248c00020
private def chargeTapePart216 : Nat := 0x7052584e04081027c0db380011131823be311111125541111117245204104107933be0842109e6500022226e477c1084c188cae7c44444608948104106d30c000446084485bc44c44588480104184904124c0000815e30081023179cb7042108421520a0002a08481220a00008102080a4191ce00021084271b4adb454444848000844445c493f0104104114106e341904104108107233c1014040100405804012256a94f044444444c480002108421106858441084210882191400020820821820aeb1a0c8421084410d8a0000810204181026cfbb3be108421084a9595e088888a0890000431084212140004210a0810b0a0000f7020408102700104081020409a347bd8492491e22249248c000888888b1308042108438280008421095a12dfd249248c00088888a212fd8421084a1796f212492460004444444c98604444450497f421084c308525bc826222224000222226224be00a008208a0c86b728020904820a219acd00c0243c0200c0200802382a000168421085612d540810411c106908d12c48445c4493f04444844493f0444445080004444484493f021084610d0258604504210b4a000330848209400288888892e50b8888892d302b480820980025a1084242da61611111200041111114259a2f78081020c09c003888888892be8888888992eb01020408103289953d5d514111120001211111125af5141
private def chargeTapePart217 : Nat := 0x8888b912904210842c69400088888a21112820da28c098000b888891a80421c0c2500022e22246a0223022400022a22246a0132c2109cab1c4844460892ca249180011511122fd249246bf4484445c80004444d080002108463814000484848684e4a00012492373e222222a46c02222228449622c2224443b4082502d8e6980004a158c22314b7889890989090029020c608260005820aa08412662dc109c41089e524008243a58208e61f810a4219140004e10b822296f05304198104c00009d0205d010474e000138105b04134c0002f5042109400320888890c70427884212800136111121be11371112000125111121be18f041781044316f3042b08422314b784210d0212a0120432284252de08270830221c91893020820822de667c5d80102040836070008622224445f0108421091e54a41260820cc0980020210bc21114b7888a088a10b705010bc2128003111511216f90426104252200408f76040812a60e3f00b1008080c08bd000092491800249246e7c92491b9f249246e7dc44444886f8210c8a1280004154604174c5188109c218140008888d100004210843728001111118245211115324270410413419c63000084250b86577c2822e2400010b4210b4a000484450480004c444449550924923a3a2a2222a48a4622826484e222e224a3a49248c00124923a3a2222e24000492491df0249248e8e8421
private def chargeTapePart218 : Nat := 0x48000158521098a6f92138421124a6d0212b48109400011a84481028501cb70c613182809400010224082453ce00092c8e8e88898b112728102e4088767834082083d9a1380c060301eac6c0f4c2711151124271111613200024a24709c445084c4800044c4484906821385812940012512384e2262a2240001204e109ca57ec3094212acaec0b248e2f015204081131cf068c4445490689249180024923002222222a400049250e0d0421985050001084a109565000224224a476049248c00088888a9220810204081f07740222223040000820820848466760108421350ae801041182c8130002492460009248c0092492373e0820820975180008889411d004210902181400088908b91d0020825022ce6000109041185e573e169021594002883085212b8d1111192000090210ad457240820820a1518000421088cf2d0631115251d111231224e52492460009248ed812491d1d2492474742108745000223422484e26041abe0468048886a8108c210cca0004444458894a010842141501840c0082096598ed29e02bf20280a02942a3b423422240002e2222246a01086a10940008b888891a80421084310940008a088a892138641084c12bbb0b821084a12800611112123bb2402108c2500017042110545000c08421105056aa262222a446122008102040b874744a082082085a180038888891000088888a918488
private def chargeTapePart219 : Nat := 0x7e860c20820a2637c15842108d8536810b4a108ca000548444886f810911c1061300009c61085a52e25848158040865672de209c4a09c252405084210c8a000444445889481201c0104c0000808cc08080b0500002409821795290481b04212800160600104054853a26249246e7c210843628001111811240311151623ea1711112000449246d5445c4448b4008f02040e938001111152000249286e7c4604488d28210d821280011811123550ac2c084ad28e3b3e043013aff4142c084ab4061384302a5204184104254c00092c8c00124923a401084e1710a0000810c0490da804f064210ac41495f50425385c12b9205904104140f320a0540416cd30000a421598a80458182040815270002c22228444c1184380940018210bc659ca2222e249ca2230224000222230400049248e7288888a090001249247394210c422094b00c4544448900c92491800111122624811118112000084e1085c573e228822400049448d680b17040810288e898445c444800094491c03084e1085a59ca49248e7292892373e2588102040c03a0434105104121031ee0a421690a00104454887682108621314000888b8910ed02b0288208c598df0408368209860007084210c0ab90924923000492491ae4111811221da0b029084650000c086030c0ac380002a880a05a2815200092491afd04114107231da08821685053b404131204ce
private def chargeTapePart220 : Nat := 0x1041046bcd1840546805015da014f454271111513251d04290104448c000544444c9620c190423096aa02a820880bc6a8242222644a3a0558103240833c27048808102e0e9e1388888a89928e820bc082082d9800020c808222460002a222264b1002504bc7c804a0250e7a3e447ed0002a2222624b1060320210c1026aa80aa0822021bc6a7e09e08208739a8e90888899128e8561084415162f1888a89921388888b190000888a0912139249246000924923a3a2222e22484e22222e2400008208208c0e66000222224224a3a262222284000222222424a3a22223022484e2222822484e043010204081e278c22222223048c2108421684e584e1084210b4e500022222824484e10842680caef81041041366041300008421095e1095df02c02090b02099da1088889929f888888a92309249247504444445880004444445c9184444444c91840b0020420f5a1409c00282108d21095da02e8209e216098002888989091aaa821184414957f8422084228952902082802082440638422282224001238421084a6f892492340210882608908292011182112000020530a02052a5396e0e5041051300061111321f71842108625000222222844a4083082082422637c0b082143411c002088889918f888888a913604320842528001315112000249248d63888898a100012494384e49248dcf890888c110212892300049248d
private def chargeTapePart221 : Nat := 0x88888b1240888a0a1220888a88a90000898899220818101628197a00008c089123394511c431415112000251238861086a4096218421b84b10c10410412eb30001111128246111411324430412810818cb3000121116223b004134306a04c000445c44800094491b9f111821200011111520002494388622302473e228226473e26222e2473e1094e10b0a000484c4508e7c51e528204c0002108c810b8a00044884588ec0210a5852800113142239f0902508dc573e0827a81828980008889a09000124a2384e2282c2473e2628244473e42422826473e2242246471220842c0b4a0004450450886e0104104104bacc000104206605332010842160585000492491b92111821239e111211423450d421104650002a2222245fe2c224240005820860821526496108421086a542e282222240000840aa3208180001020408526e131c000421091682bbe1111125200024928709c44485c8e7c21084245a0a000444494c8ef810815053cf336e1113133236e414111122fd249248d7e842160d25000222826473c090084085719100802080be040981d00a08888890001249246e49084844888000444444508c242108641204a0004458444491844444448c80004444844494082108429584a0004444c5049184444444448000210842108e2596810842f184612c6111136111242711311720001111132251d1211113253f0c
private def chargeTapePart222 : Nat := 0x820820830b0600028208208284460001084210e0a00050444448000844444449274924923000222222224a3c08208211209af19f50421084219940004210b426084afa82108425528af042108421c14000888889900008888888928f010204084020781deb088888c11eb042108421c14000888888c11eb02082082faa677c222222e400004081040408182bce00021084212a945782082082b82a1c675208250278659408e60001204e2294232ba90204099020709c0004216042c2800084215858500008209a0826b46368082085c82640230843309400088a889110084210843328006111212000249246e48104154141633920842a0844d29e8111151520001113113321b8b00409d020409c0001360102c28101210089610b421280031141112220104124104124484c5c44c444448000260842181400026820820c24180011020408102157b1393c08433184a000444458880004444c4449394a24918002492474742108891084b12c21588271961300c0603f080c1e984e222222e400022222284968222c24484e2222e4400049288e729249180024923a3a49248c00124923b1422222c449ca08208229549a30888b09921384210cc6528000842b104e32c26084e10c445782121423504c50000680c0300ce4098e6280004210d081280008428104e82c410412820622ccec0924918002492474c42108421a1400
private def chargeTapePart223 : Nat := 0x888b1000088a8889000089888a9218088a88891000089888a912180081960682c8082daccc042065bd6184212a8262bc100e00e0182c14540d12fe2ef00e1e7600004128f0cb2811ccea408102080a84e94e0002118428420af5814c104d34c33bf05304104d34c300040421318a577e1084210ada500022222aa4760512460009248dcf82082082cbc673e1084281a42628001113141323b011211162000249286fa884445c8e7c08102041015f24e0002108429715d80421084297140008888a311d8020a2086b84799cf82088082b1e718000888a9991df08e0481004326889f6a73e1084210b1850001084210a9257ac1084210b9450000820820ac79e199df01010101241898a621d80080810080a41918a6a000020820a0596819d808020408102e1a9c000421084c1618af84104104105349133d60120240780953c72ce31a65bbe1111118200011111623d6084210e0ae7c080808081009f5d10f58210842b515eb04210842b5940008888a211eb007803c03900f00794ea72b38a9a65aef82108526318aef821086c12800111181239f041042e4130003111171251e08421106658602222222a4000222222a6486010843408caef89248c00124a23a3c5924711c924918001611112447c0421095df924923a3c49248c00124924747892491d1e020408303c409c00042108681195df020820b80bc676a22222e400
private def chargeTapePart224 : Nat := 0x62128003111161251e1115111246a3c10410a8041351e010e021c043aa810a8c021e6ca00877c300412c205304d24cfac11c104c68134cf0424085a9280031613200028924718421a8c412c6a05506704c001045c491a892491800249247770924923000492491dbe111119125411111421251e16411124471112118200024944600092491d1e111211524b404174105a3000151115249d3842e09cb1a82b404850962398810c0457ac08c0822b419e600010b1820940001013b39078101223389988892338302bd6860254e0004cc4448919c71c10670ccef8c4545080004684480009448eaa124943a5a10a021816968103c0081147aa84a248eaa0461086e59701085820a8b1a8445c4491a81041047044acc000210846113cb20044c444c91a80812a0c0d3227000222c2240004a248e35182150428280011a1112000251247550924923aa822822224aa8027809fbd7809e027896e12bbaaa089888892aa0461084372cb804204178460c000210b0410a8b1a8445c44491a844c444cc918448445c88f589249180024924769445c444491a82118436280011111824b4608210acb2744544cc49184924923b4aa222224000492491da50416845c1141346104b08106a14cf584846448000240864111400088b0890000209410341067ac2622a2400038209a0823406804081013a1008d927000082484496082b99f58898
private def chargeTapePart225 : Nat := 0x9248ee9924918012492460049248c000421086a58a449248c001249230001084210d4b148444464901092492300022222324808222234477c1084210d4a0004444608ef821084380940008888c091cf888888c112904212043629460206581020561c7e0ea020821020b86000222222264000492491c541111115239f141111122fd1b202c05836d7e02c05ad00813d01a901010113a0ed308910890001249246e482108681095008b08a0890002089888910ed0888a08a90000208250208254a62dc22222222c40008222222245fa22222222844a408208e08208f218a31c220842112ca4800a602040810259e9c6d0dd5100a6d80a0280aa220f09441084a44008e6a04401206031c7e12591800041282a0833d61311520002113113246a11141132000084a13042c2beb1115112000113115243011151112000113115124300a021784a0007e03019e406db0198130c0446c4800045c444953c92491dff113114252d115111200024924753e83084242c9d0842c105258d4222622224000222422224aa81988210848593abf42200901202404809918b902409421704a000924923000492491de70872108425aaa0820820840e46000222222284b4e040e30204081247aaa119021505059f64924918001221115120001111131424e00214081be3039c00020080a605139e009ea214088a888a10000908c0900004e108
private def chargeTapePart226 : Nat := 0x9248c0012491801111128239f08427084322800113111723a0111118200011115122403084270c8ae802109c219140008988b91d004260842271400098888b11d002482b82c02600024aa224000222488400049486ff8495448e7c9104448e7c1500168038150000444c5c80009258e0183440ea033b9f316112239f11119200024b2373e10a261095cf0209c6c260001315a1095cf1081485212b9208421b94000888a912728106040f11070000408102985473cb404104121e54d0986139c21098ae48211882199400088888b11294021084282a0304206b04138c0001809fc0c0808a51507694e40277df015004e027281b4ed08894090000888a891cf0b88a091a80888c090000888b091cf08b8a091a8124924600092491801249246e7c210bc2828001151132350099611850558e26c22445fa2100821036991014492300022a24245fa49248d7e84810843428001151122000249246bf444444588880105804104868c7502508c21598a5b83818604c01221ce3f021804c1090a000a1084210b4a000444444508519104104104184c0004444445085b88daa0180c060301a48848888889088020bc08208259861f8082082083c0260002222322477c1084210c84500022222e2477c10d82109400124924600092491dd1249246004924923aa614042199602043608421280005004104198d010a1084362bbe2492460
private def chargeTapePart227 : Nat := 0x84924a1c6111111115200011111132426249248c00124923a8249249180024924718492492300049248c00924924600092491cb41112154239f11161212000084c11042f2bf50902108685760496460004458450917894491c5e11161120001131132245e090211c8aec010417c1055300025124717844c4448800092491c5e09021084922800211112723b008421084332800111111723b00204101020b99c0008888d11d8042108471280011111623b0249248c0012492390249250dcf8421084962b9f08421087250002222232473e08208208399800088888c91cf88890a900008888899240810204084e67740040810204273380011111a23a024924600092491800249239fc49246e7c924a1b9f0204101023c2623c26111111524262492475d04444454800092491cb4111111332000249248e1304210966500022222c400049250e9f84210e4a000444548939444449c918423087059ca2222a449ca49288c001249239ca492460009248c008102040812f7ce0004444498918460444c8ff8216842109ca000544444c8ff81041d41041300011711123fe1171111200015111123fe9600f03c0f0bcb824d4e7c0680d7040740680d172dc16e7830e4a9009c08700011a101304ae4892491d41249246000924923a7e0d808209e6806223224000242a2a473c242a2a400049249180024924739492491800249230024
private def chargeTapePart228 : Nat := 0x800249235f80822860e660004242e2400008408a0e2680810dc21280019111254533311254424923a8849248f07602108425af0492491e1c0862128425a8849250c000a0a8889000189888892a2124924739410410c1e0cef8504607030002492394c2302224a8a1605e1096a2928923a8a49288e5302020456f3bbe104217a02594c0404044222058688080280a028961300bbc29df08888c91df08b090917e021a60820ca6384222222a425aa22222400049248d0092492300049248da6124923403c020822193108889c11a6124918000842108e45496224222843844242e2400022223048601087412bbe111111520001111341240411119223be08421d04a000446448ef82108431214000888b911df042113488280011152323be1111173200011115223be041c182784919dcf88b0888910086610842528fc0e440835405884380002045016e0539038000630444813350384240856563c49248c000421084362a1908641084a50004a248c001249235fa120508060404d0837c15842118d253682a4222840005848102040ac5672dc20882a09c65240601010c042593800111111722520a821704a8047041281065316e1615112000304a1085852dc1184410c4a480440dc5b80c2100002162c212b921145111239211111620002492874fc210e825000222a2449ca49448e728888d9230924918010410412c1a8d1
private def chargeTapePart229 : Nat := 0x84a0004e444876a005904131c85d104105231be2492371804085ea04e80484845485d8081ea0408138fcc0421094df12491a015c138124124cd409249236dd0222222437d208c2108ca4fc5c4444c83f010690413833000111911220126118002511d1d08b41096139648c002248e4e9288e8f088b09928f124923a3c23222480649246000444458800021084d52ca711122824800204301a484f09c217288580622c8240001205e131400108b0992138421154250002222e2484e10b101090b00c29305632bd624a2467b82d0a42129da16040ee0204e3f0444648968092891da0084210d4a8f4924919b808436084a3f1c444880009248dcfb2491800249234020820ba082e98dc1b502082088627ec222222427e22c226241f84b042128008111121121117120fc80561084a3849648c0001d20488102727e49248dbf035a0082098df31088890df0c0908909f8842069010271f862c222241f8109ca1085c50001184220cca0004446080009258dcf92891b50c03c0810c18e98854448c88d4021b84256a051248da81249230004222222e44d6222223240000301a6806070181e8e93d089248c001249236fc492491800249248dbf0899088a90ea12012042128005c118104119531590a021086251822622c240005084210c8a0032010e0808f39be2492466e045045086e09248c0008c888910082088083a180022511
private def chargeTapePart230 : Nat := 0x504448bf492491afd249230020820820f460002084210d4b2489249230002222226492422223247c24924600410102040f5380010421086e59244924918001111113249211111923e124923000108430595cf9449235fa492c60009250dcf89088c11258821804282a015111112000249246e4908444888000444444c8cf844464449114a248c0012491dee24a23b48222324a82c924740c0ef020c0873c5e0e021088b1784444a04800044494449598924923a82a222c2488a49248c00124a2388a108421b84b11492492300022222a2488a108436095df02e82082d820980030210ac212bb40c02109c25000a22224246aaa22222645fe222223244a408288208244063844a248c0048e10842537c49248d0084411844b4149000c07353680c064c48fc08425096252dc0820dc0826187e042d0842728fc414111200012111822ad2102108431280018429085812a8508421085892a2e19821085e50004222226450b182082082592637c054604520404548000b8230208232e62dc09e0c80822185d84370842500036222400100a421094e4125918006042f084a00044c44d086e021d04250002230240004b238062230240004b238060fac240e0e873e4a2396e4b2396e22c6224000492472dc4dc448e48112d20409c000361a21800391891310d104082919130c898900020a8891680d888911334102082f990484590
private def chargeTapePart231 : Nat := 0x8414842b0945d84e14246128b22e06020239444a40ae4e020202313a3f40a414133320a3249235581b842128008111120dc4492465bc4464482ec2f0858128001a1111200024924600092491acd249246004360842128dc81111120dc05a04184130bb0587c4041300056111120ca51116120bb16115120b04514120a302dc0818804e00144458482ede10854128a41164120a309c21485650006084270a4a2b941084c1414520a09899051842e484612800161411120e14562c504304c3280ab2c0c0810ac0e000217a023280016311220ca11804d0414cc0014128421414890892889907e0ad827820926000c26222442241085c30a4a000410d8212800117111221be0a021086052dc4c38102ec0a5393f1115113213f0410cd7c120c3f044c584883f1830a021294708233a782082298000d86084212146524482182086a9860944923000262230400009a082083398001102040810abd89c9e12491d3d249239ca38208b3166000108461694b09821107012bc125143000128421a15cf88c0890000a088a11cf8e0840c6688672449250dc48821605a50002282284437022222c400010b42109ca80410410412eb300004106705332010842c0b0a00092491b922492300049250da28b88890001608208215264961084210d4a85ca2491800111155200024b230001084416a4a0004445908ef84445548db84444cc8db9
private def chargeTapePart232 : Nat := 0x60c105f54ce7c210a8e92b6e24a246bf092491d790204081ee777c49250c0012491d46249248c00088888992490421084342be1020408192c8eef84448458892c9248d7e124a2394c49248ea208888a900008888b0925312492394c2222c245f8030180c2804027692624c44445884b408102f40ba38bb24963000492300049286e7c444468870844445884b4684488001c44448384b248c0022491a262592327f63042128e120421b04a2ec924a1800249246a1492491b6e1111117224b2492460009248dcf92494373e1084210d0a708c44445884b408102f40ba38bb2492350a49246a1584444485bc4464482ec4c44548627481020409138e1249246000444444c84f03608441280051111121da0d8210842527e8222222427e1084210e0a3043420423280072111120e11161112000249248c0012492460049249180011111192566041041041d8c0002108421996a3888a88a92a21c23684232ccb11611112442289247108458444880004c444449108a1904222bb6111116200011411322d0151111222624106e042316f126411213fac5c7810204e3847141041b0130bb0c80c06037980dcc91760408146a969c5712492300049248d4292492350a08173040819c001289232df98e0820826194222322417610c14128a311a111200018111120ca50821684a2ee010854128a41164120a30a861704a001085844832
private def chargeTapePart233 : Nat := 0x73f222844c422622c44d64a2460009248dcf94491b9f1118122d0041cc504c8980b80c040bd3a19360550102dce750446c48000218842929da085810b4a751940104144c6ac92c8d9e924918002492373e49246cf40c302d409ced12908910b7a0b88890001449232de03003180c0060030f6e34000888d11df12491b9fd0421094d59649196f11113132000249248db700fc80601814060549ab911111121ab79318104104c4fc9008425114791902440ad42716418942109400310888907090888c0905d80a0280a3a2c49b9bea1643222244001ad0180c060322a48912492338434222241c2e2222241c21086e10940008c0889106512492373c49248dcf0c370842527e24a222427e2c2222400089248d130103dc1030273b424c222427f61808208261c222a222240002622222427e40c821084a328164104105d30c10ade2084a00158444483283028c2128000842e484a00044550484fc9289193f0c4a1184a385884444838455c304174130bb4704806035800d4c91760e0180c068b52acd22b8093c08c4e8fd028c684488001c4444838461a8425000087882086688459247108581a20421b380015111224422c1ac110ced8b248c0022491a262592327f63042128e120421b04a2ec924a1800249246a141042141d4c000444648ef8924918002492395204106020622e3800088216a4aef824106e500051246000
private def chargeTapePart234 : Nat := 0xc0c20303020fa9148266222641540b80b80826000b0856109451a8a88904d85c90842510c0d638208c6000f18421294651449195e1311162000249286a1492491a85884210948535404812e281204c2ca71249248d47888888c90b704210e0a000210842a815290421085aa2a2e1111143222e1311162000249286a144c445c8a1492491a8588421094853541086e11954784240924571249248d478381698801082000066208463296f0a541085050004422228424022e222417609a0820a6a980018210850928aa0a82109d0514880280209869851a0e1094c51362222c44000892467689248c009248c00ec0820820989f924a232780f408260014222241c249230001d84212a264492344c4e222427e89248c9f88888d10608701084a0011248cd5d423084a44846c4483ca2016c0409c7088c88900012c918f211c1200026118f2027ac810204e0009248c0012491b9f2492367a496467bc9248c0016491ad01d8240949f81030da8139da28a233b4713282098001649193f31711120f27a42108ca32838084251e45923000f5106c200e03a8001449231e482a22240001305c109ca5649249180008421805053d004ae2020409c00088b89000125119ef057062041300031151121ef0632c10412cc5bc9248c0012491b9f2492367a109c217940004210874500022223044d62238400049835a04923000492373e4923
private def chargeTapePart235 : Nat := 0x8445c44482ec214ac25088a2c844458480001bc0440fd1400453d017d62d82b8273842141455088888a1000088888a1090088c888905d88a888905d924918002492347a49248c001449232de49248cb7d8888904dc0215042128002512462ec92460006108436280011613120b204141022190e000924919ee2492467689248c003088888909f81020408105dce305844444800010410420773159084210d4a00044445c906858450900c44554950492c8c0012891cb72611c032894373ecf82a0300c21bf2a3dc42a22a42de22a2224000236224001182b020820989f8908889909e12491800041e010423000118111216f13d41084a4fc50c44484fcc84444484fc410c4250945904210b1a5154030180c06037740120009248c0012492371837481020409c9f930888909f9888888909f8421884e228b2249230003088210d8a00044584c482c8210842c69455320820a08984d90210d42500034222240001784210a0a5bca248c00124a1d5d04107904d3f045c4493f04c584892c49249180024a2460009249239f822222a4860492491800111111524301111a123be0410410dd251300008422590e577c22222264000492491aec3111113216f04105d05b30bb249235d889248cb7888c8905d92492300049249198b191111120003111111213f08421086a518238a0820d209800060820ba0b66176222a2c415c9c019
private def chargeTapePart236 : Nat := 0x2842a0b0a21836184850e011af8a08a318001b0888903830888a902b82502a02e98000c21904242800117111220fc16141120004492466f819c144104c00045c4448000a249180021511122d0118111222611511122264492466ae844444844878a0384081380038505358131ef58901384a001a0d104b04c6ac924919da11911120fc0a981084451e4822222c40001b0c21114000888a8927298103582084640222222264310109621090a00021914212800249246e7c60c444800188444486f845484485bca044448a5c45c4448000a2491a97131721216f1012e904130fc126111120fc1288d084a00109844483f026385812800231141216f24026104a4496811ef028138fc0431976c130f212551120f20cc3c16810cc314850a02b28b2613142086051053056300009c280a4a2ecc4c4c82ec4850548000404804a2db307c121227206f0810825e0304c84918000a0210c8a0004c445882ec9250c5d9250c43124a18002491886249246a80a2491800249246e7ca249196f2492465bd610b825176e0842909400125118bb112182057020418105d0e0004446880011248ced12492347a512460009248dc61449232de2820820e861642222e416449246a143c084a0021246385c4444485bc4464482ed44444485bc4464482ec104268174330000842a0ac251642282824164222302400018942108ca001884444c8384
private def chargeTapePart237 : Nat := 0x41121bd249248dcf12492466f44444845480004444444c84ee801360408e02722449249196f821111120e1104210864328bb084210a98516411e81440410a187000c26222240e00470102142e2384713231112000249248c2b862830020a6607020a8410b0a0c8267842728250b8c109c25000c28421304a09c9444c4809560415c104b30001151122025161131201d111219200012142122000121321220fc2492463f02d09041414002823084c119452088898b104891889890000c211982c2886111217207108434190a15c204105b10350c000445445081982190c21214000b888891042a6852881010c0716a04004810082286b9838996108828286b249248c2b84360842504a190428084a001c444c44809c458844809460c4448074c3084702819111125201911113620131044b2a8a00021530a5000522460742630de50332085412800020129e9807a40004330a4a00050c4c8001124621921493c12cc0009450c559448c431448ced7021094708421d08a2ec6844800212464e6124644892c642dc50483840d10c040a23800171113216f41114221651319120bb280c78f9270ae104087b1800042115ca0002208ae50001b0c8128000c598604730002c9230e00832a808209800020820f00826000222302241f8040ce520408138cd0b9010842519a1089e8084a00045904448334350b05604130c532141420bb
private def chargeTapePart238 : Nat := 0x211090f28001118120002592303a109c322819090215b0a06060410d084c04c4446080004c45480743981051300011911200024b2300049446218213082f0940008988b0905d924a23176a825b2082634e4a248cd3894088907e02e9808609a634e700b74204181396f1431111216f20de1084251f82622e24176784285184610ce224241008a24615c49c44486f445085080009249191f0440813e214c00008102340e90270002222e2241ee0881027c80985d88889b0905dbc212202513222e22240ae49248d4292492300049248d4296491800291111215c13111420002492300023422242b8228228423e49248c8f8d088890002da108421295c1842190ca2ed0e08c6128571515112000131311205724924615c9648c16b2089900eb0891900d8a0823191980008891b900c842b0842e2800111a11200011161120381141115202f1311172023401041a02301d11111a2000111151201d11113820191a040d81e0c11c00020be3020a6607023842c090a0009289188009521085650004622228410c422a2441001084e110d45000226222840de040e6021418e39bd1121116213bc0044810240e448924919bd91111120e10942250428280004148184114c0004444460800044444508a402180421294fa0107a50146010a20de8898b0890de8908a08990de84210866328bb11111152000111111322902111

private def chargeTapeBlock (page : Nat) : Nat :=
  if page < 239 then
    if page < 119 then
      if page < 59 then
        if page < 29 then
          if page < 14 then
            if page < 7 then
              if page < 3 then
                if page < 1 then
                  chargeTapePart0
                else
                  if page < 2 then
                    chargeTapePart1
                  else
                    chargeTapePart2
              else
                if page < 5 then
                  if page < 4 then
                    chargeTapePart3
                  else
                    chargeTapePart4
                else
                  if page < 6 then
                    chargeTapePart5
                  else
                    chargeTapePart6
            else
              if page < 10 then
                if page < 8 then
                  chargeTapePart7
                else
                  if page < 9 then
                    chargeTapePart8
                  else
                    chargeTapePart9
              else
                if page < 12 then
                  if page < 11 then
                    chargeTapePart10
                  else
                    chargeTapePart11
                else
                  if page < 13 then
                    chargeTapePart12
                  else
                    chargeTapePart13
          else
            if page < 21 then
              if page < 17 then
                if page < 15 then
                  chargeTapePart14
                else
                  if page < 16 then
                    chargeTapePart15
                  else
                    chargeTapePart16
              else
                if page < 19 then
                  if page < 18 then
                    chargeTapePart17
                  else
                    chargeTapePart18
                else
                  if page < 20 then
                    chargeTapePart19
                  else
                    chargeTapePart20
            else
              if page < 25 then
                if page < 23 then
                  if page < 22 then
                    chargeTapePart21
                  else
                    chargeTapePart22
                else
                  if page < 24 then
                    chargeTapePart23
                  else
                    chargeTapePart24
              else
                if page < 27 then
                  if page < 26 then
                    chargeTapePart25
                  else
                    chargeTapePart26
                else
                  if page < 28 then
                    chargeTapePart27
                  else
                    chargeTapePart28
        else
          if page < 44 then
            if page < 36 then
              if page < 32 then
                if page < 30 then
                  chargeTapePart29
                else
                  if page < 31 then
                    chargeTapePart30
                  else
                    chargeTapePart31
              else
                if page < 34 then
                  if page < 33 then
                    chargeTapePart32
                  else
                    chargeTapePart33
                else
                  if page < 35 then
                    chargeTapePart34
                  else
                    chargeTapePart35
            else
              if page < 40 then
                if page < 38 then
                  if page < 37 then
                    chargeTapePart36
                  else
                    chargeTapePart37
                else
                  if page < 39 then
                    chargeTapePart38
                  else
                    chargeTapePart39
              else
                if page < 42 then
                  if page < 41 then
                    chargeTapePart40
                  else
                    chargeTapePart41
                else
                  if page < 43 then
                    chargeTapePart42
                  else
                    chargeTapePart43
          else
            if page < 51 then
              if page < 47 then
                if page < 45 then
                  chargeTapePart44
                else
                  if page < 46 then
                    chargeTapePart45
                  else
                    chargeTapePart46
              else
                if page < 49 then
                  if page < 48 then
                    chargeTapePart47
                  else
                    chargeTapePart48
                else
                  if page < 50 then
                    chargeTapePart49
                  else
                    chargeTapePart50
            else
              if page < 55 then
                if page < 53 then
                  if page < 52 then
                    chargeTapePart51
                  else
                    chargeTapePart52
                else
                  if page < 54 then
                    chargeTapePart53
                  else
                    chargeTapePart54
              else
                if page < 57 then
                  if page < 56 then
                    chargeTapePart55
                  else
                    chargeTapePart56
                else
                  if page < 58 then
                    chargeTapePart57
                  else
                    chargeTapePart58
      else
        if page < 89 then
          if page < 74 then
            if page < 66 then
              if page < 62 then
                if page < 60 then
                  chargeTapePart59
                else
                  if page < 61 then
                    chargeTapePart60
                  else
                    chargeTapePart61
              else
                if page < 64 then
                  if page < 63 then
                    chargeTapePart62
                  else
                    chargeTapePart63
                else
                  if page < 65 then
                    chargeTapePart64
                  else
                    chargeTapePart65
            else
              if page < 70 then
                if page < 68 then
                  if page < 67 then
                    chargeTapePart66
                  else
                    chargeTapePart67
                else
                  if page < 69 then
                    chargeTapePart68
                  else
                    chargeTapePart69
              else
                if page < 72 then
                  if page < 71 then
                    chargeTapePart70
                  else
                    chargeTapePart71
                else
                  if page < 73 then
                    chargeTapePart72
                  else
                    chargeTapePart73
          else
            if page < 81 then
              if page < 77 then
                if page < 75 then
                  chargeTapePart74
                else
                  if page < 76 then
                    chargeTapePart75
                  else
                    chargeTapePart76
              else
                if page < 79 then
                  if page < 78 then
                    chargeTapePart77
                  else
                    chargeTapePart78
                else
                  if page < 80 then
                    chargeTapePart79
                  else
                    chargeTapePart80
            else
              if page < 85 then
                if page < 83 then
                  if page < 82 then
                    chargeTapePart81
                  else
                    chargeTapePart82
                else
                  if page < 84 then
                    chargeTapePart83
                  else
                    chargeTapePart84
              else
                if page < 87 then
                  if page < 86 then
                    chargeTapePart85
                  else
                    chargeTapePart86
                else
                  if page < 88 then
                    chargeTapePart87
                  else
                    chargeTapePart88
        else
          if page < 104 then
            if page < 96 then
              if page < 92 then
                if page < 90 then
                  chargeTapePart89
                else
                  if page < 91 then
                    chargeTapePart90
                  else
                    chargeTapePart91
              else
                if page < 94 then
                  if page < 93 then
                    chargeTapePart92
                  else
                    chargeTapePart93
                else
                  if page < 95 then
                    chargeTapePart94
                  else
                    chargeTapePart95
            else
              if page < 100 then
                if page < 98 then
                  if page < 97 then
                    chargeTapePart96
                  else
                    chargeTapePart97
                else
                  if page < 99 then
                    chargeTapePart98
                  else
                    chargeTapePart99
              else
                if page < 102 then
                  if page < 101 then
                    chargeTapePart100
                  else
                    chargeTapePart101
                else
                  if page < 103 then
                    chargeTapePart102
                  else
                    chargeTapePart103
          else
            if page < 111 then
              if page < 107 then
                if page < 105 then
                  chargeTapePart104
                else
                  if page < 106 then
                    chargeTapePart105
                  else
                    chargeTapePart106
              else
                if page < 109 then
                  if page < 108 then
                    chargeTapePart107
                  else
                    chargeTapePart108
                else
                  if page < 110 then
                    chargeTapePart109
                  else
                    chargeTapePart110
            else
              if page < 115 then
                if page < 113 then
                  if page < 112 then
                    chargeTapePart111
                  else
                    chargeTapePart112
                else
                  if page < 114 then
                    chargeTapePart113
                  else
                    chargeTapePart114
              else
                if page < 117 then
                  if page < 116 then
                    chargeTapePart115
                  else
                    chargeTapePart116
                else
                  if page < 118 then
                    chargeTapePart117
                  else
                    chargeTapePart118
    else
      if page < 179 then
        if page < 149 then
          if page < 134 then
            if page < 126 then
              if page < 122 then
                if page < 120 then
                  chargeTapePart119
                else
                  if page < 121 then
                    chargeTapePart120
                  else
                    chargeTapePart121
              else
                if page < 124 then
                  if page < 123 then
                    chargeTapePart122
                  else
                    chargeTapePart123
                else
                  if page < 125 then
                    chargeTapePart124
                  else
                    chargeTapePart125
            else
              if page < 130 then
                if page < 128 then
                  if page < 127 then
                    chargeTapePart126
                  else
                    chargeTapePart127
                else
                  if page < 129 then
                    chargeTapePart128
                  else
                    chargeTapePart129
              else
                if page < 132 then
                  if page < 131 then
                    chargeTapePart130
                  else
                    chargeTapePart131
                else
                  if page < 133 then
                    chargeTapePart132
                  else
                    chargeTapePart133
          else
            if page < 141 then
              if page < 137 then
                if page < 135 then
                  chargeTapePart134
                else
                  if page < 136 then
                    chargeTapePart135
                  else
                    chargeTapePart136
              else
                if page < 139 then
                  if page < 138 then
                    chargeTapePart137
                  else
                    chargeTapePart138
                else
                  if page < 140 then
                    chargeTapePart139
                  else
                    chargeTapePart140
            else
              if page < 145 then
                if page < 143 then
                  if page < 142 then
                    chargeTapePart141
                  else
                    chargeTapePart142
                else
                  if page < 144 then
                    chargeTapePart143
                  else
                    chargeTapePart144
              else
                if page < 147 then
                  if page < 146 then
                    chargeTapePart145
                  else
                    chargeTapePart146
                else
                  if page < 148 then
                    chargeTapePart147
                  else
                    chargeTapePart148
        else
          if page < 164 then
            if page < 156 then
              if page < 152 then
                if page < 150 then
                  chargeTapePart149
                else
                  if page < 151 then
                    chargeTapePart150
                  else
                    chargeTapePart151
              else
                if page < 154 then
                  if page < 153 then
                    chargeTapePart152
                  else
                    chargeTapePart153
                else
                  if page < 155 then
                    chargeTapePart154
                  else
                    chargeTapePart155
            else
              if page < 160 then
                if page < 158 then
                  if page < 157 then
                    chargeTapePart156
                  else
                    chargeTapePart157
                else
                  if page < 159 then
                    chargeTapePart158
                  else
                    chargeTapePart159
              else
                if page < 162 then
                  if page < 161 then
                    chargeTapePart160
                  else
                    chargeTapePart161
                else
                  if page < 163 then
                    chargeTapePart162
                  else
                    chargeTapePart163
          else
            if page < 171 then
              if page < 167 then
                if page < 165 then
                  chargeTapePart164
                else
                  if page < 166 then
                    chargeTapePart165
                  else
                    chargeTapePart166
              else
                if page < 169 then
                  if page < 168 then
                    chargeTapePart167
                  else
                    chargeTapePart168
                else
                  if page < 170 then
                    chargeTapePart169
                  else
                    chargeTapePart170
            else
              if page < 175 then
                if page < 173 then
                  if page < 172 then
                    chargeTapePart171
                  else
                    chargeTapePart172
                else
                  if page < 174 then
                    chargeTapePart173
                  else
                    chargeTapePart174
              else
                if page < 177 then
                  if page < 176 then
                    chargeTapePart175
                  else
                    chargeTapePart176
                else
                  if page < 178 then
                    chargeTapePart177
                  else
                    chargeTapePart178
      else
        if page < 209 then
          if page < 194 then
            if page < 186 then
              if page < 182 then
                if page < 180 then
                  chargeTapePart179
                else
                  if page < 181 then
                    chargeTapePart180
                  else
                    chargeTapePart181
              else
                if page < 184 then
                  if page < 183 then
                    chargeTapePart182
                  else
                    chargeTapePart183
                else
                  if page < 185 then
                    chargeTapePart184
                  else
                    chargeTapePart185
            else
              if page < 190 then
                if page < 188 then
                  if page < 187 then
                    chargeTapePart186
                  else
                    chargeTapePart187
                else
                  if page < 189 then
                    chargeTapePart188
                  else
                    chargeTapePart189
              else
                if page < 192 then
                  if page < 191 then
                    chargeTapePart190
                  else
                    chargeTapePart191
                else
                  if page < 193 then
                    chargeTapePart192
                  else
                    chargeTapePart193
          else
            if page < 201 then
              if page < 197 then
                if page < 195 then
                  chargeTapePart194
                else
                  if page < 196 then
                    chargeTapePart195
                  else
                    chargeTapePart196
              else
                if page < 199 then
                  if page < 198 then
                    chargeTapePart197
                  else
                    chargeTapePart198
                else
                  if page < 200 then
                    chargeTapePart199
                  else
                    chargeTapePart200
            else
              if page < 205 then
                if page < 203 then
                  if page < 202 then
                    chargeTapePart201
                  else
                    chargeTapePart202
                else
                  if page < 204 then
                    chargeTapePart203
                  else
                    chargeTapePart204
              else
                if page < 207 then
                  if page < 206 then
                    chargeTapePart205
                  else
                    chargeTapePart206
                else
                  if page < 208 then
                    chargeTapePart207
                  else
                    chargeTapePart208
        else
          if page < 224 then
            if page < 216 then
              if page < 212 then
                if page < 210 then
                  chargeTapePart209
                else
                  if page < 211 then
                    chargeTapePart210
                  else
                    chargeTapePart211
              else
                if page < 214 then
                  if page < 213 then
                    chargeTapePart212
                  else
                    chargeTapePart213
                else
                  if page < 215 then
                    chargeTapePart214
                  else
                    chargeTapePart215
            else
              if page < 220 then
                if page < 218 then
                  if page < 217 then
                    chargeTapePart216
                  else
                    chargeTapePart217
                else
                  if page < 219 then
                    chargeTapePart218
                  else
                    chargeTapePart219
              else
                if page < 222 then
                  if page < 221 then
                    chargeTapePart220
                  else
                    chargeTapePart221
                else
                  if page < 223 then
                    chargeTapePart222
                  else
                    chargeTapePart223
          else
            if page < 231 then
              if page < 227 then
                if page < 225 then
                  chargeTapePart224
                else
                  if page < 226 then
                    chargeTapePart225
                  else
                    chargeTapePart226
              else
                if page < 229 then
                  if page < 228 then
                    chargeTapePart227
                  else
                    chargeTapePart228
                else
                  if page < 230 then
                    chargeTapePart229
                  else
                    chargeTapePart230
            else
              if page < 235 then
                if page < 233 then
                  if page < 232 then
                    chargeTapePart231
                  else
                    chargeTapePart232
                else
                  if page < 234 then
                    chargeTapePart233
                  else
                    chargeTapePart234
              else
                if page < 237 then
                  if page < 236 then
                    chargeTapePart235
                  else
                    chargeTapePart236
                else
                  if page < 238 then
                    chargeTapePart237
                  else
                    chargeTapePart238
  else
    0

private def chargePackedCuts : Nat := 0x9ffff6fff7ffffc8113fa2f501fff1efcfdbfc20604461f87fe18fff7f0866fbc6b06b77c1e3f000c07ffff059532760128dfc0fff7c7010b17f03f7dfe09efff7c079efd0b20401f01e6fffffc31ffc078fc00301ffff01aec9ffcc8f7fc03ffdfffffffff00c3f0ffc31ffe401ffef7fffffff007efff01fffffc019b7fcaf47fff0061f87fe18fff40157ef4dfc47ff00555007ffffffc0148a4cc07ffff0052242ffec5ffc013f8ffffd80df003ffff7ffffffc00f37fe09c7fff0034a7639abfdfc00abf7aa03f7ff0029d1081bfff7c009681c4308f7f0025a06d47f1c04008a67ee9d7fff0021dfbfffbc404007efbfc13dfff00184f2249ab6dc0056b982e4d3df001554fdefffdfc004ffffb7ffbdf0013bf128005ffc00451b48fffdff0010bfdfffffffc004279cd97e347000ffffcffdfffc003fffdfedffff000fff7c7010b14003ffde7ffffff000fee9ffddc1fc003f7fdf2141ff000f3dfbffdfffc003cf7eff7ffff000f37fe18f7ffc003100451d91ff000b2a64ec0251c002aa69bc0f79f000aa93167ffffc00277ffa10001f0008a3691fffffc001fffef6f7fff0007efbfc17fffc001e6fffffff7f00066ffffdffffc0019b7f2afdd1900061f87bffc7fc001553508afbdf0004c0bec38b7fc001124449b7fff00042fff36f79fc001012ff1887ff0003fba7807bc7c000f37fe09c7ff00034bdfeff7ffc000cc60ffffdff00031752dfffffc000c5d451fe511000311589c01ffc000c268fe3dfff0002cfc883fbd04000acc4367dfff0002affffffa9fc000abffdfbea7f0002a193e531f7c0009ffff6fff7f00027c6630945dc0009ebff711fff000277d2609fffc000877eef101ff0001ffff9fffffc0007ffbf7fffb70001ffeef70847c0007effbe447ff0001effdc01041c000697bfc79fff00019bffcc7fffc00066ffcc6307f00019bf7cae507c00066dff2bd1e700018c4b97ffffc00055fbf4ea83700014e8840dfffc00051ed2a7ffff00013f85ef86f7c0004fe0fbe5c7f00013bf128005fc0004da0f5c5b1f00012dbc25687fc0004290c37ffff00010228340407c0003fba7ffffff0000fdf7f827ffc0003dfbdfbf7ff0000f3fffdffffc0003cfff7ef7ff0000f37f81f471c0003cdefdfbf7f0000f213e1bd7fc00035adefff7ff0000cfffffdfffc000331dc5fffff0000c3f0ffff7fc0002d149cc5fff0000abfa9fffffc0002aa800ffdff00009ffff6fff7c000277ffa1000100009dffb0f7ffc000276ffff7fff00009c7efdffffc00024a0c14c7ff0000877eb9dec4400021cfdffffff000085ffbae7ffc000213cfffb88700008097fffdffc0001fffeff7fff00007bff70041040001e6f7b3210100007909f0deb7c0001aebc214f1500006b5fffb7ffc0001ad6f7ffbdf00006a21f4e200400019fff2fffe5000066ffffff31c00019b7f2afdd100006631fffe7fc00018f0570637f00005a073e1fffc0001680f3fd501000055fbd501ffc000155400fff7f000053a21037ffc00013d0ee1ef7f00004e7fffffffc000138fffffd8d00004b64e9fd9fc00011550e4ffdf000042fff79fffc000109c83fffdf0000404910dfffc0000ffff7fffff00003fffd40005c0000fff7effff700003ffdf4004040000ff21fae91f00003fa875306c40000fe3b0a97c700003f39882f0c40000f7effff7ff00003d80079fffc0000f3dfffffff000034247fdc7fc0000cfffe5fef70000336ff95e8f40000c5d4b7ffff00003100451d91c0000abf7efa9ff00002afdfa7541c0000abf7aa03f700002ae5b8f11fc0000aaa7fe7fff00002aa9fbdfffc00009ffafff9ff000027f0c03001c00009dffeba1ff0000277eec407fc00009cc3ffff6100002605d8bff7c00009692f407ff000021cfff7fffc00008737ffbf7f0000217ffbae7fc000085ffbaa2e70000213cdfffffc000081b820f7ff0000202fd14bc7c00007ffbdfffff00001fdd3ffc31c00007f5ed6fdff00001f94e2ff7fc00007bf017604700001e7fffbc7fc000079bc31ffff00001c0c7fc17fc00006bc212aa7f00001adebe7d11c00006a24a81d7f000019faf463f7c0000663b8bdfff0000198c1fffffc0000631fb39c07000018b9d12b47c000061f879ffff0000187683ffdfc000055fbffff7f0000157ef4dfc4400005553fffffd00001554fdefdfc00005551380b4100001216241adfc0000451e6f7fff0000112a25547fc000043bf5d1141000010bffffdffc000042fde1b7ff0000109e7ffdc440000427980f7ff00000fff7a0010400003ffde7ffff00000fff78001fc00003fba6fff7f00000fdffd05ffc00003cf7ffffff00000f37ffffffc00003cdff8271f00000f37fd257fc00003c8580ff7f00000df476a6f9c000034bb89ffff00000d2e6597d04000033e038807f00000ce4cffdffc0000337e54007f00000c63fff97fc00002d828bd90100000b5bd537ffc00002ad14d495f00000ab2761380400002aa9ffffff00000aaa007fffc00002aa800f7ff00000a6ee23141c000028e538bcc7000009fffe1febc000027f0bdf0df000009cf2f101fc00002730ec46c10000097f83cdffc0000228da47fff00000873fbc4f7c000021cfdfffff00000873b0605fc000021ce69c0050000085effffdfc0000213b1cdfff0000080993809fc00002025ffdfff000008092ef31fc00001fffef7fff000007ffbf7fffc00001fdd37fe7f000007efc07fffc00001f94e2fff7000007d59471ffc00001efdfa305f000007afc0f11fc00001e7fffbc7f000006bb23dfffc00001ad7ffffff000006b5bdffffc00001a5eff7fff0000067fff2ff7c000019fff2f97f0000066307ffffc0000198c1fefdf00000642df8e17c000018f057063100000631ff2d87c000018966fdfff0000062247b5ffc0000187da60fdf0000059f9107ffc00001653f085ff00000563dc76d5c0000157fffffff0000055f93aa0dc00001567a815ff00000555135607c000015370bdce70000054c31717fc000014ef587f7f00000522427fffc000013fffedfff000004fffd6bffc000013f83ef971000004efd86f7fc000013908fff7f000004e37f5eac4000012ff577fff000004bfce41ffc000012ff079bfd000004b23a3f7fc000011749c31d7000004554397ffc000011538cea7f000004530c7fffc000010e7f789ff0000042fff79ffc000010bfdcdc050000042f7f75e04000010a4edc7ff000004290c37ffc00001086454d470000040dc107ffc00001037041e7f000003fffdffffc00000febdacfdf000003f7e3dfffc00000fab28e1ff000003d7e07887c00000f4a127feb000003c85ffedfc00000d9b3e4c97000003602ea5ffc00000d6b7bffdf000003513e549a400000d3f9e57b50000034bb35a25400000d29d939ff0000033937ffffc00000cdf657fff00000337d50b85c00000cc786dfff000003318fff01c00000c63fffe170000030fc3ff7fc00000c3ed307ff000002d84a9fffc00000b5b33fa9f000002ca9cca9fc00000aaa7aaa9f000002aa8007ffc00000a744206df0000029a54ea7fc00000a3efeb81f00000277ec0ffdc000009cc3fff7f000002730dffffc000009c7ffffff00000271bec71fc000009b4601fff000002605f61c5c0000096843ff610000022effff7fc000008aa8727ff000002299fbfdfc000008a654dfff00000228f37bdfc00000877eef1010000021cee4d1fc00000869f1ffeb0000021a7c05ffc00000867001fff000002197e22bc40000085ffe6dff00000217e26035c000008520eb20100000213cf7fffc0000084f301fff00000213cb887fc0000084f2de47f0000020fac18f7c0000081b81cd0700000206df781fc0000081141c1ff000002025fea7fc00000804c3db7f00000200311fa2c000007f74dffff000001f8829e304000007bffdffff000001efff7b7fc000007bf9b005f000001efdeffdfc0000079fffef1f000001e7ec092140000079efffffd000001e6ff04e1c0000079bdfbf7f000001b01752fdc000006bfc4dfff000001a8953ea7c0000069fcffea7000001a2a3f3a7c0000067fff2fdf0000019a3d876dc0000066307ffff00000198c1fbdfc0000066123c07f0000018f05706340000063be50c1f0000018c4b97ffc0000061f6e37ff00000187d3f41fc000005b051807f0000016b7a9d37c000005a07fffff000001681ffbdfc000005953ef7ff000001652515ffc0000056b982e5700000157f4e9ffc0000053a1f9bfd0000014c5d1da440000052a7867f70000013fffffffc000004fffd6bff0000013d0ee1ef4000004efa4c17f00000139f147ffc000004e7bf63070000013987c5364000004e3ff637f000001368dbfdfc00000493d004cd0000011772dfffc000004554397ff00000114cffffdc0000044a83c4010000010e7fffffc0000042fff79ff00000109e6037fc000004214469070000010124437fc00000402fdfb2500000100bf7ec7c000003fba6ffdf000000fee8187fc000003f7dfe09f000000fdf417ffc000003f29c5fff000000f4a127fdc000003cffff7ff000000f3ffdf9fc000003cfe1247f000000f3dfffffc000003cf7eff7f000000f37fd257c000003c84f86f5000000dbc7d6ca40000035d93de67000000d6bfff7fc0000035affdfff000000d4495269c0000034fe7ffff000000d09d8891c0000033ffe5f15000000cff96c7fc0000033f5e8c7f000000cdf9831fc00000336e647ff000000cc60ff7fc0000032b781119000000c782b831c0000031b2cd4e1000000c63ffe5fc0000031752dfff000000c3f0f3f7c0000030fc3cdff000000c3b41fffc0000030b2b6cf7000000b40a3279c000002ca9f79b7000000acc4367dc000002afdfbea7000000abf27541c000002ae7391ff000000aaa007ffc000002aa8007ff000000a77ab982c000002958f3de7000000a3e85fffc0000027a1dc3df0000009dffae87c00000273ffb17f0000009cffb17fc000002730ff01f00000096de12b440000025b274fed0000009282fb5fc000002449f675f0000008bbfffea40000022eee64b90000008a9c67ffc000002299f53df0000008a654dffc00000228da47ff000000877ebc4040000021cfdffff00000084f37bff400000213cc067f000000843b40f040000020e97731f00000080993809c00000200316bbf0000007ffbf7ffc000001fdd301150000007f4ba5444000001fc6bff970000007effc07fc000001fbfef9110000007e7524274000001ec003dff0000007afc0f11c000001e7ffc2f700000079ffc2f7c000001e7fb0c0100000079edefdfc000001e6ffc31f00000079bc2695c000001bd3bd0870000006f1f0fb7c000001bc698d7f0000006d0803f94000001b367ffff0000006bb23fdfc000001aec8dfff0000006a82ff95c000001a89fb0610000006a20601fc000001a5dc5fff00000066fcbe57c00000198c1ffff000000631bf39c40000018942c7ff00000061f87fffc00000187e1e7e70000005adea8f7c000001680f1e6700000059f9101fc00000157e5407f000000555001ffc0000014effc12f00000053a0dfbdc00000147b4a9ff0000005152b7ffc0000013ff5fff70000004f43b87b40000013bf607ff0000004efd6a5fc00000139ffc51f0000004e61ffffc00000138ffd8df0000004e3bd505c000001305fd9f30000004c159f3fc000001224fc21700000045dfffffc000001177f72e70000004533ffea400000114c31fff000000439ff789c0000010e7f789f000000439fbdffc0000010e6fff7f000000434f8fffc0000010bf786df00000042f4dc5fc00000109e6f7ff0000004213357fc00000107d60c7f00000040dc1079c000000fff380050000003fb9f707c000000fe43ff7f0000003f7fffffc000000fdf8001f0000003f3afbc7c000000fc4158f70000003ef9478f4000000faaef9ff0000003eab7271c000000f7effff70000003dfbdfffc000000f6001e7f0000003cf7ffffc000000f37f82710000003cdefdffc000000f1f83c0700000036f1ffffc000000dbc7fcb7000000366cfdffc000000d9662b5f0000003602ea5fc000000d6bff7ff00000035adefff4000000d2366ff7000000342480c7c000000cfffe5ff00000033ffe5ffc000000cfff94b70000003318ffff4000000cc60ff7f00000033176737c000000c8a09ef500000031e0ae0c4000000c63fe5b100000030ed07ffc000000b5bd51ff0000002b310d9f4000000abf7ffff0000002ad13ddfc000000aaa7ef7f00000029dffff7c000000a744206d00000029bbb17fc000000a5f5c9c500000029516bedc0000009ffff7ff00000027febc3fc0000009ebffedf00000027aeec2840000009e8770f7000000277ffef7c000000982fffff00000025fe721fc0000009692f4070000002553787fc00000093a2d5c700000024a0c2cdc0000009127d9d7000000242c4835c0000008bbb94e500000022a55265c0000008a67ffff0000002299f537c000000873ffdff000000219381dfc00000084f301ff00000020450707c0000008097faff0000001fffffffc0000007fffe7ff0000001ffef00040000007fe497f50000001fdd37ffc0000007f5ed67f0000001fbef617c0000007e55d89f0000001f93e3f7c0000007bf7bf7f0000001e7fffffc00000079ffefdf0000001e7bf7ffc00000079bfc31f0000001e54d987c000000790b01ff0000001b78e59fc0000006d0803df0000001aec9ef340000006bb267ff0000001ad6f7ffc0000006b5bca510000001ab6c6804000000697bfdff0000001a2a4141400000068a8fd3d0000001a2a3f3a400000067fff29700000019fff2dfc00000067fcb7ff00000019fbf301c00000067e6498d00000019c99fffc00000066703987000000198c7fffc000000663001ff0000001987807fc00000062581fff000000187e1fffc00000061f6987f000000184d1fc7c0000005b09fb7f00000016b6914140000005a05193d0000001654fbde400000055fbf7ff0000001568a6ea400000055a245ff0000001554f5554000000555007ff00000014effed2400000053a2103700000014d2a7ffc00000052293307000000148909ffc000000520e54f1000000147dffffc00000051f384070000001472e9ffc00000051540dff00000014550217c0000005152f21f000000144a597fc0000004ffd7aff000000139ffd8b40000004e3d70a70000001301c3a040000004bfba4b100000012747031c000000494182990000001224fc2140000004531d65f00000010ef14c14000000439cd47f00000010bffffdc00000042fff79f00000010bdffffc000000408a867f0000001012dc17c0000003fffdedf0000000ffcde1fc0000003fbaf07f0000000febdadfc0000003f3afbc70000000fca717fc0000003d2849df0000000f3fffde40000003cfff85f0000000f3f8047c0000003c831bd70000000e10986bc000000369ddf110000000da02fb1c0000003673291f0000000d9aabc5c00000036679fff0000000d85c433400000035d93de70000000d7647ffc00000035b4e9ff0000000d6bfff7c000000351253570000000d2f7f8f400000034a739f10000000d151fa7c00000033fff97f0000000ce5ffffc0000003396631f0000000cc5a9cf4000000330e2a470000000c3f0f3f40000002d6f53a70000000b5b31ffc0000002d03fffd0000000b2a7b47c0000002ca9cca90000000ad38d77c0000002b20187f0000000abfa74dc0000002ae775f70000000a741bf7c00000029bcb7ff0000000a6f261fc00000029a54ea70000000a68774c4000000291499810000000a4485ffc00000028f40c4700000009fffad2c00000027febfff00000009fcfb014000000277fec1f00000009dffae84000000277ec1ff00000009dbfec44000000273ffb1700000009cfb0944000000273001ff00000009c847ffc000000271ffb1900000009c6fffdc00000026d1807f0000000956a55fc00000024fc0cf70000000923b87fc00000022a7187f00000008a3cdffc00000022544aa90000000877ffffc00000021cffbc5000000085fbc79c000000213cb887000000084f2de44000000213b1cdf000000084e41ffc000000210c8e15000000083e4fd34000000206e083d000000081b7de040000002017efd900000007fffbfdc0000001fe9cf7900000007f74ff7c0000001fdd37ff00000007f7104540000001fc9cbdf00000007efbfc140000001f9d857f00000007e55e7fc0000001f93e37f00000007dfe83040000001f7887ff00000007d59471c0000001efdffff000000079fffef40000001e7ffa47000000079ffc2f40000001e7e91ff000000079effff40000001e6f0115000000079256dc40000001e42fff700000006de3fe5c0000001b405f6100000006bd3f7fc0000001af4cc7f00000006b5fffb40000001aa9013f00000006a20aedc0000001a5eff1f0000000697699fc0000001a46cdff000000068bd4e5c00000019fffb1f000000067ffca5c00000019c8ca8700000006630037c000000191886c700000006436fef400000018c7ffff0000000631f2dfc00000018ba97ff000000062247b5c0000001887c7ff000000061f879fc0000001681ffff000000056401ef40000001554007f000000054be221400000014de425f0000000531859fc00000014ac5905000000052a2d7dc000000148a4cc10000000520e54f40000001455000700000004fa91fac00000013d0ee1f00000004efff61c00000013bff61f00000004efa4c1400000013987fff00000004e3ff6340000001368dfff00000004c129f5400000012b38b7f00000004a8d5cb4000000129b29b700000004941859c00000012476fa7000000048726a9c000000121a725f000000045dcb7fc0000001155001f0000000454afac4000000114cfdff00000004533ea7c000000114ca9ff00000004531d65c00000011479bdf000000043189ffc00000010c6201f000000042fde7fc00000010b235c900000004279711c0000001078447f000000041d2f5fc0000001037041f00000004092787c000000101c04370000000404910dc000000100bff97000000040261edc0000000ff2bd4700000003fc7fffc0000000fee7dc100000003f7e3dfc0000000fca717f00000003dffef7c0000000f7ef7ff00000003d25e09c0000000f3fffdf00000003cffe17c0000000f3dffff00000003cdefdfc0000000e056387000000037304adc0000000dbba7ff00000003602eb940000000d7f9a7f000000035e98c1c0000000d763647000000035bd5ffc0000000d6bfff7000000035adfffc0000000d54c9ff000000034a764e40000000d24b7ff000000033f5e8c40000000cf76c8700000003348061c0000000cc60fdf000000033091ffc0000000ca41b5f00000003216f8a40000000c77be1f000000031752e5c0000000c3f0f7f000000030fb71fc0000000c2691df00000002d6f547c0000000b40ffdf00000002d0297dc0000000accb24700000002b200f7c0000000ab9ce4700000002aa800040000000a9c37a7000000029d36f7c0000000a6f2dff000000029bbb17c0000000a5d23c7000000029570c5c0000000a54c57f000000029072a7c0000000a3edbf7000000028a777d400000009fffebf000000027febffc00000009ebe0370000000277ff89400000009dfb0df0000000276fec4400000009cfadd10000000271ffffc00000009b46dff0000000260aff7c0000000982b3e5000000025b8b9fc00000009681c7f00000002591d1fc0000000954de1f00000002546adfc000000093f02a7000000024932a7c00000008bbfffd000000022a719fc00000008a618df0000000229860c400000008a3cfa9000000021dee8840000000873ffdf000000021cfef14000000085fffff0000000213cdffc000000084f301f0000000213cb884000000084266a700000002045437c000000080e8dff00000002025febc0000000805bf3100000001fd7b59c00000007ef07ff00000001f9579fc00000007d5944100000001e7ffbf4000000079efdff00000001e4afd6400000006d3bc0100000001b4200f400000006ccf0df00000001b30907c00000006bc71ff00000001ab6c2c40000000697bfc700000001a53edfc0000000694ec9d000000019fffffc000000067fcb97000000019fb301c00000006726ff7000000019c99ffc000000066fff310000000198f0d9c000000062598070000000187e1ffc000000061f879f000000018761d1c000000061165bd000000016c2547c0000000572d55f000000015a71d9c00000005697ed70000000158d67fc000000055fd3a700000001559875c0000000555001f000000014effffc0000000517fe790000000145a03140000000515311f0000000144a597c00000004ffff0f000000013f8ffdc00000004efffdf000000013b7fffc00000004e37fff00000001368c03400000004c15fff0000000130567cc00000004c0717f000000012dff3fc00000004b4b61f000000012d03684000000049f819f0000000127e01fc000000049d1c0d0000000127428640000000491d6df000000011f862c4000000045dffff000000011550e5c00000004533ea70000000114c75940000000434f8ff000000010d3e03c0000000432a39f0000000109e6034000000042797110000000107d307c0000000404bfff00000001012ff5400000004027fff00000000ffff7fc00000003fa7a0100000000fe4fff400000003f9203500000000fdf417c00000003f3ace100000000fcabb1400000003f29c5f00000000fbe53dc00000003dffef700000000f4a127400000003d25b9f00000000f3ffdfc00000003cf6f7f00000000f217ffc0000000381969700000000de9dec4000000035fc6d700000000d7647fc0000000355201300000000d2367fc000000033f7fff00000000cdffffc0000000337e63700000000cc7717c0000000331dbf300000000c86dfdc000000031752e500000000c4b37fc000000031290f100000000b5bd53400000002d6ccf700000000b40e7c400000002cfc88100000000ad2eba400000002afea7f00000000ab1269400000002ab556700000000aad1ef400000002aa801f00000000a68fdfc00000002916b1700000000a4539fc000000028fa17f00000000a2a5e44000000027febff000000009dfb07c000000026d180700000000980257c000000025fe7210000000096942f4000000025a01c100000000954de3400000002536537000000008a3cf7c00000002254cb7000000008737ffc000000021a7c0500000000864e0740000000217e6df0000000084f301c000000021099550000000080e021c00000002025feb00000000809221c00000002013f7f00000000804c3dc00000001fffef7000000007ff9ffc00000001fdd031000000007f27ffc00000001fc8ff7000000007f21ffc00000001fbff01000000007df163400000001efff7f000000007b000f400000001e9424f000000007a4bc1400000001e7ffff0000000079fa47c00000001e3c7bd00000000702b1c400000001b33c7f000000006c061fc00000001af4dff000000006bb23dc00000001adeafd000000006b5fffc00000001ad6ffd000000006b5bdfc00000001aa151f00000000694fb7c000000019fec7f00000000672cc640000000198c1ff00000000631fffc00000001894879000000006250b1c0000000187e1e70000000061f69840000000184ce6d000000005b09ffc000000016b7aa7000000005ad99fc00000001681cf90000000059f910400000001654f6900000000595399c0000000155a3df000000005553ff400000001554fdf0000000053a0dfc000000014e8187000000005347e7c000000014c61fd0000000051f6dfc00000001454c47000000004ffd6bc000000013f9fff000000004fa90bc000000013d7c07000000004f43b84000000013bff61000000004efdffc000000013bf607000000004de2f7c000000012d285f000000004aa6f1c000000012a521700000000491f71c00000001246da70000000045dcb7c000000011550e500000000454dddc0000000114c31f0000000043bf7fc000000010ef78700000000439cd44000000010d3e0300000000432a39c000000010c531f00000000427639c000000010249e100000000404bffc000000010125df000000003ffff7c00000000fee9ff000000003faf6b400000000fe4e5f000000003dfd17c00000000f7eff7000000003dfbdfc00000000f607ff000000003d8007c00000000f4b661000000003d26ae400000000f3fffd00000000378ed7c00000000da106700000000366a8c400000000d9a5ff0000000035fdea400000000d6f57f0000000035affdc00000000d6bdff0000000035adffc00000000d5f7b100000000355204c00000000d2f7f9000000003492fdc00000000d242370000000033ffe5c00000000ce4dff0000000033187fc00000000cc600700000000317e68400000000c5d4b700000000312cdfc00000000c457ff00000000310051c00000000c3edc70000000030fb4c400000000c2cc17000000002d84fdc00000000b4522d000000002d03ff400000000b4079f000000002ca9f7c00000000ad3917000000002b1adfc00000000aaa7ff0000000029d157c00000000a3da7f0000000027fffdc000000009fde7f0000000027f1ffc000000009ebfff0000000027a1dc4000000009b371f00000000260aff400000000964747000000002546adc000000008aa87f00000000228f37c000000008951d700000000214cb940000000085315f00000000214861c0000000084f37f0000000020454340000000080e15f000000001fe5b3c000000007f5ed7000000001f957b4000000007bffdf000000001efcfdc0000000079ffff000000001e3f07c000000007084c3000000001b78e5c000000006d0837000000001b33c7c000000006c0247000000001aff134000000006bb27f000000001aa210400000000697bfd000000001a5da7c0000000067b7c90000000019bf31c00000000663c3700000000198c1fc00000000661e0100000000188a85c000000005adea90000000016b667c000000005a07ff00000000159007c000000005550010000000014de59c0000000053187d0000000014b351c000000004f44370000000013bf61c000000004e3f7f0000000013057fc000000004c14f70000000012ad59c000000004aa6f1000000001177ffc0000000045dcbd0000000011550dc00000000454e31000000001153774000000004532a700000000114c31c0000000044a9970000000010e7ffc0000000041e11100000000101d1fc000000003fffdf000000000febe7c000000003f2af7000000000fc9f1c000000003f12d9000000000f3dffc00000000370bf7000000000d9b7fc00000000366787000000000d80c7c0000000035d91f000000000d6bff40000000034bdff000000000d2ed34000000003492fd000000000d24b7c0000000034908d000000000cfdffc00000000331801000000000c63e5c0000000030fc3d000000000c2cc14000000002d84a9000000000b4a7d4000000002ad14d000000000aadd9c000000002ab479000000000aaa0040000000029d157000000000a6f2dc0000000029ba47000000000a630fc00000000298c2d000000000a553740000000027febf0000000009fdffc0000000027a4170000000009dfffc00000000277ec10000000009bc5fc0000000025b8b9000000000959c5c0000000024fc0d000000000923b840000000022ee5f0000000008a9c640000000021cfdf00000000085fedc0000000021486100000000084f37c000000001ffefd0000000007fb7fc000000001fbf1f0000000007e55fc000000001efdff00000000079bdfc000000001e427f0000000006cd9fc000000001af1c70000000006b7afc000000001ad7ff000000000697714000000001a5da70000000006925fc0000000019c80700000000066dffc00000000198c1f00000000062ebf40000000018ba9700000000062521c00000000187e1f0000000005b09fc00000000155ab50000000005568f40000000015540100000000053797c0000000014c61700000000052ae9c0000000013ffff0000000004efd840000000013987f0000000004c15fc0000000012dff30000000004a8d5c00000000127e0700000000045dcb40000000011479f0000000004314c4000000000ffffd0000000003ffdfc000000000ff6f70000000003faaa4000000000fcabd0000000003df9fc000000000dbba700000000036697c000000000d7a7f00000000035d934000000000d764700000000035af7c000000000d236700000000033fe5c000000000c5d7f00000000031759c000000000c4b37000000000312c04000000000c3f0d0000000002aa9fc000000000a6f2d0000000002912140000000009bc5f000000000260a7c00000000093f0100000000022ee5c0000000008aa870000000002299fc00000000080e8d0000000002026540000000007ffff0000000001ffef40000000007f74d0000000001fd5540000000007e55f0000000001e7ffc00000000079edf0000000001b85fc0000000006de370000000001aff740000000006bb2700000000018ba9400000000062581000000000187e1c0000000005b5bb00000000016b664000000000556ed00000000014de5c00000000051f7f0000000001368dc0000000004926700000000011479c00000000042ff7000000000109e7c00000000040747000000000101c440000000004027f0000000000fff7c0000000003fba70000000000febe40000000003f1750000000000f7ffc0000000003cf7f0000000000da11c000000000366790000000000d6b7c000000000337ff0000000000c5d7c0000000002d6f70000000000ac8040000000002b1ad0000000000a741c00000000028fb700000000009c6dc00000000021cfd0000000000863140000000002049700000000007fffc0000000001fedf00000000007f21c0000000001efdf00000000006cdfc0000000001aec900000000006925c00000000018c7f00000000005b4a400000000014d3700000000005319400000000013fff00000000004e61c00000000013027000000000045dfc00000000010e7f00000000004279c0000000000fee900000000003dffc0000000000f7e700000000003d81c0000000000dbc70000000000366940000000000d99f000000000035e9c0000000000d6bd0000000000339340000000000cc6100000000003175c0000000000c457000000000027f7c00000000009fc7000000000027afc00000000009c7f000000000026f140000000000982f000000000021dfc000000000085ff00000000002071c00000000007e5500000000001e7fc00000000006e1700000000001ad7c000000000067270000000000198c4000000000051f7000000000013ffc00000000004e3700000000000fff400000000003f9100000000000f3dc00000000003cdf00000000000f2140000000000366d00000000000cdfc000000000029a7000000000009dfc00000000002605000000000007ffc00000000001ec1000000000006b5c00000000001a890000000000055fc000000000013ff000000000004e7c000000000010e7000000000003394000000000009fd0000000000027ac000000000009c700000000000217c0000000000079f0000000000019fc0000000000045d0000000000010fc000000000003df000000000000dcc000000000003370000000000009dc0000000000026b000000000000874000000000001e70000000000004e40000000000010f0000000000002740000000000007f

private def chargePackedCutAt (i : Nat) : Nat :=
  (chargePackedCuts >>> (i*58)) % 2^58

/- One depth-first row contains its cut code, its cost precision, and one
   unsigned amount per sorted factor. The initial bit of each row is the
   cursor returned by the preceding decoded row. -/
private def chargeTapeBits (pos width : Nat) : Nat :=
  let page := pos >>> 12
  let shift := pos % 4096
  let remaining := 4096 - shift
  let low := chargeTapeBlock page >>> shift
  if width ≤ remaining then low % 2^width else
    low + (((chargeTapeBlock (page+1)) % 2^(width-remaining)) <<< remaining)

private structure CompactChargeRow where
  z : Nat
  H : Nat
  e : Nat
  budgetNum : Nat
  budgetDen : Nat
  precision : Nat
  amounts : List Nat
  nextOffset : Nat

private def chargeExponent (z : Nat) : Nat :=
  if z ≤ 127 then 7 else if z ≤ 8191 then 13 else
  if z ≤ 131071 then 17 else if z ≤ 524287 then 19 else
  if z ≤ 2147483647 then 31 else 61

private def decodeChargeRow (pos b D : Nat) (factors : List Nat) : CompactChargeRow :=
  let twoK := 6 * factors.prod
  let marginDen := twoK * 2^100
  let marginNum := (twoK-D) * 2^100 - twoK
  let H := max 8192 (max (b+1) ((64*factors.length*marginDen + marginNum-1) / marginNum))
  let code := chargeTapeBits pos 11
  let z := if code = 0 then b+1 else if code = 1 then H else chargePackedCutAt (code-2)
  let e := chargeExponent z
  let first := max 2097153 (min H (6*z-1))
  let second := 3*(2^e-2)
  let budgetNum := marginNum*first*second - marginDen*(second+8*first)
  let budgetDen := marginDen*first*second
  let precision := chargeTapeBits (pos+11) 5
  let amounts := (List.range factors.length).map fun i => chargeTapeBits (pos+16+i*precision) precision
  ⟨z, H, e, budgetNum, budgetDen, precision, amounts, pos+16+factors.length*precision⟩

private def CompactChargeRow.units (r : CompactChargeRow) (factors : List Nat) (f : Nat) : Nat :=
  (r.amounts[factors.idxOf f]?).getD 0

private def CompactChargeRow.denominator (r : CompactChargeRow) : Nat :=
  r.budgetDen * 2^r.precision

private def chargePackedOffsets : Nat := 0x300088830a080940a003800014409000459a04000070e14183000408100100852234827021c48600402031400200021c7840c103800600004005c201605c087100420c04644054600004020c7080200405020808c125d2212a5840d0c14201000850a10040806600502080003f1c08300026848a1e1c780003c0031c01c9204a540502201000404488026029b010c1010a0148328980000d44202002060a78045870e1c6851000f00246402c022d6080010202001c1042014010041110e00080000800609020001a0e04002000810d2c0400106657804a64f8500000011094001284c4030c0c1890830083045000606041020a000000002f0e2e041050624b80220429300048800c180820220907082800608200000c0060f12000062c0100014341820a04057181838c0814203000c819084010a124402e1438080322838d0e00101521c204022400b060458002241100208692201501e020050c00005171214490042ca80040010300780830a101521a08a01066c08e4a508841004283061cb830c102891400800062c4020024889080c90806003800418c0d10343000009180240c0ad0a1c01006183091c34404062030f3200380125830904ecd82000801c5e005801e70386043c800341410104084030030002046800a0a143020c04204220008700044000a1c0040014181000cd020e003020a1808a02400120298081080c7120555106007c2883220207103828e28306175cc06990004583003831d022010344006ac020008004006ba22280000600182363438100000be0200107261c583002028314e8183461000100000960404208081c800008040014000003c08407007408d00500803e141861a004060e04099300091412000000405b800604002051000e0050a82001878e000c70b08004000024184260001d02005a14e002000401080305838012007000000485000cc0100b80043005780140c203220000100093816c08800024418100040027004a8208206883a2001f1405c03005d40102081031e040250e004b502780020c883822000900e4040820218300167c001041028220057846804082001258200056810c007851615d001628103020840e042c38f14010070200301000058404044251c043010a04a1808080800a08319020408c381012e024830434080000624f12001c0080604689220e085180001d025c00a004c90002343060210a23023c0ab1a2010c061028404181021818581181c88529449810048020001dc00021808310207820200185000019608843000211702440433d2c004860c00001000c09600bc2800004d00040000006011800a0010600402050ea448b0cb8200083cf8602fc406046890b00093a5020c0010204503000801204500c504040890278009162c71f00980061e2cf01060c300060c11100f5f0040099843400380
private def chargePackedSlots : Nat := 0x711a0000004500f2d42281c02e5b80739b9e40243c0060520002a00003801800008000b505c00005600019837000060451e72f800004807052028948000000c40001902e0001602e296050e70573d44ec57800196000070271e200007008234000050190001688281d2880900538b0500180001a0a401804a8e000000610090bc1e4149c80367000001a02e0003024e0000002790b880a958c800058000000002a61b0000002303a40020d000d1000000000088030060151d00a0191100008e00001e0000300d04e000000000000005300c5c408c950b3000e550f03d1160202b82e0102548401704c3804f14600c0240689500000006008080038000170200001e80b012de0070070160700a08457402c0480c244020b404b1460500700b02a954002962140020680a00c4045eac4012000048000380c01017f0002440583b018000268df0003640000004817dfc80e00f109cf85d03c0003f80904c00011039000c5c190000785053c00000002025000022635009c90b60380f815012000048002a6061c601f01a0000d0070000b8000170000fc0b2540000685809909a0000000c00020c0000a0001202cbca00e01c0684126a4e80382200e000000ab05c00003800000001ef0650120cdda012000000000aa0000481285b00002c158090001513600e9cc06400006042025ab8002a6001d900e8d8654004e8028001aa0000008080583d06603c00000001374000650102b80d83a00008807828000134000840000382d8650140443c83353e0185500d026114000000821680000700c1142183501205c0001a06801c788090141380000000008cbf000010019938163280240000f000f9c0000f28260075ba007e0a81da800300380e43001a7a00680704331c0007704c000072bb00002012811000020080000000f00500700c495aa85001ed780b80000000003800000018000000460000301d8fc0a0000001de52c0000601216c3f81f00006c1807405c000000d70009680a00611e0000b0000000000480c3340255582800000014813080038f6aa201e0880006e0120840000608a000128000012484800001273c0000700002000000100000000210000300000016002c0000000e0ac048000240ae6b0630000c00000a000de5d78130000266600804e000000000000000601401007c004940180000000009c0500580001a0000000009e000000008de02c118070c0180030b2024000c181b01206c3600a5984b40020a00015c0000001e00005b211aa0949701150d1fc03821118000000000000007a8317f05dc0984426a0340713f2661e400179600b800000e0120201121200eeb00d800036048000c60420380901007497e4300b5280900000c01112070a0907c038d685f304064031ec0100641a80a01806403ca902a1640001100cf8c0480046001c072089453f01b42604aaf80e0083a423c7500f5c2a5c0000f43e0bc51024014000da80d812000048002920181080605c10c004fe0000009e808000d0c1b00000e7c800000000000410120e20000680000010c000000000000e2bc12868e238b100c0014c82f044048118005be0002a00b018000000000000000b00a0a11b41207b0000280600000c128000060168965f8283d20800019a024000000003902c8c88007d2024000080000bc4e0000224d4130009580b5490dc054000030383330a80000d030000003410ba4982100a0140380001489400018824000a2c0322d0000000000000017c000000006cc000000003ac0605d2c20a4198000000640000607a04403800000001878190000701b80000006c000060000383d00077614c0a8000700a94100002c019518002b20007d00024247c6f3fd0601dc070230321d4c000b0ecb6c320002220000001f000000250110005740880001202003800000024000000000002600b40c000040310125acb701606d048002ec028f640e3dc000adc6582a066298813013c80000b87f000030a1c5d012440040441da0340f03d6520fc003090000000b0191760001a8000300000000068c274048d665c0020980894c000000000610be3c80071a0000480000016c0d01301a610ca01a00113c0380000c00000058040060000480013500000a0000240b14a000028268111d000000000024030eb800000000af806012604dd00c0002b58e80011ec60c68700120001d10f0000640647008200061808246f100702d136a740709d000000000006b4030030130140007580a0108f40b80000035c000130000000001a12e00000039001155880009a02440582c016ea8e28000ac0381301c000000000000420000000a0000880902b00e0000600000c1048783a04a42c760070600740a18c01a000000000000a06b1c90180600537700caf4043ec4540741d0074a0088008140120900f800014a78003020120c47881d00038cf108612831c0701445a22a7b0088140200801a00c0703991302b0d4170353df060d88310227905081f0df0b00381003a0000300001718e2585c1a401c0783d0002c40303a0720000a81902405c0001b31001a324500480380980c00e1005a80d05604c1cccf8a80202e837012008038e20180281200d0360380b22e01e0180383e04c094090880fa00010807000000b780048a094000000000880c05d236000004410360000000714e038002372e20002b8116960480681a0161300332c0160180000000c2040a80000000000000108000078000ee1dc0000027e0380c1e002201c308129bc01c0000002c0000a0005ba01c1f81b0000200009b00003c000090e8d2a6b9e800010c0a93e7c26480400000e0000000b0005d00004c86603800018000000000710520980000002e0b27a80600e0000882a3b00000002b0120000480a01a000060005e00295482801300013a9806005c00000780a540004391c0555885a06b10c3980a1a0061cb808000034050000600e0ab00813c0f40a85d662091ea00000e034aa00a0561940c00679a000003800000006f8190200000500003e0203e80e050b1c7d81900009199ce000001e4612311a0180f807036000208000280000002f33e0240500095607c000070540486a8330e42285181c0b40184ec66030024db0640000001f00e0160580003f00003c088260fea143f0000000180709813a0002080000002400000000154000005960000025e01c024040060000000000011c4b88d800000000118000300d00000026e9340000000015c00000000028720000132c00000000c018058000190f9d48000b52a80780e03c0000387200000027819024000008000000000000c50f0f00303b01a018f70150160649900c0353000780001e0a80a38704a000068087e61b52901001c0ac00243672d08004890007ec004840000940d009024dbc0000a0120003f1f300c79c7314f0010182e00807255c110000c20000000f0220680000037202404800000108000000006617cbda0ec0441e8060000385b9f401a00000019000000002792f6298038000149380000000c020068000500001b8069640d000000466048060134380a4000311460000000001411caac75010198030200940280881403a01a6280900e01805a4f01c0004332b1a80440a80b1287c40ccc134400004bd02740316911a000144000652bc01808814160001928900885280e89a0000241ca6596e018000000000acbc0000280000b000970c6db480e36e1682d8190d8b883c800026350228069d2578111fe1b05340900001e048000120100000026c00063c53ab9000d61670840b0000060060404280680701c0213419c0000500000000c0b93180000e000000420b40800405f000000003f40000400701105a0000000013c0000000000070c000000000382b82546800000046034030004c300c7f400000a062ec0004e01209c000000460000909e0000000006f808218048076a2060538000000781080e01e0480c04a33615c0005600e85004000015044ac84204a4a80c4a401800004026312118000512e407c030000060541001e00031c2003800006084348024098001de174025c300000000018b36014b41df9a948202c00000000614000000000d4000000da000133832120000393900001c2a00000e000118000000000780804801c000330100c80300f0463b56782800c0684007a01a0443b0630803d00d000022184f58672893b81000001001c0419701e0300f006182060060a60a203004808000020030109b040000000030000000180600ac9b38216a000060003cc0580b1c401e5c40a8e400c0800037c46202022827016dec0049858a0004880700001c288005fa0008b90c0100f0130000000000042100061c0000c0000200000000c04da780c80a0280a0000007440003b0000000002d21c0d005363000214061d602033003a6e028000db0000000001b9700c40005918b0011a4000000000000b90302ed4005a6f000078001180000004f1bf0002580e84d11e0c8058b60360400000001204c0024c0140480000d0ce13800047000030000120013b0000068f4bf062a1a00001c0000066e01c0c80005eee027b210000000030b2ae0020f8310001c80e00022a000e601a000000e68170120d40b010000000808a707c02405012000022040004ba0001a80000e000051c703e0e404800016079b28130000b07e13501400078000000f3c0022b01c0000035c00089e1b9120004400020f15a0000a8850220000400020e07c0501400002c03c80012000000000000024980005a000078000100c851b754a46b8000060006343f0003be150000158a21540c00e0720686e02e018118000004fe0016c00000002265028028002858081d608e41000000000000300320281100600e0ccc4986000e708b00000016c0c00b54a0201f00b0307540325703a0180002e51e0000a8160100002a00000e044070000220026c80020c064081150000000920e4e23357a061000045f900002804c03b10000000ef03c0003b173806000098000300000002180f8ee042750bc000000000000000240000602c0001f8009d6000090147960011a80700004c000001f2d000006f0d05d40e00b0000027800000005c0780d06c1001280001600004000022ffc030b902e01c0500001ed15b950601032c3202401210c0380d0e203021006566024043d70132780500002002df5098012854001e303e0a0033b101c1ca7a0070da0015700b0b21dc0009606e0180a00002003c1483902c000000110420201e88403a280290000129e00002b4c200004000000078110000000381045279c0001501b34c0011f0650200300c0070244640b86d0185e8e79cb040960000a907604c148095140e0032b502287c11800074bdc4880801003803806872000310002687740000f0000000d064470505790071120200000083c0c8118000000000000001007803878000020003f40980180880c00ec7c000980000003108010806c000080000000d8000180b40000f0000405c80c042021d180001a0000000000007c708540140000384b000020128610000001c8f30ac01c0581b0a00240302200019c000190000000003700e751a28000000017200a05c4f03800814e000000000000440595d00e059e88b20f2afc318004f659004057000570000000000a80595009408c048573d60000000000002054000000650003a4018000000000000a8068008d0028a600d0001dc68000000dcc0003a0000401200945e01c000006180000000005c0200b0f108405c078d9012074000000520000b80031802000000432001cc871548020000130000ec138fd1640016102203ef7c0007502600000006018000090000152ec000080000304905d59208c000000006480711531c0746a82275a030032ac02a02004b760120340c0000144d19302c1060a0340cf0008000001f364038f80066340021c00a0102ec220888ec0240038e0500201080a00101c2a0af7200580a01131a0c11910b7a4ce005b0f08c0580584200c394230241473fc1b00089c0000000c060000000000002486f8489f2f540036d05801c09000000000003060011340000685c000000245021340e8000940000021713f1c40000802800007a9a6392445980000e13010028000000089000000c0000060649cc0c00800028405b8f0000001084c0607294e1884cc36411007000035840c8022b38048520360017700100c02c9902b0140000000b02c00010a88056020030000180280000f03400042009032c88330000560002000f000000000080000900b8008c4194000200000000016102208c2402c0300f4000c3730d24090270ea0000001700c62c101c019c000000330000240b0397901b0068290321e40b00b0120740e8907140241a82951a045f200a372070050160180c4091580126c92f00802e00048824836a400000d00c0f182a7d00e0480500004a0b023027968000638000a0058872a7302024000224c8378050000464900045700eb00003fb012000088080c60b4000000100000c03c090018000650300540505e024c7c098270140300682c7660300800003a04c00141000018038080190a40701504a2290780d00008c030000d402c0b849094140580140000e40000700e018033c612a3601637002a1cc0001800e040000900cf1a8244d3426001040147120a00c02a002378002ea0940000000800e024032e30180580781122ae5004007024060040310c91315081300d2be6101100ccede08000b60ac051bb00e019eb058064024170b001a14462017118fd9b62fe030ab0000000008cc32c1d4a669a2e03802a078148080000016401848c000570220003240003002202c0000003a244048089061da2f00d0ae0000800000c0e8c503501804c03272846028154174e8018068750690680904e8a6ee8003a79da1ec004b10000240800602006c098d30260180c000000018049f60747700000b49200071af8066648278331473444380a2900840c02a01401c0000004406015800052000aa22900056c002a80000d411000378000004670000a40580a00000000000664000000330000000000791e05c0000068e55404007020af00580000000000008080000000000000280003b0000002b0001b60001d8006ce0000c08500c3b4068000001100041c00028800000000000048340001c0030070000300000801d3dd2a29a0700000c0096460000380002a3bc978510ae0023e0009e2fc19a04f01c00008006020b68000071ea0000381032c09039b840000384cc8a1029a4e98000280001700c05c0e10299c000000000790321600001901802df88090440280902d000000a38340120cc0000003e000000001b20001080000e6a0a284d0013f41e800012030100000180300539e5d60240380a01a14a5e075000068240300008840c0130000e81a92700009c9d00655e030050000000d8004dc0005c800189000000000002d203000031000ed8c000003c1522d87b01000006033000028100003ca1c80c00f9420180680004e0000003e0c69e400007000078040a70a239e483ee1460e0d3d0701e1c2848002281f9ae8158b0000000380000f800000014000048001fc00012800024b64050235de0740017602214c068660000000001e1ea0000e0000100000400d000068000151847e00a80900f1640b0191841400b0000280940380704c54457ba202e000001630100000800f0140a01e8080240000480001a0000034d00091c1501d0002f00e8780007f0728be1520200583100e0000002f000374031fa0000017f80002002c000160163b4000004f43dc09500990d840f86d03c1980010686286c098280000159f0000003000a81d6140185b2d700004068a070540340c80001200000011028704be82b02d2d8000080004200000012c02c4c8320004f8000000000a80313b7cc01a5286b0140900680e020244001f90000000c80e0013540000027c00c0049d070028988110600000048513804ce100b95c0000000d4080301000e7ca000000001360001c80600000004a44072000000000012806fa220780000400900002c040000000540580f00e0380000700c1b0030000340202a00f0100000a00008e0a41991e12e05c1417f0000000897d4b24850182502208c00000000078058241490d8038003206a80500703209805314270028109af05a0981d81705400069b590480400c14c01d0a03e80c06ada1e981e026f60040080a40183c0090f01d01e37f0400540f8350000405b0290e41101003702008c3500c01601c24bdb05202c162b019a92e668080745100301a0160300c036018024078260868a11200d02c14c091950660d80781815e0022b2160b604a6d80602a020003f705e030000000000ec0037a4649a8079e359403c208072fe040078001360000e80002414c130900000000600c0180619c81d000165bf02c01002493818000001f10e81ec000471e10000001f000028000038d501a0bc0001800c0001e000010000310680000240582e8040000e80006802400000022000000000001dc140080183fc170665d2031f5817000168000240140000039a0000000002d00010c4900013c02800000084000270070012348a8090000000c82600003c444ef5ca0000c0000100001380c08e0001600000002c003930005480300003400183c8128c134154190320a41586591705000ad384402403009032ad88700e000344b200009a018060130640001a32401e02c050210ee05c0001004a0a50581b7da0386e0810180da56cba044c0c0881e01a4e80b0370001fc030360004f80038102e00000000016000000000000000000001405c00000000000000000011c80001c100000003fc04200000010000ab8a73c90785c8030007b00641a8060ba02400065084000060100000000010c000024004fa0000002ccc90000a82a80051800000000024048e817c0f4000000000000b80400b0000296080e0205f8050007990d0000000280000000e02c0000002f0143f406800000000218d641e01c040630000001f000000178b00000aa068000000100000b9a0030a0c078086cc0242203a0140500e3a5000df4000060180001780d0141c01580089286022a3a02c03003cf30a85a4278097fc02a0080d00c000128310280440007a02201cda1f50240bc058110320200007a00c98a8200084e0480001574c01c10ba806e078150128e60b8500ba02ed39b8800888250030a70f82000e0910b01042401d052094000000300580000021a1840d009016040460091a64dc0a4da020034ecc3a6a60f0b780047208404006314000088005f401c3d0670004c11180700001c1982302602e6903801402449000030000038ff0008fc9400b02a028769d092e0182f807012000000530220000400900035027000000001980090f80002180d000024030000100000000b06e830000000000019e0000002940030e05c000df00000c0282080a0000022280a00024c1a83d0000000984b0000000900900002400023000038b08fe0440281483d01a1e41000001614c0b9bd0280ec0000001a1280000001e05c0000900001c0fa667ded480580603653c038092a20000005f0000000004a000001d0a5104c0005680a000068392f30000000927f946020038a10000e21e98c00002c1c80077c02c6e000036150000080006180e80000f2e41e86515408c1f80006800000006000030000e409602c0050100000021800024028118000b65881880004202c0680c0f00000000f93214c0600000012c0804a00012c11000000000d781a0241600a80000005c478000000983d2750120180000001002426b046c4018048000a408421809022000b48000e00005f82306a00000183010000088313bd3380d8000130ec1c01800009c1e80000001c9a81c04cf0c0d045000a800000005a00000008098000168000320000000e13c9b54a8001f600000000000000000000000000795605400004a690280600000002c1d8030410a005d6ac60038088e480f0120457a8646dc03426adc0421a0001c900c25a3c06a000064d200792a5080f80900000095806020344000190000349044604403c000000000000484884a0cc0300a00e0f00d80a6400280408915c02c1b80701e05415000010d902786d00e8d80481e000048000000261000c80602a0c01f00d5cc0681e8133ee214060bd05e00004b7400003016b6b0cc000030060000200000004a0000010418f3900c00700099c0500606e0500000e31407c0b04e93e2120b00900e0252402e0010901b8290000440b83a000028000018ca0800600201a0000400b02c0000001f018a24000070000000001104806c654200100000042d00c0002200f0be00064889026d58070000320d4470ee02ecf40300a0003e40017100022cbf35b45c0003000701808c06800806001668002b4028030000160002b00f05600043ad109eec00c13500c01c81017000074060080000880000a046070764cb01ec4cf8d0804846c09807010ba00007606a0000009910a0dc132a60001f80401e044b0c32b920142463701802c0000300a3502d00481f05613d4088c8160303280b246bb84e02b54004997b9d062054000000e4064002b417609006bbd0720d81200892c0302f80202603006b120010ac0004d1210540e0150ea0005183503e0380000c3fe02800000910000000354e00840001f00000055cfb3420000a0bb000058010290de0000380000059860800034068068340200380396502e000000003560240000e936001b000a000020000b00640000021100c8405105b000000521ac00138427800000aa80000b020064260000000000000f0b402c0805327c76c0a800000e2004000048c440000990e078001ad0841901b8d7054b7835a2c0b05c8051d50144c0078000e6aea5400009603c0400a722020040a40200000c02c15a1240600e2d939c003ae01087659bb53601bc0e80001c0000001d000ce807b2d13611d9f80776f16800008000000f4119258054002400301817e04c00010c0308509802c42063000000140114d40e40496d0000340601c0020225f00002a0180380a0180002881700201806000000040000000006741f05a06c8ec000483700a80300e04e060000002809dc06b5f01000000000000000430a1014b44000ac4d604c130f801605400000000000051d71000017d8000d8000000000000441100602a0413040f47806804800016019b50000000240f8248be0ec06a93014000048ce10e0001f8000001dd940440000000000b000a6c0b8000b800021800000000048089c615c2582f0000009b8080260540000e000000060000000181e80001ebb41400c01e058148000260013f056070000d28100122880a8fd0000180901f1160000687700000000006466001c296a000029cb00f0005cc4800608c0bc0084a05e02037006102a44000008fab5820b4c000064f893b5ec1301780808a05a850604b8958000190003692dab2026019f01900120201a06c038030bb0710aa0000d800000000000000180000000b00e058000c40280000b00000e2b5dc83700002800000000000000002553e0ba86601406cdd83308421c260000000000b808080bc4050000000440000600805c0480f02606c2a0000001b00000804a4380382a02e0203291d9880600b00017001c0001b00002272a20014ab58b50500e0c0000190121140380003a07c0e8003b41dd3e03e012fe9630060c20000001405e000058000000000480d0820488c0040560180283e031040870af0033180c00b03c0a40381106ceac0300e0003000300d00000000000000e34160110c80000e0bc0f60402c43f00029c000080000280a00707e0023099e00000219007060029420000d81f82513b01200011bf5000c340049a00c1b24e0373220000007500000057bdd01402400028000024033e8000160bb00e000000cbc7b63c06c7c04e0000000000001e27e8108502803e0601006d388000280007180004f0800000400303417c0c4df1ce07d210070665340400d04a03c003150140000001e02459c000c197a000031b00000183808101c031e381202627464094000032070370000000346b0040000305220264c0a81e4940000b0f201621d37079012168050151ac2ec0a000040024ef22669e0000383694e154560010d203c0b04600e38068a03020cd44706100ef085003d000f14030e5000019de03800ea742b80f02201d5c06505a0001500801a0203f32a0f40a93b0180000000a8003f63d450881
private def chargePackedFactors : Nat := 0xa8203dd640fff35892ee71c303f915ff16d108664d1066ec50dc5c3d0c76f8d0b5f9510ad11db08bf58b07f3a65074b58905fd03b05415ad052a56f042942d0374b8d031338502e938502ba6f30270cfd024b58d023fe6d023babf02344a50222a4901eef9301e33df01ca7bf01c9f7901b344f01afd2b01a6c0901a2d5101565c5014d35501482e3014594f01295b900f47b900f2cff00f15af00f021b00ee15900e9f5100e8de700dc8bf00dc73b00d154b00c8c7500c6a0900c505700c48c500bee8f00b940500b822300b2fab00adb7300ad4f700a7fd700a6019009ea55009982d009397100937610093055008f221008ef4f008cdef008cdaf008a2b100888610085d9300858910084b95007ff0f007f48f007d939007c7e100752cf00708d3006e093006c5db00692c50063e950063751006247f005db45005bfd9005adb5005a3fb005994500594df00574bb005623300554810054e530053d8900535f30051e63004fa03004d7a9004bf9d004b781004b64d004a16d0049ccf00491410048539004674100461f3004581d0043b5300435b9004247b00420d90041549003ea95003dcb5003d651003b2b5003972b00395ed0038f7d0038d490036c350035a3b00350f900348650033d450033cd70033c010033acf003360500334b50031edf0031d6f003182f00301c7002f8a3002f35d002ea71002e37f002e285002dabb002d9fd002ca13002c94b002beef002b90f002aec3002a575002a23f0029b4b002941f0028fcf0028aa100289cd002888f00280930027a6d0026fd500260d70025c910025a870024de10024d690024709002421d00242090023cd7002382b0023719002358b0022a89002261b0021d010020fcf0020437001ffcf001f471001f271001e61f001ca03001c9ab001c805001c69d001c051001bceb001b70d001b3b3001aef1001ae67001abe1001a5690019ba30019b790019ad500195e90018f730018941001880900185d1001833d001831100179f5001773b00175eb00173ff00173d5001714f0016e070016a770015fa10015f3d0015daf0015c190015aab0015a9100150e300150b9001503d001497b00146510014477001428b0013e8b0013cc90013c390013c0d0013a8f001381d001316f00130270012e2f0012e050012cd90012983001297d001285d00124870011f330011c7700112eb0010f070010ec10010dd10010c5b001095b00106010010489000ff9d000fd85000fd31000fcb5000f5db000f30b000f305000f281000ee0f000e801000e447000e43b000e357000e2f3000e287000dfc3000de19000db25000da0f000da0b000d96f000d855000d67b000d565000d559000d4dd000d355000d235000d021000cf3b000cd93000cb99000ca9f000c9df000c5d7000c499000c487000c3ef000c37f000c347000c18b000beb5000bd71000bc83000bbf9000b91d000b6e1000b69b000b647000b633000b5d5000b3f9000b387000b2bd000b1b9000add1000acf7000acab000aabf000aa8d000a913000a87d000a855000a82b000a7d7000a72d000a693000a691000a535000a52b000a529000a421000a1b7000a0990009f3b0009efb0009cf10009c670009af30009a1b00098050009557000944f00093c700093a700092ad000927d00091330008f150008ee70008e250008e010008df50008dd30008ce90008c6f0008c1d0008a5b00089090008843000881f000872f0008699000862f000843b00083ed00083d5000834100082fd00082c7000821500081af00081a700080ab000803f0007fcf0007f130007efb0007edf0007eb90007e9b0007d1d0007bf10007b9b0007a2300079a3000792500078bf000786d000782b00076df000760f00075bb0007591000746b0007439000742d00073e5000738500072190007195000715d0007121000711500070ff00070cf000700f0006fe30006fd30006fbf0006fa30006db10006d390006c910006c650006be10006b9f0006b11000680300067e50006781000671f00065ff000655300064c7000637700063050006221000620900061ff000610900060f500060df00060bf00060730005f570005f330005f110005e570005e450005dd70005d950005d670005d470005d3d0005d130005d0b0005ced0005cd10005c470005c090005beb0005a0d00059ff0005873000570500056f300056890005633000561500055b10005597000556300054c5000541100053b9000539f00051d300051a700051a1000517100051070005045000501d0004f850004f6d0004ecd0004e950004e4f0004dd70004db10004d290004c930004c730004c150004b770004a5d0004a41000493d000491f0004897000474b0004645000463900045ef000454900044fb00044db00043f900043cf00043bd00043af00042850004207000413f00041150004091000403f0003f910003f5f0003f3b0003ebf0003e570003e0f0003dcf0003d910003d6f0003d430003d190003c530003c010003bd10003b9f0003b590003b390003b2d0003b210003aa90003a870003a4b0003a1500039e5000394d000393d000392f00038ff00038b70003899000385f0003853000383500037f700037df000375d000374500036d100036cd00036af000368b000366b0003635000363100035bd000357b000351d000346900034630003437000341300033eb00033b900033ad0003379000335b00032b300032770003209000319f0003191000317f000314300030df00030d100030bf000305b0002fe70002fcf0002f830002f4b0002f450002ecd0002ec10002e930002e3f0002e2d0002e190002e030002dd30002da90002d710002cad0002c810002c570002bbd0002b990002b6f0002b6d0002b3f0002abb0002a9d0002a1300029d700029a700029650002923000290500028f700028db00028c100028bd000289f000285d000285b000283d0002831000281b00028130002807000280300027ef00027c100027af00027a70002773000275500026cb000268f000263f000260500025f900025f700025e100025d900025b10002597000254f000253100025190002513000250700024df00024dd0002485000246b000245f0002441000243d0002419000240b000240500023d500023c900023b1000238f000236b00023510002335000232f00022ed00022db00022a3000229d0002263000224b0002231000222b000221b00021f500021f100021c100021970002185000215b000214f000213500020ef000205f00020330002029000201d0001fb50001faf0001fa50001f9d0001f910001f7b0001f490001f0f0001eef0001ee30001edd0001ec70001e890001e710001e490001e170001e130001ddb0001dc50001db70001d9f0001d690001cf90001cb70001ca30001c810001c550001c4f0001c270001bd70001bc50001ba70001b9d0001b730001b6b0001b470001b2f0001b230001afb0001aad0001aa70001a890001a7d0001a6b0001a690001a510001a0500019fd00019ed00019cf00019b500019ab00019a30001981000191b000191500018d900018c1000188f000187f000187d0001877000187100018670001855000184d0001843000183500017f300017e100017cb00017bf000179b0001777000175d00017330001727000170f00016f700016ed00016db00016cf00016bd00016a900016930001675000166f0001645000163900016190001613000160f00015c500015c10001597000157d000156b00015670001565000153d0001525000150b00014e300014cb00014bd00014b700014b100014a1000149f00014990001471000144d000144500013ff00013f300013eb00013af000139f000138100013570001319000130d000130700012fd00012df00012d100012cd00012bf00012b500012b3000128f000127d000125f0001253000121f000121d000120d00011ef00011c300011a700011a500011a1000119b00011830001181000116f000116900011470001145000112d0001127000110b000110500010f300010f100010c900010af00010a500010930001091000107b00010730001069000103f0001039000102b000101f0000ffd0000ffb0000fef0000fd90000fd30000fbb0000fb50000fad0000fa70000fa30000fa10000f950000f7f0000f6b0000f5b0000f430000f290000f0b0000ef90000ed50000ed10000ec30000eb70000eb10000e9b0000e950000e8f0000e710000e6b0000e570000e4b0000e3b0000e270000e210000e1d0000e170000e090000dfd0000ddb0000dd30000dc70000db70000d8d0000d870000d790000d690000d3f0000d3d0000d2b0000d210000d1f0000d0f0000d030000cf10000ce50000ce30000cc70000cbb0000cb90000cb50000cb30000c9d0000c910000c770000c730000c6d0000c5f0000c410000c250000c110000c070000bf50000be90000bdd0000bb70000b990000b930000b890000b6f0000b5d0000b510000b230000b1b0000b110000b030000af30000af10000aed0000ae70000ad90000acf0000ac10000abd0000aab0000aa90000a9f0000a970000a930000a810000a7b0000a670000a630000a570000a490000a3d0000a390000a310000a210000a1f0000a1300009fd00009f500009ef00009eb00009d900009c700009ad00009a900009a3000099b000098900009850000977000096b0000955000094f000094d000094900009430000935000092f000092b0000923000091d0000907000090500008f900008f500008ef00008e900008e100008dd00008db00008cb00008bf00008ad000089f00008830000871000085f000085d0000859000085300008510000841000083f00008330000827000082300008210000815000080f000080500007f700007ed00007e100007d300007cf00007cd00007c900007c300007bb00007b5000079f000079d000078d000078b00007790000773000076d0000761000075700007550000751000074f00007370000727000071f000070900006fd00006fb00006f700006f100006df00006d900006cd00006c500006bb00006b900006ad00006a300006a1000069d000068300006790000665000065b00006550000653000064d000064900006470000641000063d000062f000062b0000623000061f00006170000611000060d000060700005fb00005f300005e700005db00005d500005d100005cb00005c900005bf00005b300005ad00005ab00005a7000059f00005950000593000058f000058100005770000565000055d00005570000551000052f00005290000527000051b000051700005150000511000050b0000509000050300004ff00004eb00004e100004cf00004c700004c100004bd00004b100004a3000049d0000493000048b0000481000047f00004690000463000045d0000455000044f000044900004450000443000043f000042d00004270000425000041b0000419000040f0000409000040700003fb00003f500003f100003e500003df00003d700003d100003cb00003c700003b900003b300003ad00003a900003a10000397000038f000038b000037700003730000371000036d000035f000035b000035900003550000347000033d000033b00003370000335000032b0000329000031d00003130000305000030100002f900002f500002ef00002e700002e300002dd00002d700002cf00002c500002bd00002b300002ab00002a500002a100002950000293000028d0000287000028300002810000277000026b00002690000265000025f000025900002570000251000024b0000241000023b00002390000233000022d0000223000021d000020b000020900001fd00001f700001f300001eb00001e700001df00001d300001cf00001cd00001c900001c100001bb00001b700001b100001af00001a500001a300001990000191000018d0000185000017f000017b0000175000016f00001670000161000015d000015b0000151000014b000013d0000139000013700001330000125000011b00001190000115000010f000010d0000107000010100000fb00000f100000ef00000e900000e500000e300000df00000d300000c700000c500000c100000bf00000b500000b300000ad00000a700000a3000009d00000970000095000008b00000890000083000007f0000071000006d000006b00000670000065000006100000590000053000004f000004900000470000043000003d000003b0000035000002f000002b00000290000025000000d000000b0000007000000500000030000000

private def compositeDivisor (q : Nat) : Nat :=
  let g := Nat.gcd q 200560490130
  if 1 < g && g < q then g else
    let bucket := (q + (q >>> 17)) % 1181
    let offset := (chargePackedOffsets >>> (bucket*7)) % 128
    let slot := (q + (q >>> 11) + (q >>> 37) + offset) % 6373
    let factorIndex := (chargePackedSlots >>> (slot*11)) % 2048
    (chargePackedFactors >>> (factorIndex*28)) % 2^28

private def excludedComposite (q : Nat) : Bool :=
  let d := compositeDivisor q
  decide (1 < d ∧ d < q ∧ q % d = 0)

private theorem excludedComposite_sound {q : Nat} (h : excludedComposite q = true) : ¬q.Prime := by
  change decide (1 < compositeDivisor q ∧ compositeDivisor q < q ∧ q % compositeDivisor q = 0) = true at h
  obtain ⟨hlo, hlt, hm⟩ := of_decide_eq_true h
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hm) hlo hlt

private def mersenneAllowed (k : Nat) : Bool :=
  k == 2 || k == 3 || k == 5 || k == 7 || k == 13 || k == 17 || k == 19 || k == 31

private def mersenneFactor (k : Nat) : Nat :=
  #[0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3,
    7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3,
    13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 23, 3, 7, 3,
    179951, 3].getD k 0

private def properDivisorCheck (n d : Nat) : Bool :=
  decide (2 ≤ d ∧ d < n ∧ n % d = 0)

private theorem properDivisorCheck_sound {n d : Nat}
    (h : properDivisorCheck n d = true) : ¬ n.Prime := by
  have h' : 2 ≤ d ∧ d < n ∧ n % d = 0 := of_decide_eq_true h
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h'.2.2) h'.1 h'.2.1

private theorem mersenneFactor_complete :
    ∀ k : Fin 61, k.val < 2 ∨ mersenneAllowed k.val = true ∨
      properDivisorCheck (2 ^ k.val - 1) (mersenneFactor k.val) = true := by
  decide +kernel

private theorem mersennePrime_allowed {k : Nat} (hk : k < 61)
    (hp : (2 ^ k - 1).Prime) : mersenneAllowed k = true := by
  have classified := mersenneFactor_complete ⟨k, hk⟩
  change k < 2 ∨ mersenneAllowed k = true ∨
    properDivisorCheck (2 ^ k - 1) (mersenneFactor k) = true at classified
  rcases classified with small | allowed | composite
  · have casesK : k = 0 ∨ k = 1 := by omega
    rcases casesK with rfl | rfl <;> norm_num at hp
  · exact allowed
  · exact False.elim (properDivisorCheck_sound composite hp)

private def mersenneCutCheck (e z : Nat) : Bool :=
  decide (e ≤ 61) &&
    ([2, 3, 5, 7, 13, 17, 19, 31] : List Nat).all
      (fun k => decide (k < e → 2 ^ k - 1 < z))

private theorem mersenneCutCheck_sound {e z : Nat}
    (checked : mersenneCutCheck e z = true) :
    ∀ k : Fin e, let q := 2 ^ k.val - 1
      q < z ∨ ¬ q.Prime ∨ q ∈ ({23,137,547} : Finset Nat) := by
  have hh : e ≤ 61 ∧
      ([2, 3, 5, 7, 13, 17, 19, 31] : List Nat).all
        (fun k => decide (k < e → 2 ^ k - 1 < z)) = true := by
    simpa only [mersenneCutCheck, Bool.and_eq_true, decide_eq_true_eq] using checked
  intro k
  dsimp only
  by_cases prime : (2 ^ k.val - 1).Prime
  · have allowed := mersennePrime_allowed (lt_of_lt_of_le k.isLt hh.1) prime
    have member : k.val ∈ ([2, 3, 5, 7, 13, 17, 19, 31] : List Nat) := by
      simpa only [mersenneAllowed, Bool.or_eq_true, beq_iff_eq,
        List.mem_cons, List.not_mem_nil, or_false, or_assoc] using allowed
    have bound := List.all_eq_true.mp hh.2 k.val member
    exact Or.inl ((of_decide_eq_true bound) k.isLt)
  · exact Or.inr (Or.inl prime)

private def ChargeBudgetCross (T D L a s B N units : Nat) : Prop :=
  let u := T*N
  let f := a*s
  let common := f*u
  (u*(s+8*a) + f*(B*units*T+D*N))*L + common < common*L

private instance chargeBudgetCrossDec (T D L a s B N units : Nat) :
    Decidable (ChargeBudgetCross T D L a s B N units) := by
  unfold ChargeBudgetCross
  infer_instance

private theorem chargeRatio_of_nat {K D : Nat} (hk : 0 < K) (hd : D ≤ 2*K) :
    ((D:ℚ)/K)/2 ≤ 1 := by
  have hK : 0 < (K:ℚ) := by exact_mod_cast hk
  have hD : (D:ℚ) ≤ 2*(K:ℚ) := by exact_mod_cast hd
  apply (div_le_iff₀ (by norm_num : 0 < (2:ℚ))).2
  simpa only [one_mul] using (div_le_iff₀ hK).2 hD

private theorem chargeBudgetCross_sound {T D L a s B N units : Nat}
    (ht : 0 < T) (hl : 0 < L) (ha : 0 < a) (hs : 0 < s) (hn : 0 < N)
    (cross : ChargeBudgetCross T D L a s B N units) :
    (1:ℚ)/a + 8/s + unitCost B N units < 1 - (D:ℚ)/T - 1/L := by
  have ht' : 0 < (T:ℚ) := by exact_mod_cast ht
  have hl' : 0 < (L:ℚ) := by exact_mod_cast hl
  have ha' : 0 < (a:ℚ) := by exact_mod_cast ha
  have hs' : 0 < (s:ℚ) := by exact_mod_cast hs
  have hn' : 0 < (N:ℚ) := by exact_mod_cast hn
  let common : ℚ := (a:ℚ)*s*((T:ℚ)*N)*L
  have common_pos : 0 < common := by dsimp [common]; positivity
  have numeric : ((((T:ℚ)*N)*((s:ℚ)+8*(a:ℚ)) + ((a:ℚ)*s)*((B:ℚ)*units*T+(D:ℚ)*N))*L +
      ((a:ℚ)*s)*((T:ℚ)*N)) < ((a:ℚ)*s)*((T:ℚ)*N)*L := by
    unfold ChargeBudgetCross at cross
    exact_mod_cast cross
  have expand : ((1:ℚ)/a + 8/s + unitCost B N units + (D:ℚ)/T + 1/L)*common =
      ((((T:ℚ)*N)*((s:ℚ)+8*(a:ℚ)) + ((a:ℚ)*s)*((B:ℚ)*units*T+(D:ℚ)*N))*L +
      ((a:ℚ)*s)*((T:ℚ)*N)) := by
    dsimp [common, unitCost]
    field_simp [ha'.ne',hs'.ne',ht'.ne',hl'.ne',hn'.ne'] <;> ring
  have under : (1:ℚ)/a + 8/s + unitCost B N units + (D:ℚ)/T + 1/L < 1 := by
    apply (mul_lt_mul_iff_of_pos_right common_pos).mp
    rw [expand, one_mul]
    exact numeric
  linarith only [under]

private theorem chargeH2Budget_of_cross {K D z H e B N units : Nat}
    (hk : 0 < K) (he : 2 ≤ e) (hn : 0 < N)
    (cross : ChargeBudgetCross (2*K) D (2^100) (max 2097153 (min H (6*z-1)))
      (3*(2^e-2)) B N units) :
    (1:ℚ)/(max 2097153 (min H (6*z-1)) : Nat) + 8/(3*((2:ℚ)^e-2)) +
      unitCost B N units < 1-((D:ℚ)/K)/2-1/(2:ℚ)^100 := by
  have hp : 4 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hs : 0 < 3*(2^e-2) := by omega
  have ha : 0 < max 2097153 (min H (6*z-1)) :=
    (by decide : 0 < 2097153).trans_le (le_max_left _ _)
  have h := chargeBudgetCross_sound (T := 2*K) (L := 2^100) (by omega) (by decide)
    ha hs hn cross
  have hS : ((3*(2^e-2) : Nat):ℚ) = 3*((2:ℚ)^e-2) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 2 ≤ 2^e), Nat.cast_pow]
  have hT : (D:ℚ)/(2*K : Nat) = ((D:ℚ)/K)/2 := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, div_div, mul_comm (K:ℚ) 2]
  have hL : ((2^100 : Nat):ℚ) = (2:ℚ)^100 := by norm_num
  simpa only [hS,hT,hL] using h

private def NatPrunedScalarGuards (b D : Nat) (fs : List Nat) (r : Row)
    (B N : Nat) (units : Nat → Nat) : Prop :=
  let K := scale fs.toFinset
  0 < N ∧ 2 ≤ r.e ∧ 2 ≤ r.H ∧ r.z ≤ r.H ∧
  0 < K ∧ D ≤ 2*K ∧
  (∀ f ∈ fs, 0 < f ∧ 2*N ≤ (r.H-1)*B*units f) ∧
  ChargeBudgetCross (2*K) D (2^100) (max 2097153 (min r.H (6*r.z-1)))
    (3*(2^r.e-2)) B N (∑ f ∈ fs.toFinset, units f)

private instance natPrunedScalarGuardsDec (b D : Nat) (fs : List Nat) (r : Row)
    (B N : Nat) (units : Nat → Nat) : Decidable (NatPrunedScalarGuards b D fs r B N units) := by
  unfold NatPrunedScalarGuards
  infer_instance

private def checkLocalNat (b D : Nat) (fs : List Nat) (r : Row) (factor : Nat → Nat)
    (B N : Nat) (units : Nat → Nat) : Bool :=
  decide (NatPrunedScalarGuards b D fs r B N units) &&
    checkFoldedGroups b r.z r.H B N fs factor units

private theorem checkLocalNat_to_pruned {b D : Nat} {fs : List Nat} {r : Row}
    {factor : Nat → Nat} {B N : Nat} {units : Nat → Nat}
    (h : checkLocalNat b D fs r factor B N units = true) :
    checkLocalPruned b D fs r factor B N units = true := by
  have both : decide (NatPrunedScalarGuards b D fs r B N units) = true ∧
      checkFoldedGroups b r.z r.H B N fs factor units = true := by
    simpa only [checkLocalNat, Bool.and_eq_true] using h
  obtain ⟨hn,he,hH,hz,hK,hd,floors,cross⟩ :=
    (of_decide_eq_true both.1 : NatPrunedScalarGuards b D fs r B N units)
  have groups := checkFoldedGroups_sound b r.z r.H B N fs factor units (by omega)
    (fun f hf => (floors f hf).1) both.2
  apply decide_eq_true
  exact ⟨hn,he,hH,hz,chargeRatio_of_nat hK hd,floors,chargeH2Budget_of_cross hK he hn cross,groups⟩

private abbrev ChargeEval := ℕ → ℕ → Finset ℕ → ℕ → Option ℕ

private def CompactChargeRow.asRow (d : CompactChargeRow) (ascending : List ℕ) : Row :=
  ⟨d.z, d.H, d.e, fun f => unitCost d.budgetNum d.denominator (d.units ascending f)⟩

/-- The range scan has established that the cut bounds hold. A certified
    composite consumes no row. The previous depth handles every other
    successor, including direct states that also consume no row. -/
private def replayChargeChild (previous : ChargeEval) (D : ℕ) (X : Finset ℕ)
    (k : ℕ) (U : Finset ℕ) (cursor : ℕ) : Option ℕ :=
  let y := value k 0 U
  if excludedComposite y = true then some cursor
  else previous y (D*2^k) (insert y (X \ U)) cursor

private def replayChargeChildren (previous : ChargeEval) (b D : ℕ) (X : Finset ℕ)
    (z : ℕ) (descending : List ℕ) (cursor : ℕ) : Option ℕ :=
  scanChildren b z z descending (replayChargeChild previous D X) cursor

private def replayChargeStep (previous : ChargeEval) : ChargeEval := fun b D X cursor =>
  if 2 * scale X ≤ D then some cursor else
    let ascending := X.sort (· ≤ ·)
    let descending := ascending.reverse
    let d := decodeChargeRow cursor b D ascending
    let row := d.asRow ascending
    let checked := checkLocalNat b D descending row compositeDivisor
      d.budgetNum d.denominator (d.units ascending)
    if checked && mersenneCutCheck d.e d.z then
      replayChargeChildren previous b D X d.z descending d.nextOffset
    else none

/-- A well-formed charged row descends exactly one unit of mathematical depth. -/
private def replayCharge : ℕ → ChargeEval :=
  Nat.rec (motive := fun _ => ChargeEval) (fun _ _ _ _ => none)
    (fun _ previous => replayChargeStep previous)

private theorem excludedComposite_composite {q : Nat}
    (h : excludedComposite q = true) : Composite q (compositeDivisor q) := by
  change decide (1 < compositeDivisor q ∧ compositeDivisor q < q ∧
    q % compositeDivisor q = 0) = true at h
  obtain ⟨hlo, hlt, hm⟩ := of_decide_eq_true h
  exact Or.inr ⟨by omega, hlt, hm⟩

/-- Every successful cursor traversal proves the entire source obligation at
the corresponding mathematical depth; no property of the literal advice is assumed. -/
private theorem replayCharge_sound (l : Nat) :
    ∀ b D X i j, replayCharge l b D X i = some j → Supported l b D X := by
  induction l with
  | zero =>
    intro b D X i j run
    simp [replayCharge] at run
  | succ l ih =>
    intro b D X i j run
    change replayChargeStep (replayCharge l) b D X i = some j at run
    by_cases direct : 2 * scale X ≤ D
    · exact Supported.direct direct
    · let ascending := X.sort (· ≤ ·)
      let descending := ascending.reverse
      let d := decodeChargeRow i b D ascending
      let row := d.asRow ascending
      have fs_eq : descending.toFinset = X := by
        simp [descending, ascending]
      have step :
          (if checkLocalNat b D descending row compositeDivisor
              d.budgetNum d.denominator (d.units ascending) && mersenneCutCheck d.e d.z then
            replayChargeChildren (replayCharge l) b D X d.z descending d.nextOffset
          else none) = some j := by
        simpa only [replayChargeStep, if_neg direct] using run
      cases checked : checkLocalNat b D descending row compositeDivisor
          d.budgetNum d.denominator (d.units ascending) && mersenneCutCheck d.e d.z with
      | false =>
        have impossible : (none : Option Nat) = some j := by
          simpa only [checked, Bool.false_eq_true, if_false] using step
        cases impossible
      | true =>
        have checks : checkLocalNat b D descending row compositeDivisor
            d.budgetNum d.denominator (d.units ascending) = true ∧
            mersenneCutCheck d.e d.z = true := by
          simpa only [Bool.and_eq_true] using checked
        obtain ⟨localOK, mersOK⟩ := checks
        have childrenRun : scanChildren b row.z row.z descending
            (replayChargeChild (replayCharge l) D X) d.nextOffset = some j := by
          change scanChildren b d.z d.z descending
            (replayChargeChild (replayCharge l) D X) d.nextOffset = some j
          rw [if_pos checked] at step
          exact step
        have childOK : ∀ k U a c,
            replayChargeChild (replayCharge l) D X k U a = some c →
            let y := value k 0 U
            Composite y (compositeDivisor y) ∨
              Supported l y (D*2^k) (insert y (descending.toFinset \ U)) := by
          intro k U a c h
          dsimp only
          by_cases hc : excludedComposite (value k 0 U) = true
          · exact Or.inl (excludedComposite_composite hc)
          · have previous : replayCharge l (value k 0 U) (D*2^k)
                (insert (value k 0 U) (X \ U)) a = some c := by
              simpa only [replayChargeChild, if_neg hc] using h
            exact Or.inr (by simpa only [fs_eq] using ih _ _ _ _ _ previous)
        have supported := chargeOfPrunedTree (l := l) row compositeDivisor rfl (checkLocalNat_to_pruned localOK)
          (mersenneCutCheck_sound mersOK) (replayChargeChild (replayCharge l) D X)
          childOK childrenRun
        simpa only [fs_eq] using supported

/-- Force a concrete natural before passing it to the continuation. The rebuilt
successor contains the predecessor from kernel reduction of the major premise. -/
private def forceChargeNat {α : Type u} (n : ℕ) (next : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) n (next 0) (fun p => next (Nat.succ p))

private theorem forceChargeNat_eq {α : Type u} (n : ℕ) (next : ℕ → α) :
    forceChargeNat n next = next n := by
  cases n <;> rfl

/-- Rebuild the spine and each entry before any consumer inspects the list. -/
private def forceChargeList {α : Type u} (xs : List ℕ) (next : List ℕ → α) : α :=
  List.rec (motive := fun _ => (List ℕ → α) → α)
    (fun done => done [])
    (fun x _ rest done => forceChargeNat x fun ready => rest fun tail => done (ready :: tail))
    xs next

private theorem forceChargeList_eq {α : Type u} (xs : List ℕ) (next : List ℕ → α) :
    forceChargeList xs next = next xs := by
  induction xs generalizing next with
  | nil => rfl
  | cons x xs ih =>
    change (forceChargeNat x fun ready =>
      forceChargeList xs fun tail => next (ready :: tail)) = next (x :: xs)
    rw [forceChargeNat_eq, ih]

/-- Materialize only quantities used after decoding. The continuation receives
the common denominator directly, so paying a subset cannot reopen the precision
or multiply the budget denominator a second time. -/
private def withChargeValues {α : Type u} (d : CompactChargeRow)
    (use : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → α) : α :=
  forceChargeNat d.z fun z =>
  forceChargeNat d.H fun H =>
  forceChargeNat d.e fun e =>
  forceChargeNat d.budgetNum fun B =>
  forceChargeNat d.denominator fun denominator =>
  forceChargeList d.amounts fun amounts =>
  forceChargeNat d.nextOffset fun offset =>
  use z H e B denominator amounts offset

private theorem withChargeValues_eq {α : Type u} (d : CompactChargeRow)
    (use : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → α) :
    withChargeValues d use = use d.z d.H d.e d.budgetNum d.denominator d.amounts d.nextOffset := by
  simp only [withChargeValues,forceChargeNat_eq,forceChargeList_eq]

/-- Strict version of the already certified natural-arithmetic replay step.
The direct case needs neither a tape read nor a materialized list of factors. -/
private def replayChargeStepForced (previous : ChargeEval) : ChargeEval := fun b D X cursor =>
  if 2 * scale X ≤ D then some cursor else
    forceChargeList (X.sort (· ≤ ·)) fun ascending =>
    forceChargeList ascending.reverse fun descending =>
    withChargeValues (decodeChargeRow cursor b D ascending) fun z H e B denominator amounts offset =>
      let units := fun f => (amounts[ascending.idxOf f]?).getD 0
      let row : Row := ⟨z, H, e, fun f => unitCost B denominator (units f)⟩
      if checkLocalNat b D descending row compositeDivisor B denominator units &&
          mersenneCutCheck e z then
        replayChargeChildren previous b D X z descending offset
      else none

private theorem replayChargeStepForced_eq (previous : ChargeEval) :
    replayChargeStepForced previous = replayChargeStep previous := by
  funext b D X cursor
  unfold replayChargeStepForced replayChargeStep
  by_cases direct : 2 * scale X ≤ D
  · simp only [if_pos direct]
  · simp only [if_neg direct,forceChargeList_eq,withChargeValues_eq,
      CompactChargeRow.asRow,CompactChargeRow.units]
    rfl

private def replayChargeForced : ℕ → ChargeEval :=
  Nat.rec (motive := fun _ => ChargeEval) (fun _ _ _ _ => none)
    (fun _ previous => replayChargeStepForced previous)

private theorem replayChargeForced_eq (depth : ℕ) : replayChargeForced depth = replayCharge depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    change replayChargeStepForced (replayChargeForced depth) = replayChargeStep (replayCharge depth)
    rw [ih,replayChargeStepForced_eq]

private theorem replayChargeForced_sound (l b D : ℕ) (X : Finset ℕ) (i j : ℕ)
    (run : replayChargeForced l b D X i = some j) : Supported l b D X :=
  replayCharge_sound l b D X i j (by simpa only [replayChargeForced_eq] using run)

private abbrev ListChargeEval := ℕ → ℕ → List ℕ → ℕ → Option ℕ

/-- The successor discards the consumed factors and adjoins its new factor.
During replay the new factor is larger than all old ones, so appending it also
preserves the order used to encode the amounts. Only the set identity below
is needed for soundness. -/
private def replayChildFactors (fs : List ℕ) (U : Finset ℕ) (y : ℕ) : List ℕ :=
  (fs.filter fun f => decide (f ∉ U)) ++ [y]

private theorem replayChildFactors_set (fs : List ℕ) (U : Finset ℕ) (y : ℕ) :
    (replayChildFactors fs U y).toFinset = insert y (fs.toFinset \ U) := by
  ext f
  simp [replayChildFactors, or_comm]

private def replayChargeListChild (previous : ListChargeEval) (D : ℕ) (fs : List ℕ)
    (k : ℕ) (U : Finset ℕ) (cursor : ℕ) : Option ℕ :=
  let y := value k 0 U
  if excludedComposite y = true then some cursor
  else previous y (D*2^k) (replayChildFactors fs U y) cursor

private def replayChargeListChildren (previous : ListChargeEval) (b D : ℕ) (fs : List ℕ)
    (z : ℕ) (descending : List ℕ) (cursor : ℕ) : Option ℕ :=
  scanChildren b z z descending (replayChargeListChild previous D fs) cursor

private def replayChargeListStep (previous : ListChargeEval) : ListChargeEval := fun b D fs cursor =>
  if 2 * scale fs.toFinset ≤ D then some cursor else
    let descending := fs.reverse
    let d := decodeChargeRow cursor b D fs
    let row := d.asRow fs
    let checked := checkLocalNat b D descending row compositeDivisor
      d.budgetNum d.denominator (d.units fs)
    if checked && mersenneCutCheck d.e d.z then
      replayChargeListChildren previous b D fs d.z descending d.nextOffset
    else none

private def replayChargeList : ℕ → ListChargeEval :=
  Nat.rec (motive := fun _ => ListChargeEval) (fun _ _ _ _ => none)
    (fun _ previous => replayChargeListStep previous)

private theorem replayChargeList_sound (l : ℕ) :
    ∀ b D fs i j, replayChargeList l b D fs i = some j → Supported l b D fs.toFinset := by
  induction l with
  | zero =>
    intro b D fs i j run
    simp [replayChargeList] at run
  | succ l ih =>
    intro b D fs i j run
    change replayChargeListStep (replayChargeList l) b D fs i = some j at run
    by_cases direct : 2 * scale fs.toFinset ≤ D
    · exact Supported.direct direct
    · let descending := fs.reverse
      let d := decodeChargeRow i b D fs
      let row := d.asRow fs
      have fs_eq : descending.toFinset = fs.toFinset := by
        simp [descending]
      have step :
          (if checkLocalNat b D descending row compositeDivisor
              d.budgetNum d.denominator (d.units fs) && mersenneCutCheck d.e d.z then
            replayChargeListChildren (replayChargeList l) b D fs d.z descending d.nextOffset
          else none) = some j := by
        simpa only [replayChargeListStep, if_neg direct] using run
      cases checked : checkLocalNat b D descending row compositeDivisor
          d.budgetNum d.denominator (d.units fs) && mersenneCutCheck d.e d.z with
      | false =>
        have impossible : (none : Option ℕ) = some j := by
          simpa only [checked, Bool.false_eq_true, if_false] using step
        cases impossible
      | true =>
        have checks : checkLocalNat b D descending row compositeDivisor
            d.budgetNum d.denominator (d.units fs) = true ∧
            mersenneCutCheck d.e d.z = true := by
          simpa only [Bool.and_eq_true] using checked
        obtain ⟨localOK, mersOK⟩ := checks
        have childrenRun : scanChildren b row.z row.z descending
            (replayChargeListChild (replayChargeList l) D fs) d.nextOffset = some j := by
          change scanChildren b d.z d.z descending
            (replayChargeListChild (replayChargeList l) D fs) d.nextOffset = some j
          rw [if_pos checked] at step
          exact step
        have childOK : ∀ k U a c,
            replayChargeListChild (replayChargeList l) D fs k U a = some c →
            let y := value k 0 U
            Composite y (compositeDivisor y) ∨
              Supported l y (D*2^k) (insert y (descending.toFinset \ U)) := by
          intro k U a c h
          dsimp only
          by_cases hc : excludedComposite (value k 0 U) = true
          · exact Or.inl (excludedComposite_composite hc)
          · have previous : replayChargeList l (value k 0 U) (D*2^k)
                (replayChildFactors fs U (value k 0 U)) a = some c := by
              simpa only [replayChargeListChild, if_neg hc] using h
            exact Or.inr (by
              simpa only [fs_eq, replayChildFactors_set] using ih _ _ _ _ _ previous)
        have supported := chargeOfPrunedTree (l := l) row compositeDivisor rfl
          (checkLocalNat_to_pruned localOK) (mersenneCutCheck_sound mersOK)
          (replayChargeListChild (replayChargeList l) D fs) childOK childrenRun
        simpa only [fs_eq] using supported

private def replayChargeListStepForced (previous : ListChargeEval) : ListChargeEval := fun b D fs cursor =>
  if 2 * scale fs.toFinset ≤ D then some cursor else
    forceChargeList fs fun ascending =>
    forceChargeList ascending.reverse fun descending =>
    withChargeValues (decodeChargeRow cursor b D ascending) fun z H e B denominator amounts offset =>
      let units := fun f => (amounts[ascending.idxOf f]?).getD 0
      let row : Row := ⟨z, H, e, fun f => unitCost B denominator (units f)⟩
      if checkLocalNat b D descending row compositeDivisor B denominator units &&
          mersenneCutCheck e z then
        replayChargeListChildren previous b D ascending z descending offset
      else none

private theorem replayChargeListStepForced_eq (previous : ListChargeEval) :
    replayChargeListStepForced previous = replayChargeListStep previous := by
  funext b D fs cursor
  unfold replayChargeListStepForced replayChargeListStep
  by_cases direct : 2 * scale fs.toFinset ≤ D
  · simp only [if_pos direct]
  · simp only [if_neg direct, forceChargeList_eq, withChargeValues_eq,
      CompactChargeRow.asRow, CompactChargeRow.units]
    rfl

private def replayChargeListForced : ℕ → ListChargeEval :=
  Nat.rec (motive := fun _ => ListChargeEval) (fun _ _ _ _ => none)
    (fun _ previous => replayChargeListStepForced previous)

private theorem replayChargeListForced_eq (depth : ℕ) :
    replayChargeListForced depth = replayChargeList depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    change replayChargeListStepForced (replayChargeListForced depth) = replayChargeListStep (replayChargeList depth)
    rw [ih, replayChargeListStepForced_eq]

private theorem replayChargeListForced_sound (l b D : ℕ) (fs : List ℕ) (i j : ℕ)
    (run : replayChargeListForced l b D fs i = some j) : Supported l b D fs.toFinset :=
  replayChargeList_sound l b D fs i j (by simpa only [replayChargeListForced_eq] using run)

/-- A stored entry contains a proof for the complete mathematical state. The
offsets describe where that state's proof stops in this particular tape. -/
private structure ChargeAnchor where
  depth : ℕ
  b : ℕ
  D : ℕ
  factors : List ℕ
  start : ℕ
  finish : ℕ
  checked : Supported depth b D factors.toFinset

private inductive ChargeAnchorTree where
  | empty
  | node (entry : ChargeAnchor) (left right : ChargeAnchorTree)

/-- Searching a tree of entries requires an exact cursor match followed by
equality of all four mathematical state fields. A malformed tree can miss
an entry, but a matching entry carries its own proof. -/
private def lookupChargeAnchor (depth b D : ℕ) (fs : List ℕ) (i : ℕ) :
    ChargeAnchorTree → Option ℕ
  | .empty => none
  | .node entry left right =>
    if i < entry.start then lookupChargeAnchor depth b D fs i left else
    if entry.start < i then lookupChargeAnchor depth b D fs i right else
    if depth = entry.depth ∧ b = entry.b ∧ D = entry.D ∧ fs = entry.factors then
      some entry.finish
    else none

private theorem lookupChargeAnchor_entry (depth b D : ℕ) (fs : List ℕ) (i j : ℕ)
    (tree : ChargeAnchorTree) : lookupChargeAnchor depth b D fs i tree = some j →
    ∃ entry : ChargeAnchor, entry.start = i ∧ entry.finish = j ∧
      entry.depth = depth ∧ entry.b = b ∧ entry.D = D ∧ entry.factors = fs := by
  induction tree with
  | empty =>
    intro hit
    change (none : Option ℕ) = some j at hit
    cases hit
  | node entry left right ihLeft ihRight =>
    intro hit
    by_cases before : i < entry.start
    · apply ihLeft
      simpa only [lookupChargeAnchor, if_pos before] using hit
    by_cases after : entry.start < i
    · apply ihRight
      simpa only [lookupChargeAnchor, if_neg before, if_pos after] using hit
    by_cases sameState : depth = entry.depth ∧ b = entry.b ∧ D = entry.D ∧ fs = entry.factors
    · have endEq : some entry.finish = some j := by
        simpa only [lookupChargeAnchor, if_neg before, if_neg after, if_pos sameState] using hit
      obtain ⟨dl, db, dD, dfs⟩ := sameState
      exact ⟨entry, by omega, Option.some.inj endEq, dl.symm, db.symm, dD.symm, dfs.symm⟩
    · have impossible : (none : Option ℕ) = some j := by
        simpa only [lookupChargeAnchor, if_neg before, if_neg after, if_neg sameState] using hit
      cases impossible

private theorem lookupChargeAnchor_sound (depth b D : ℕ) (fs : List ℕ) (i j : ℕ)
    (tree : ChargeAnchorTree) (hit : lookupChargeAnchor depth b D fs i tree = some j) :
    Supported depth b D fs.toFinset := by
  obtain ⟨entry, _, _, dl, db, dD, dfs⟩ := lookupChargeAnchor_entry depth b D fs i j tree hit
  simpa only [dl, db, dD, dfs] using entry.checked

/-- The list evaluator's step accepts any continuation that proves its child
obligations. This is the same direct/charge proof as the uncached traversal. -/
private theorem replayChargeListContinuation_sound (l : ℕ) (previous : ListChargeEval)
    (ih : ∀ b D fs i j, previous b D fs i = some j → Supported l b D fs.toFinset)
    (b D : ℕ) (fs : List ℕ) (i j : ℕ)
    (run : replayChargeListStepForced previous b D fs i = some j) :
    Supported (l+1) b D fs.toFinset := by
  rw [replayChargeListStepForced_eq] at run
  by_cases direct : 2 * scale fs.toFinset ≤ D
  · exact Supported.direct direct
  · let descending := fs.reverse
    let d := decodeChargeRow i b D fs
    let row := d.asRow fs
    have fs_eq : descending.toFinset = fs.toFinset := by
      simp [descending]
    have step :
        (if checkLocalNat b D descending row compositeDivisor
            d.budgetNum d.denominator (d.units fs) && mersenneCutCheck d.e d.z then
          replayChargeListChildren previous b D fs d.z descending d.nextOffset
        else none) = some j := by
      simpa only [replayChargeListStep, if_neg direct] using run
    cases checked : checkLocalNat b D descending row compositeDivisor
        d.budgetNum d.denominator (d.units fs) && mersenneCutCheck d.e d.z with
    | false =>
      have impossible : (none : Option ℕ) = some j := by
        simpa only [checked, Bool.false_eq_true, if_false] using step
      cases impossible
    | true =>
      have checks : checkLocalNat b D descending row compositeDivisor
          d.budgetNum d.denominator (d.units fs) = true ∧
          mersenneCutCheck d.e d.z = true := by
        simpa only [Bool.and_eq_true] using checked
      obtain ⟨localOK, mersOK⟩ := checks
      have childrenRun : scanChildren b row.z row.z descending
          (replayChargeListChild previous D fs) d.nextOffset = some j := by
        change scanChildren b d.z d.z descending
          (replayChargeListChild previous D fs) d.nextOffset = some j
        rw [if_pos checked] at step
        exact step
      have childOK : ∀ k U a c,
          replayChargeListChild previous D fs k U a = some c →
          let y := value k 0 U
          Composite y (compositeDivisor y) ∨
            Supported l y (D*2^k) (insert y (descending.toFinset \ U)) := by
        intro k U a c h
        dsimp only
        by_cases hc : excludedComposite (value k 0 U) = true
        · exact Or.inl (excludedComposite_composite hc)
        · have childRun : previous (value k 0 U) (D*2^k)
              (replayChildFactors fs U (value k 0 U)) a = some c := by
            simpa only [replayChargeListChild, forceChargeNat_eq, if_neg hc] using h
          exact Or.inr (by
            simpa only [fs_eq, replayChildFactors_set] using ih _ _ _ _ _ childRun)
      have supported := chargeOfPrunedTree (l := l) row compositeDivisor rfl
        (checkLocalNat_to_pruned localOK) (mersenneCutCheck_sound mersOK)
        (replayChargeListChild previous D fs) childOK childrenRun
      simpa only [fs_eq] using supported

/-- A stored proof may replace a charged subtree. A direct state always returns
its incoming cursor, even when the table contains an entry for that state. -/
private def replayCachedChargeStep (tree : ChargeAnchorTree) (depth : ℕ)
    (previous : ListChargeEval) : ListChargeEval := fun b D fs i =>
  match lookupChargeAnchor depth b D fs i tree with
  | none => replayChargeListStepForced previous b D fs i
  | some finish => if 2 * scale fs.toFinset ≤ D then some i else some finish

private theorem replayCachedChargeStep_direct (tree : ChargeAnchorTree) (depth : ℕ)
    (previous : ListChargeEval) (b D : ℕ) (fs : List ℕ) (i : ℕ)
    (direct : 2 * scale fs.toFinset ≤ D) :
    replayCachedChargeStep tree depth previous b D fs i = some i := by
  unfold replayCachedChargeStep
  cases lookupChargeAnchor depth b D fs i tree with
  | none => simp only [replayChargeListStepForced, if_pos direct]
  | some finish => simp only [if_pos direct]

private def replayWithCache (tree : ChargeAnchorTree) : ℕ → ListChargeEval :=
  Nat.rec (motive := fun _ => ListChargeEval) (fun _ _ _ _ => none)
    (fun l previous => replayCachedChargeStep tree (l+1) previous)

private theorem replayWithCache_empty (l : ℕ) :
    replayWithCache .empty l = replayChargeListForced l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    funext b D fs i
    change replayChargeListStepForced (replayWithCache .empty l) b D fs i =
      replayChargeListStepForced (replayChargeListForced l) b D fs i
    rw [ih]

private theorem replayWithCache_sound (tree : ChargeAnchorTree) (l : ℕ) :
    ∀ b D fs i j, replayWithCache tree l b D fs i = some j → Supported l b D fs.toFinset := by
  induction l with
  | zero =>
    intro b D fs i j run
    change (none : Option ℕ) = some j at run
    cases run
  | succ l ih =>
    intro b D fs i j run
    change replayCachedChargeStep tree (l+1) (replayWithCache tree l) b D fs i = some j at run
    cases cached : lookupChargeAnchor (l+1) b D fs i tree with
    | none =>
      apply replayChargeListContinuation_sound l (replayWithCache tree l) ih b D fs i j
      simpa only [replayCachedChargeStep, cached] using run
    | some finish =>
      exact lookupChargeAnchor_sound (l+1) b D fs i finish tree cached

private def checkedChargeAnchor (tree : ChargeAnchorTree) (depth b D : ℕ)
    (factors : List ℕ) (start finish : ℕ)
    (run : replayWithCache tree depth b D factors start = some finish) : ChargeAnchor :=
  ⟨depth, b, D, factors, start, finish,
    replayWithCache_sound tree depth b D factors start finish run⟩

private def dependencies41 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck41 :
    replayWithCache dependencies41 38 5503 576460752303423488 [67, 103, 127, 3967, 5023, 5503] 1847 = some 26969 := by
  decide +kernel

private def storedAnchor41 : ChargeAnchor :=
  checkedChargeAnchor dependencies41 38 5503 576460752303423488 [67, 103, 127, 3967, 5023, 5503] 1847 26969 componentCheck41

private def dependencies753 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck753 :
    replayWithCache dependencies753 37 26161 73786976294838206464 [43, 157, 2143, 3967, 8191, 26161] 28412 = some 44170 := by
  decide +kernel

private def storedAnchor753 : ChargeAnchor :=
  checkedChargeAnchor dependencies753 37 26161 73786976294838206464 [43, 157, 2143, 3967, 8191, 26161] 28412 44170 componentCheck753

private def dependencies1213 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck1213 :
    replayWithCache dependencies1213 36 131071 9671406556917033397649408 [43, 103, 127, 157, 2143, 3967, 16381, 131071] 44392 = some 65770 := by
  decide +kernel

private def storedAnchor1213 : ChargeAnchor :=
  checkedChargeAnchor dependencies1213 36 131071 9671406556917033397649408 [43, 103, 127, 157, 2143, 3967, 16381, 131071] 44392 65770 componentCheck1213

private def dependencies2000 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck2000 :
    replayWithCache dependencies2000 38 5503 576460752303423488 [103, 127, 157, 2143, 3967, 5503] 73185 = some 83818 := by
  decide +kernel

private def storedAnchor2000 : ChargeAnchor :=
  checkedChargeAnchor dependencies2000 38 5503 576460752303423488 [103, 127, 157, 2143, 3967, 5503] 73185 83818 componentCheck2000

private def dependencies2454 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck2454 :
    replayWithCache dependencies2454 39 5503 4503599627370496 [31, 103, 127, 157, 2143, 5503] 87926 = some 109233 := by
  decide +kernel

private def storedAnchor2454 : ChargeAnchor :=
  checkedChargeAnchor dependencies2454 39 5503 4503599627370496 [31, 103, 127, 157, 2143, 5503] 87926 109233 componentCheck2454

private def dependencies738 : ChargeAnchorTree :=
  (.node storedAnchor2000 (.node storedAnchor1213 (.node storedAnchor753 .empty .empty) .empty) (.node storedAnchor2454 .empty .empty))

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck738 :
    replayWithCache dependencies738 40 2143 35184372088832 [31, 43, 103, 127, 157, 2143] 27805 = some 116422 := by
  decide +kernel

private def storedAnchor738 : ChargeAnchor :=
  checkedChargeAnchor dependencies738 40 2143 35184372088832 [31, 43, 103, 127, 157, 2143] 27805 116422 componentCheck738

private def dependencies3627 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck3627 :
    replayWithCache dependencies3627 37 15583 4611686018427387904 [13, 43, 127, 271, 313, 8191, 15583] 128055 = some 148440 := by
  decide +kernel

private def storedAnchor3627 : ChargeAnchor :=
  checkedChargeAnchor dependencies3627 37 15583 4611686018427387904 [13, 43, 127, 271, 313, 8191, 15583] 128055 148440 componentCheck3627

private def dependencies4651 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck4651 :
    replayWithCache dependencies4651 36 16381 9223372036854775808 [13, 61, 127, 313, 541, 5503, 16381] 163878 = some 184722 := by
  decide +kernel

private def storedAnchor4651 : ChargeAnchor :=
  checkedChargeAnchor dependencies4651 36 16381 9223372036854775808 [13, 61, 127, 313, 541, 5503, 16381] 163878 184722 componentCheck4651

private def dependencies5450 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck5450 :
    replayWithCache dependencies5450 35 699007 309485009821345068724781056 [13, 61, 541, 2503, 131071, 524287, 699007] 192010 = some 208012 := by
  decide +kernel

private def storedAnchor5450 : ChargeAnchor :=
  checkedChargeAnchor dependencies5450 35 699007 309485009821345068724781056 [13, 61, 541, 2503, 131071, 524287, 699007] 192010 208012 componentCheck5450

private def dependencies5449 : ChargeAnchorTree :=
  (.node storedAnchor5450 .empty .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck5449 :
    replayWithCache dependencies5449 36 524287 2417851639229258349412352 [13, 43, 61, 127, 541, 2503, 131071, 524287] 191946 = some 223963 := by
  decide +kernel

private def storedAnchor5449 : ChargeAnchor :=
  checkedChargeAnchor dependencies5449 36 524287 2417851639229258349412352 [13, 43, 61, 127, 541, 2503, 131071, 524287] 191946 223963 componentCheck5449

private def dependencies5446 : ChargeAnchorTree :=
  (.node storedAnchor5449 .empty .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck5446 :
    replayWithCache dependencies5446 38 2503 35184372088832 [13, 43, 61, 127, 541, 2503] 191830 = some 232852 := by
  decide +kernel

private def storedAnchor5446 : ChargeAnchor :=
  checkedChargeAnchor dependencies5446 38 2503 35184372088832 [13, 43, 61, 127, 541, 2503] 191830 232852 componentCheck5446

private def dependencies6713 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck6713 :
    replayWithCache dependencies6713 38 4327 35184372088832 [13, 43, 61, 127, 313, 4327] 232852 = some 252255 := by
  decide +kernel

private def storedAnchor6713 : ChargeAnchor :=
  checkedChargeAnchor dependencies6713 38 4327 35184372088832 [13, 43, 61, 127, 313, 4327] 232852 252255 componentCheck6713

private def dependencies4347 : ChargeAnchorTree :=
  (.node storedAnchor5446 (.node storedAnchor4651 .empty .empty) (.node storedAnchor6713 .empty .empty))

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck4347 :
    replayWithCache dependencies4347 39 541 4398046511104 [13, 43, 61, 127, 313, 541] 152915 = some 252255 := by
  decide +kernel

private def storedAnchor4347 : ChargeAnchor :=
  checkedChargeAnchor dependencies4347 39 541 4398046511104 [13, 43, 61, 127, 313, 541] 152915 252255 componentCheck4347

private def dependencies7415 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck7415 :
    replayWithCache dependencies7415 40 631 35184372088832 [43, 61, 103, 127, 271, 631] 257032 = some 271408 := by
  decide +kernel

private def storedAnchor7415 : ChargeAnchor :=
  checkedChargeAnchor dependencies7415 40 631 35184372088832 [43, 61, 103, 127, 271, 631] 257032 271408 componentCheck7415

private def dependencies8079 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck8079 :
    replayWithCache dependencies8079 34 131071 158456325028528675187087900672 [79, 127, 823, 5503, 8191, 15607, 34687, 131071] 278744 = some 302266 := by
  decide +kernel

private def storedAnchor8079 : ChargeAnchor :=
  checkedChargeAnchor dependencies8079 34 131071 158456325028528675187087900672 [79, 127, 823, 5503, 8191, 15607, 34687, 131071] 278744 302266 componentCheck8079

private def dependencies7867 : ChargeAnchorTree :=
  (.node storedAnchor8079 .empty .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck7867 :
    replayWithCache dependencies7867 40 823 35184372088832 [43, 61, 79, 127, 271, 823] 271408 = some 320944 := by
  decide +kernel

private def storedAnchor7867 : ChargeAnchor :=
  checkedChargeAnchor dependencies7867 40 823 35184372088832 [43, 61, 79, 127, 271, 823] 271408 320944 componentCheck7867

private def dependencies10000 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck10000 :
    replayWithCache dependencies10000 36 52321 36893488147419103232 [43, 61, 541, 8191, 10111, 52321] 352368 = some 367043 := by
  decide +kernel

private def storedAnchor10000 : ChargeAnchor :=
  checkedChargeAnchor dependencies10000 36 52321 36893488147419103232 [43, 61, 541, 8191, 10111, 52321] 352368 367043 componentCheck10000

private def dependencies9584 : ChargeAnchorTree :=
  (.node storedAnchor10000 .empty .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck9584 :
    replayWithCache dependencies9584 37 26161 18446744073709551616 [43, 61, 541, 8191, 10111, 26161] 336487 = some 367043 := by
  decide +kernel

private def storedAnchor9584 : ChargeAnchor :=
  checkedChargeAnchor dependencies9584 37 26161 18446744073709551616 [43, 61, 541, 8191, 10111, 26161] 336487 367043 componentCheck9584

private def dependencies9184 : ChargeAnchorTree :=
  (.node storedAnchor9584 .empty .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck9184 :
    replayWithCache dependencies9184 38 10111 9223372036854775808 [43, 61, 103, 127, 541, 8191, 10111] 321311 = some 372407 := by
  decide +kernel

private def storedAnchor9184 : ChargeAnchor :=
  checkedChargeAnchor dependencies9184 38 10111 9223372036854775808 [43, 61, 103, 127, 541, 8191, 10111] 321311 372407 componentCheck9184

private def dependencies10615 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck10615 :
    replayWithCache dependencies10615 38 13183 9223372036854775808 [43, 61, 79, 127, 541, 8191, 13183] 372407 = some 397577 := by
  decide +kernel

private def storedAnchor10615 : ChargeAnchor :=
  checkedChargeAnchor dependencies10615 38 13183 9223372036854775808 [43, 61, 79, 127, 541, 8191, 13183] 372407 397577 componentCheck10615

private def dependencies9177 : ChargeAnchorTree :=
  (.node storedAnchor10615 (.node storedAnchor9184 .empty .empty) .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck9177 :
    replayWithCache dependencies9177 39 8191 72057594037927936 [43, 61, 79, 103, 127, 541, 8191] 320996 = some 413852 := by
  decide +kernel

private def storedAnchor9177 : ChargeAnchor :=
  checkedChargeAnchor dependencies9177 39 8191 72057594037927936 [43, 61, 79, 103, 127, 541, 8191] 320996 413852 componentCheck9177

private def dependencies11958 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck11958 :
    replayWithCache dependencies11958 39 6793 17592186044416 [61, 103, 127, 541, 6793] 421077 = some 439297 := by
  decide +kernel

private def storedAnchor11958 : ChargeAnchor :=
  checkedChargeAnchor dependencies11958 39 6793 17592186044416 [61, 103, 127, 541, 6793] 421077 439297 componentCheck11958

private def dependencies7267 : ChargeAnchorTree :=
  (.node storedAnchor9177 (.node storedAnchor7867 (.node storedAnchor7415 .empty .empty) .empty) (.node storedAnchor11958 .empty .empty))

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck7267 :
    replayWithCache dependencies7267 42 127 274877906944 [17, 43, 61, 79, 103, 127] 252669 = some 443095 := by
  decide +kernel

private def storedAnchor7267 : ChargeAnchor :=
  checkedChargeAnchor dependencies7267 42 127 274877906944 [17, 43, 61, 79, 103, 127] 252669 443095 componentCheck7267

private def dependencies13065 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck13065 :
    replayWithCache dependencies13065 40 541 137438953472 [43, 61, 103, 157, 541] 457296 = some 480202 := by
  decide +kernel

private def storedAnchor13065 : ChargeAnchor :=
  checkedChargeAnchor dependencies13065 40 541 137438953472 [43, 61, 103, 157, 541] 457296 480202 componentCheck13065

private def dependencies7266 : ChargeAnchorTree :=
  (.node storedAnchor13065 (.node storedAnchor7267 .empty .empty) .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck7266 :
    replayWithCache dependencies7266 43 103 2147483648 [17, 43, 61, 79, 103] 252628 = some 481429 := by
  decide +kernel

private def storedAnchor7266 : ChargeAnchor :=
  checkedChargeAnchor dependencies7266 43 103 2147483648 [17, 43, 61, 79, 103] 252628 481429 componentCheck7266

private def dependencies3363 : ChargeAnchorTree :=
  (.node storedAnchor4347 (.node storedAnchor3627 .empty .empty) (.node storedAnchor7266 .empty .empty))

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck3363 :
    replayWithCache dependencies3363 44 79 268435456 [13, 17, 43, 61, 79] 118158 = some 481578 := by
  decide +kernel

private def storedAnchor3363 : ChargeAnchor :=
  checkedChargeAnchor dependencies3363 44 79 268435456 [13, 17, 43, 61, 79] 118158 481578 componentCheck3363

private def dependencies14322 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck14322 :
    replayWithCache dependencies14322 39 71551 4611686018427387904 [67, 79, 127, 1951, 8191, 71551] 500480 = some 512762 := by
  decide +kernel

private def storedAnchor14322 : ChargeAnchor :=
  checkedChargeAnchor dependencies14322 39 71551 4611686018427387904 [67, 79, 127, 1951, 8191, 71551] 500480 512762 componentCheck14322

private def dependencies14919 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck14919 :
    replayWithCache dependencies14919 37 249727 4835703278458516698824704 [13, 43, 79, 8191, 68071, 131071, 249727] 520808 = some 544732 := by
  decide +kernel

private def storedAnchor14919 : ChargeAnchor :=
  checkedChargeAnchor dependencies14919 37 249727 4835703278458516698824704 [13, 43, 79, 8191, 68071, 131071, 249727] 520808 544732 componentCheck14919

private def dependencies14912 : ChargeAnchorTree :=
  (.node storedAnchor14919 .empty .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck14912 :
    replayWithCache dependencies14912 39 68071 288230376151711744 [13, 43, 79, 1951, 8191, 68071] 520313 = some 555019 := by
  decide +kernel

private def storedAnchor14912 : ChargeAnchor :=
  checkedChargeAnchor dependencies14912 39 68071 288230376151711744 [13, 43, 79, 1951, 8191, 68071] 520313 555019 componentCheck14912

private def dependencies14304 : ChargeAnchorTree :=
  (.node storedAnchor14912 (.node storedAnchor14322 .empty .empty) .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck14304 :
    replayWithCache dependencies14304 41 1951 4398046511104 [13, 43, 67, 79, 127, 1951] 499455 = some 568403 := by
  decide +kernel

private def storedAnchor14304 : ChargeAnchor :=
  checkedChargeAnchor dependencies14304 41 1951 4398046511104 [13, 43, 67, 79, 127, 1951] 499455 568403 componentCheck14304

private def dependencies16502 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck16502 :
    replayWithCache dependencies16502 39 15493 72057594037927936 [13, 43, 79, 2143, 8191, 15493] 574512 = some 589611 := by
  decide +kernel

private def storedAnchor16502 : ChargeAnchor :=
  checkedChargeAnchor dependencies16502 39 15493 72057594037927936 [13, 43, 79, 2143, 8191, 15493] 574512 589611 componentCheck16502

private def dependencies16328 : ChargeAnchorTree :=
  (.node storedAnchor16502 .empty .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck16328 :
    replayWithCache dependencies16328 41 2143 4398046511104 [13, 43, 61, 79, 127, 2143] 568594 = some 599805 := by
  decide +kernel

private def storedAnchor16328 : ChargeAnchor :=
  checkedChargeAnchor dependencies16328 41 2143 4398046511104 [13, 43, 61, 79, 127, 2143] 568594 599805 componentCheck16328

private def dependencies17298 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck17298 :
    replayWithCache dependencies17298 41 2053 274877906944 [43, 61, 67, 127, 2053] 600847 = some 611952 := by
  decide +kernel

private def storedAnchor17298 : ChargeAnchor :=
  checkedChargeAnchor dependencies17298 41 2053 274877906944 [43, 61, 67, 127, 2053] 600847 611952 componentCheck17298

private def dependencies17616 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck17616 :
    replayWithCache dependencies17616 40 8191 2251799813685248 [43, 61, 67, 79, 3301, 8191] 612298 = some 627919 := by
  decide +kernel

private def storedAnchor17616 : ChargeAnchor :=
  checkedChargeAnchor dependencies17616 40 8191 2251799813685248 [43, 61, 67, 79, 3301, 8191] 612298 627919 componentCheck17616

private def dependencies17615 : ChargeAnchorTree :=
  (.node storedAnchor17616 .empty .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck17615 :
    replayWithCache dependencies17615 41 3301 274877906944 [43, 61, 67, 79, 3301] 612262 = some 641116 := by
  decide +kernel

private def storedAnchor17615 : ChargeAnchor :=
  checkedChargeAnchor dependencies17615 41 3301 274877906944 [43, 61, 67, 79, 3301] 612262 641116 componentCheck17615

private def dependencies13736 : ChargeAnchorTree :=
  (.node storedAnchor17298 (.node storedAnchor16328 (.node storedAnchor14304 .empty .empty) .empty) (.node storedAnchor17615 .empty .empty))

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck13736 :
    replayWithCache dependencies13736 42 127 137438953472 [13, 43, 61, 67, 79, 127] 481778 = some 641116 := by
  decide +kernel

private def storedAnchor13736 : ChargeAnchor :=
  checkedChargeAnchor dependencies13736 42 127 137438953472 [13, 43, 61, 67, 79, 127] 481778 641116 componentCheck13736

private def dependencies19175 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck19175 :
    replayWithCache dependencies19175 38 5503 36028797018963968 [67, 103, 127, 487, 2557, 5503] 666877 = some 680916 := by
  decide +kernel

private def storedAnchor19175 : ChargeAnchor :=
  checkedChargeAnchor dependencies19175 38 5503 36028797018963968 [67, 103, 127, 487, 2557, 5503] 666877 680916 componentCheck19175

private def dependencies19542 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck19542 :
    replayWithCache dependencies19542 34 524287 162259276829213363391578010288128 [43, 103, 127, 487, 5113, 8191, 34303, 131071, 524287] 681285 = some 703116 := by
  decide +kernel

private def storedAnchor19542 : ChargeAnchor :=
  checkedChargeAnchor dependencies19542 34 524287 162259276829213363391578010288128 [43, 103, 127, 487, 5113, 8191, 34303, 131071, 524287] 681285 703116 componentCheck19542

private def dependencies19540 : ChargeAnchorTree :=
  (.node storedAnchor19542 .empty .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck19540 :
    replayWithCache dependencies19540 36 34303 2361183241434822606848 [43, 103, 127, 487, 5113, 8191, 34303] 681185 = some 720686 := by
  decide +kernel

private def storedAnchor19540 : ChargeAnchor :=
  checkedChargeAnchor dependencies19540 36 34303 2361183241434822606848 [43, 103, 127, 487, 5113, 8191, 34303] 681185 720686 componentCheck19540

private def dependencies21740 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck21740 :
    replayWithCache dependencies21740 33 524221 309485009821345068724781056 [43, 67, 103, 127, 487, 40903, 131071, 524221] 758772 = some 776494 := by
  decide +kernel

private def storedAnchor21740 : ChargeAnchor :=
  checkedChargeAnchor dependencies21740 33 524221 309485009821345068724781056 [43, 67, 103, 127, 487, 40903, 131071, 524221] 758772 776494 componentCheck21740

private def dependencies21428 : ChargeAnchorTree :=
  (.node storedAnchor21740 .empty .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck21428 :
    replayWithCache dependencies21428 34 262111 154742504910672534362390528 [43, 67, 103, 127, 487, 40903, 131071, 262111] 747398 = some 776494 := by
  decide +kernel

private def storedAnchor21428 : ChargeAnchor :=
  checkedChargeAnchor dependencies21428 34 262111 154742504910672534362390528 [43, 67, 103, 127, 487, 40903, 131071, 262111] 747398 776494 componentCheck21428

private def dependencies20874 : ChargeAnchorTree :=
  (.node storedAnchor21428 .empty .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck20874 :
    replayWithCache dependencies20874 36 40903 36893488147419103232 [43, 67, 103, 127, 487, 8191, 40903] 727629 = some 780390 := by
  decide +kernel

private def storedAnchor20874 : ChargeAnchor :=
  checkedChargeAnchor dependencies20874 36 40903 36893488147419103232 [43, 67, 103, 127, 487, 8191, 40903] 727629 780390 componentCheck20874

private def dependencies19114 : ChargeAnchorTree :=
  (.node storedAnchor19540 (.node storedAnchor19175 .empty .empty) (.node storedAnchor20874 .empty .empty))

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck19114 :
    replayWithCache dependencies19114 39 2557 281474976710656 [43, 67, 103, 127, 487, 2557] 664568 = some 784055 := by
  decide +kernel

private def storedAnchor19114 : ChargeAnchor :=
  checkedChargeAnchor dependencies19114 39 2557 281474976710656 [43, 67, 103, 127, 487, 2557] 664568 784055 componentCheck19114

private def dependencies23342 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck23342 :
    replayWithCache dependencies23342 37 15583 4611686018427387904 [67, 103, 127, 6871, 8191, 15583] 813399 = some 828142 := by
  decide +kernel

private def storedAnchor23342 : ChargeAnchor :=
  checkedChargeAnchor dependencies23342 37 15583 4611686018427387904 [67, 103, 127, 6871, 8191, 15583] 813399 828142 componentCheck23342

private def dependencies22948 : ChargeAnchorTree :=
  (.node storedAnchor23342 .empty .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck22948 :
    replayWithCache dependencies22948 39 6871 17592186044416 [67, 103, 127, 487, 6871] 801230 = some 833914 := by
  decide +kernel

private def storedAnchor22948 : ChargeAnchor :=
  checkedChargeAnchor dependencies22948 39 6871 17592186044416 [67, 103, 127, 487, 6871] 801230 833914 componentCheck22948

private def dependencies22502 : ChargeAnchorTree :=
  (.node storedAnchor22948 .empty .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck22502 :
    replayWithCache dependencies22502 40 859 2199023255552 [67, 103, 127, 487, 859] 784055 = some 833914 := by
  decide +kernel

private def storedAnchor22502 : ChargeAnchor :=
  checkedChargeAnchor dependencies22502 40 859 2199023255552 [67, 103, 127, 487, 859] 784055 833914 componentCheck22502

private def dependencies24406 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck24406 :
    replayWithCache dependencies24406 37 19477 288230376151711744 [43, 67, 127, 823, 8191, 19477] 850206 = some 871363 := by
  decide +kernel

private def storedAnchor24406 : ChargeAnchor :=
  checkedChargeAnchor dependencies24406 37 19477 288230376151711744 [43, 67, 127, 823, 8191, 19477] 850206 871363 componentCheck24406

private def dependencies25882 : ChargeAnchorTree :=
  .empty

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck25882 :
    replayWithCache dependencies25882 34 1048573 81129638414606681695789005144064 [5, 67, 127, 487, 823, 5503, 131071, 1048447, 1048573] 901976 = some 923555 := by
  decide +kernel

private def storedAnchor25882 : ChargeAnchor :=
  checkedChargeAnchor dependencies25882 34 1048573 81129638414606681695789005144064 [5, 67, 127, 487, 823, 5503, 131071, 1048447, 1048573] 901976 923555 componentCheck25882

private def dependencies25212 : ChargeAnchorTree :=
  (.node storedAnchor25882 .empty .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck25212 :
    replayWithCache dependencies25212 35 1048447 40564819207303340847894502572032 [5, 67, 127, 487, 823, 5503, 131071, 524287, 1048447] 876818 = some 923771 := by
  decide +kernel

private def storedAnchor25212 : ChargeAnchor :=
  checkedChargeAnchor dependencies25212 35 1048447 40564819207303340847894502572032 [5, 67, 127, 487, 823, 5503, 131071, 524287, 1048447] 876818 923771 componentCheck25212

private def dependencies25092 : ChargeAnchorTree :=
  (.node storedAnchor25212 .empty .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck25092 :
    replayWithCache dependencies25092 36 524287 316912650057057350374175801344 [5, 67, 127, 487, 823, 5503, 8191, 131071, 524287] 872012 = some 935384 := by
  decide +kernel

private def storedAnchor25092 : ChargeAnchor :=
  checkedChargeAnchor dependencies25092 36 524287 316912650057057350374175801344 [5, 67, 127, 487, 823, 5503, 8191, 131071, 524287] 872012 935384 componentCheck25092

private def dependencies25091 : ChargeAnchorTree :=
  (.node storedAnchor25092 .empty .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck25091 :
    replayWithCache dependencies25091 37 131071 604462909807314587353088 [5, 67, 127, 487, 823, 5503, 8191, 131071] 871948 = some 948899 := by
  decide +kernel

private def storedAnchor25091 : ChargeAnchor :=
  checkedChargeAnchor dependencies25091 37 131071 604462909807314587353088 [5, 67, 127, 487, 823, 5503, 8191, 131071] 871948 948899 componentCheck25091

private def dependencies25090 : ChargeAnchorTree :=
  (.node storedAnchor25091 .empty .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck25090 :
    replayWithCache dependencies25090 38 8191 4611686018427387904 [5, 67, 127, 487, 823, 5503, 8191] 871890 = some 967474 := by
  decide +kernel

private def storedAnchor25090 : ChargeAnchor :=
  checkedChargeAnchor dependencies25090 38 8191 4611686018427387904 [5, 67, 127, 487, 823, 5503, 8191] 871890 967474 componentCheck25090

private def dependencies23976 : ChargeAnchorTree :=
  (.node storedAnchor25090 (.node storedAnchor24406 .empty .empty) .empty)

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck23976 :
    replayWithCache dependencies23976 40 823 4398046511104 [5, 43, 67, 127, 487, 823] 834791 = some 972269 := by
  decide +kernel

private def storedAnchor23976 : ChargeAnchor :=
  checkedChargeAnchor dependencies23976 40 823 4398046511104 [5, 43, 67, 127, 487, 823] 834791 972269 componentCheck23976

private def dependencies18747 : ChargeAnchorTree :=
  (.node storedAnchor22502 (.node storedAnchor19114 .empty .empty) (.node storedAnchor23976 .empty .empty))

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck18747 :
    replayWithCache dependencies18747 43 103 536870912 [5, 43, 61, 67, 103] 650837 = some 978910 := by
  decide +kernel

private def storedAnchor18747 : ChargeAnchor :=
  checkedChargeAnchor dependencies18747 43 103 536870912 [5, 43, 61, 67, 103] 650837 978910 componentCheck18747

private def dependencies0 : ChargeAnchorTree :=
  (.node storedAnchor3363 (.node storedAnchor738 (.node storedAnchor41 .empty .empty) .empty) (.node storedAnchor18747 (.node storedAnchor13736 .empty .empty) .empty))

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem componentCheck0 :
    replayWithCache dependencies0 46 43 8388608 [5, 13, 17, 31, 43] 0 = some 978910 := by
  decide +kernel

private theorem cachedRootSupported :
    Supported 46 43 8388608 ([5, 13, 17, 31, 43] : List ℕ).toFinset :=
  replayWithCache_sound dependencies0 46 43 8388608 [5, 13, 17, 31, 43] 0 978910 componentCheck0

end Erdos1052ChargeCertificate

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1.H2 :=
  Erdos1052ChargeCertificate.targetOfSupported Erdos1052ChargeCertificate.cachedRootSupported

#print axioms OMA.solution
